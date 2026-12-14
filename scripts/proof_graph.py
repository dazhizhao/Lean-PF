"""Extract typed declaration references from Lean and verify both inventories."""
from collections import Counter, defaultdict
from graphlib import TopologicalSorter
import json
from pathlib import Path
import subprocess
import sys

GRAPH = Path("verification/proof_graph.json")
INDEX = Path("verification/lean.json")
FOCUS = ("LeanPF.PlaneStress.free_profile_impossible", "LeanPF.PlaneStress.translated_obstruction",
         "LeanPF.Gamma.prescribed_iff", "LeanPF.PlaneStress.barenblatt_equivalence_iff",
         "LeanPF.Gamma.classification", "LeanPF.Gamma.relaxation", "LeanPF.Wu.joint_slope_iff")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def encode(data):
    return json.dumps(data, sort_keys=True, ensure_ascii=False, indent=2) + "\n"


def parse_log(output):
    """Separate module data, axiom audit and the independently scanned merged environment."""
    modules, trust, records, merged = {}, {}, {}, {}
    version = None
    for line in output.splitlines():
        tag, _, text = line.partition("|")
        if tag == "PFV":
            version = text
        elif tag == "PFM":
            m, size, imports, extra = json.loads(text)
            require(m not in modules, f"Duplicate module {m}")
            modules[m] = (size, imports, extra)
        elif tag == "PFA":
            m, name, deps = json.loads(text)
            require((m, name) not in trust and set(deps) <= ALLOWED, f"Invalid audit: {m} {name}")
            trust[m, name] = sorted(deps)
        elif tag == "PFG":
            row = json.loads(text)
            key = (row["module"], row["name"])
            require(key not in records, f"Duplicate declaration record {key}")
            records[key] = row
        elif tag == "PFC":
            m, name, all_refs, types, values = json.loads(text)
            require(name not in merged, f"Duplicate merged declaration: {name}")
            merged[name] = (m, set(all_refs), set(types), set(values))
    require(version and modules and trust and trust.keys() == records.keys(), "Incomplete audit")
    require(f"Checked {len(trust)} LeanPF declarations" in output, "Incorrect Lean audit count")
    require({n for _, n in records} == merged.keys(), "Merged environment name mismatch")
    sizes = Counter(m for m, _ in records)
    require(not (sizes.keys() - modules.keys()), "Unrecognized source module")
    for m, (size, _, _) in modules.items():
        require(size == sizes[m], f"Missing declarations in {m}")
    return version, modules, trust, records, merged


def declaration_keyword(line, column):
    # Lean's LSP columns count UTF-16 code units. The selection of an
    # anonymous instance can be the "instance" token itself.
    raw = line.encode("utf-16-le")
    prefix = raw[:2 * column].decode("utf-16-le").split()
    token = raw[2 * column:].decode("utf-16-le").split()
    if token and token[0] == "instance":
        return "instance"
    if prefix and prefix[-1] in {"def", "abbrev", "structure", "class", "inductive",
                                 "theorem", "lemma", "instance", "opaque"}:
        return prefix[-1]
    return None


def source_index(files, modules):
    """Use Lean's compiled index for source locations. Consult source keywords
    only to label explicit declarations, never to infer a dependency."""
    paths = {".".join(p.with_suffix("").parts): p for p in files}
    require(paths.keys() == modules.keys(), "Source and imported module sets differ")
    origins, imports = {}, {}
    for mod, path in paths.items():
        raw = read(Path(".lake/build/lib/lean") / path.with_suffix(".ilean"))
        require(raw["module"] == mod, f"Wrong index for {mod}")
        imports[mod] = sorted(set(modules[mod][1]) & modules.keys())
        expected = sorted({r[0] for r in raw["directImports"]} & modules.keys())
        require(imports[mod] == expected, f"Compiled imports disagree for {mod}")
        lines = path.read_text(encoding="utf-8").splitlines()
        for name, pos in raw["decls"].items():
            # Selection ranges, not the leading docstring, are zero-based LSP coordinates.
            line = pos[4]
            keyword = declaration_keyword(lines[line], pos[5])
            if not keyword:
                # A generated macro may carry the range of a local notation command.
                require(lines[line].lstrip().startswith("local notation "), f"Review source range: {name}")
            origins[mod, name] = (line + 1, "selection", keyword)
        for ref, loc in raw["references"].items():
            if loc.get("definition") is not None:
                c = json.loads(ref).get("c", {})
                if c.get("m") == mod:
                    # This table also contains declarations with inferred types
                    # absent in decls, plus fields and constructors.
                    line, col = loc["definition"][:2]
                    origins.setdefault((mod, c["n"]), (line + 1, "definition",
                                                        declaration_keyword(lines[line], col)))
    # Only the module graph is acyclic. In particular, an inductive type and its
    # constructors may refer to one another.
    tuple(TopologicalSorter(imports).static_order())
    return paths, origins, imports


def history():
    index = read("verification/history.json")
    return {n: phase for phase, group in index["first_seen"].items() for n in group}, index


def build(output, files, catalog):
    version, modules, trust, records, merged = parse_log(output)
    paths, locations, imports = source_index(files, modules)
    stages, base = history()
    associations = defaultdict(list)
    for claim in catalog["mapping"]:
        for name in claim["theorems"]:
            associations[name].append(claim["id"])
    owners = defaultdict(list)
    for m, name in records:
        owners[name].append(m)
    external, nodes, edges, decls = set(), [], [], {}
    for name in sorted(merged):
        m, direct, types, values = merged[name]
        row = records[m, name]
        for other in owners[name]:
            require(records[other, name] == dict(row, module=other) and
                    trust[other, name] == trust[m, name], f"Conflicting records for {name}")
        typ, val, meta = map(set, (row["type"], row["value"], row["metadata"]))
        refs = typ | val | meta
        # Project membership uses the entire declaration inventory. The independent
        # scan in Lean resolves references by owning module in the merged environment.
        require(refs & owners.keys() == direct and typ & owners.keys() == types and
                val & owners.keys() == values, f"Direct references disagree for {name}")
        outside = refs - owners.keys()
        external.update(outside)
        line, origin, explicit = locations.get((m, name), (None, None, None))
        if explicit in ("theorem", "lemma"):
            require(row["kind"] == "theorem", f"Source/kernel mismatch: {name}")
        category = ("class" if row["class"] else "structure" if row["structure"] else
                    "instance" if row["instance"] else explicit or row["kind"])
        readable = row["label"]
        nodes.append(dict(id=name, lean_name=name, label=readable, module=m,
                          origins=sorted(owners[name]), kind=category, kernel_kind=row["kind"],
                          private=row["private"], generated=explicit is None,
                          source=paths[m].as_posix(), line=line, line_origin=origin,
                          phase=stages.get(name, "revision"), claims=sorted(associations[name]),
                          axioms=trust[m, name], external_count=len(outside),
                          self_reference=name in direct))
        decls[name] = dict(module=m, axioms=trust[m, name], references=sorted(direct - {name}))
        for target in sorted((refs & owners.keys()) - {name}):
            tags = []
            if target in typ:
                tags.append("type")
            if target in val:
                tags.append("proof" if row["kind"] == "theorem" else "body")
            if target in meta and not tags:
                tags.append("kernel_metadata")
            edges.append(dict(source=name, target=target, kinds=tags))

    explicit = {n["id"] for n in nodes if not n["generated"]}
    indexed = {n for (_, n), (_, _, cmd) in locations.items() if cmd}
    require(explicit == indexed, f"Missing or extra primary declarations: {explicit ^ indexed}")
    printed = {n["id"] for n in nodes if not n["private"] and n["kind"] in ("theorem", "lemma")
               and not n["generated"]}
    mapped = {k for k, v in associations.items() if v}
    require(mapped <= printed, f"Unverified catalogue entries: {mapped - printed}")
    mathlib = next(r for r in read("lake-manifest.json")["packages"] if r["name"] == "mathlib")
    baseline = set(base_name for base_name in printed if base_name in stages)
    meta = dict(extractor_version=1, audit_baseline=base["commit"], lean=version, mathlib=mathlib["inputRev"],
                baseline_sha256=base["baseline_sha256"],
                baseline_edge_count=base["prior"],
                mathlib_commit=mathlib["rev"], node_count=len(nodes), edge_count=len(edges),
                declaration_records=len(records), private_count=sum(n["private"] for n in nodes),
                generated_count=len(nodes)-len(explicit), public_theorem_count=len(printed),
                baseline_public_theorems=len(baseline), public_added=sorted(printed-baseline),
                public_removed=sorted(baseline-printed), module_count=len(modules),
                scientific_claims=len(catalog["mapping"]), mapped_theorem_count=len(mapped),
                external_unique_count=len(external), direction="declaration -> directly used constant",
                phase_rule="First historical snapshot containing the same full name, else revision",
                edge_rule="One edge per distinct ordered pair. Overlapping roles share an edge. "
                          "Self entries are recorded on nodes. A metadata-only edge comes from Lean FoldConsts.",
                source_rule="One-based .ilean selection/definition lines. Null when unavailable.",
                compiler_rule="ModuleData.extraConstNames are IR symbols, not kernel declarations.")
    ir = {m: sorted(extra) for m, (_, _, extra) in modules.items() if extra}
    graph = dict(metadata=meta, nodes=nodes, edges=edges, module_imports=imports,
                 compiler_symbols=ir)
    index = dict(printed=sorted(printed), mapped=sorted(mapped), declarations=decls,
                 module_imports=imports, repeated_origins={n: sorted(o) for n, o in owners.items()
                                                         if len(o) > 1})
    return graph, index, merged


def validate(graph, index, merged):
    """Check the round-tripped graph against the independent merged Lean scan."""
    nodes = {n["id"]: n for n in graph["nodes"]}
    require(len(nodes) == len(graph["nodes"]) and nodes.keys() == merged.keys() ==
            index["declarations"].keys(), "Graph inventory mismatch")
    by_source = defaultdict(dict)
    for edge in graph["edges"]:
        s, t = edge["source"], edge["target"]
        require(s in nodes and t in nodes and s != t, f"Invalid endpoint: {s} -> {t}")
        require(t not in by_source[s], f"Repeated edge {s} -> {t}")
        by_source[s][t] = edge["kinds"]
    for n, (module, direct, types, values) in merged.items():
        refs = direct - {n}
        node, record = nodes[n], index["declarations"][n]
        require(node["module"] == module == record["module"] and node["lean_name"] == n and
                node["self_reference"] == (n in direct), f"Graph ownership mismatch: {n}")
        require(by_source[n].keys() == refs and record["references"] == sorted(refs),
                f"Graph edge mismatch: {n}")
        for t, kinds in by_source[n].items():
            expected = ["type"] if t in types else []
            if t in values:
                expected.append("proof" if node["kernel_kind"] == "theorem" else "body")
            require(kinds == (expected or ["kernel_metadata"]), f"Incorrect references: {n} -> {t}")
    for label in FOCUS:
        require(sum(n["label"] == label for n in nodes.values()) == 1, f"Missing focus {label}")
    target, = [n for n in nodes.values() if n["label"] == FOCUS[1] and n["private"]]
    require("proof" in by_source[FOCUS[0]].get(target["id"], []), "K-01 private proof edge missing")
    require(all(n['source'] == n['module'].replace('.', '/') + '.lean' for n in nodes.values()),
            'Nonportable graph path')
    raw = encode(graph)
    require('/Users/' not in raw and '/private/' not in raw and '/home/' not in raw, 'Absolute path')


def main():
    if sys.argv[1:] != ["--check"]:
        raise SystemExit("Usage: python3 scripts/proof_graph.py --check")
    lean = Path(__file__).resolve().parents[1] / "Test/Integrity.lean"
    output = subprocess.run(["lake","env","lean","-DwarningAsError=true","--stdin"],
                            input=lean.read_text(), text=True, capture_output=True)
    if output.returncode:
        raise SystemExit(output.stdout + output.stderr)
    files = [Path("LeanPF.lean"), *sorted(Path("LeanPF").rglob("*.lean"))]
    graph, index, merged = build(output.stdout, files, read("verification/formalization.json"))
    validate(graph, index, merged)
    for path, expected in ((GRAPH, graph), (INDEX, index)):
        require(path.read_text(encoding="utf-8") == encode(expected), f"Stale data in {path}")
    validate(read(GRAPH), read(INDEX), merged)
    print("Checked both inventories against a fresh Lean extraction.")


if __name__ == "__main__":
    main()
