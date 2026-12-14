"""Graph regressions independent of theorem validity and kernel replay."""
from collections import defaultdict
from pathlib import Path

import pytest

from scripts import proof_graph as pg


def test_private_proof_reference():
    graph = pg.read(pg.GRAPH)
    nodes = {x["id"]: x for x in graph["nodes"]}
    src = "LeanPF.PlaneStress.free_profile_impossible"
    dst = "_private.LeanPF.PlaneStress.Obstruction.0.LeanPF.PlaneStress.translated_obstruction"
    assert nodes[dst]["private"] and not nodes[dst]["generated"]
    assert nodes[dst]["module"] == "LeanPF.PlaneStress.Obstruction"
    text = Path(nodes[dst]["source"]).read_text().splitlines()
    assert "private theorem translated_obstruction" in text[nodes[dst]["line"] - 1]
    matches = [e for e in graph["edges"] if (e["source"], e["target"]) == (src, dst)]
    assert len(matches) == 1 and matches[0]["kinds"] == ["proof"]
    assert dst in pg.read(pg.INDEX)["declarations"][src]["references"]
    history = pg.read("verification/history.json")
    assert history["missing_reference"] == [src, dst]
    assert history["direct"] - history["prior"] == history["omitted"] == 261


def test_graph_counts_and_claims():
    graph = pg.read(pg.GRAPH)
    nodes, edges, meta = graph["nodes"], graph["edges"], graph["metadata"]
    assert len({n["id"] for n in nodes}) == len(nodes) == meta["node_count"]
    assert len({(e["source"], e["target"]) for e in edges}) == len(edges) == meta["edge_count"]
    assert sum(n["private"] for n in nodes) == meta["private_count"]
    assert sum(n["generated"] for n in nodes) == meta["generated_count"]
    assert sum(len(n["origins"]) for n in nodes) == meta["declaration_records"]
    assert set(graph["module_imports"]) == {"LeanPF", *graph["module_imports"]["LeanPF"]}
    public = {n["id"] for n in nodes if n["kind"] in ("lemma","theorem")
              and not n["private"] and not n["generated"]}
    assert public == set(pg.read(pg.INDEX)["printed"])
    assert len(public) == meta["public_theorem_count"]
    mapped = defaultdict(set)
    for row in pg.read("verification/formalization.json")["mapping"]:
        for name in row["theorems"]:
            mapped[name].add(row["id"])
    assert {n["id"]: set(n["claims"]) for n in nodes if n["claims"]} == mapped


@pytest.mark.parametrize("mutation", ["omit_private", "invent", "duplicate", "wrong_role"])
def test_reject_graph_corruption(mutation):
    # Extracting the true references independently is part of each Lean
    # verification. Here a minimal mutation tests that comparison in isolation.
    graph, index = pg.read(pg.GRAPH), pg.read(pg.INDEX)
    nodes = {n["id"]: n for n in graph["nodes"]}
    merged = {n: (v["module"], set(v["references"]) | ({n} if nodes[n]["self_reference"] else set()),
                  set(), set()) for n, v in index["declarations"].items()}
    for edge in graph["edges"]:
        src, dst = edge["source"], edge["target"]
        if "type" in edge["kinds"]:
            merged[src][2].add(dst)
        if {"proof", "body"}.intersection(edge["kinds"]):
            merged[src][3].add(dst)
    witness = next(e for e in graph["edges"] if e["source"] == pg.FOCUS[0]
                   and nodes[e["target"]]["label"] == pg.FOCUS[1])
    if mutation == "omit_private":
        graph["edges"].remove(witness)
    elif mutation == "invent":
        dst = next(n for n in nodes if n != witness["source"] and n not in merged[witness["source"]][1])
        graph["edges"].append(dict(witness, target=dst))
    elif mutation == "duplicate":
        graph["edges"].append(witness)
    else:
        witness["kinds"] = ["type"]
    with pytest.raises(ValueError, match="edge|references"):
        pg.validate(graph, index, merged)
