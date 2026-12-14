"""Check the research catalogue against the loaded environment and record direct project edges."""
import re
import json
from pathlib import Path

if __package__:
    from . import proof_graph as graph
else:
    import proof_graph as graph


def public_theorems(source):
    """Read the explicit namespaces used by the project, including nested ones."""
    scopes = []
    for line in source.read_text().splitlines():
        if line.startswith("namespace "):
            scopes.append(line.split()[1])
        elif line.startswith("end ") and scopes and line.split()[1] == scopes[-1]:
            scopes.pop()
        elif match := re.match(r"^(?:theorem|lemma) ([\w.']+)",line):
            yield ".".join([*scopes, match[1]])


def evidence(path, content, update):
    if update:
        path.write_text(content, encoding="utf-8")
    else:
        graph.require(path.read_text(encoding="utf-8")==content, f"Stale evidence in {path}")


def check_catalogue(output, files, printed, repeated, update=False):
    catalog = graph.read("verification/formalization.json")
    sources = [Path("LeanPF.lean"), *files]
    data, index, merged = graph.build(output, sources, catalog)
    public = set(index["printed"])
    graph.require(public == printed, f"Printed and compiled public declarations differ: {public ^ printed}")
    # Two separate Lean processes must produce the same portable files.
    again, repeated_index, check = graph.build(repeated, sources, catalog)
    graph.require(graph.encode(data) == graph.encode(again) and
                  graph.encode(index) == graph.encode(repeated_index),
                  "Non-deterministic Lean dependency export")
    graph.validate(data, index, merged)
    for path, obj in ((graph.GRAPH, data), (graph.INDEX, index)):
        evidence(path, graph.encode(obj), update)
    graph.validate(graph.read(graph.GRAPH), graph.read(graph.INDEX), check)
    summary = data["metadata"]
    print("Lean audit:", json.dumps(summary, ensure_ascii=False, sort_keys=True))
