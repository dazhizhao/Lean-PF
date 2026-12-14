"""Check the archived Lean export and supply exact kernel memberships."""
import json
from pathlib import Path

def read(repo):
    repo = Path(repo)
    graph,revision,catalog = [json.loads((repo/name).read_text()) for name in (
        'verification/proof_graph.json','verification/lean.json','verification/formalization.json')]
    nodes = {n['id']: n for n in graph['nodes']}
    imports = graph['module_imports']
    assert len(nodes)==len(graph['nodes']) and nodes.keys()==revision['declarations'].keys()
    assert imports==revision['module_imports']
    edges={(e['source'],e['target']) for e in graph['edges']}
    assert len(edges)==len(graph['edges'])
    assert edges=={(s,t) for s,r in revision['declarations'].items() for t in r['references']}
    assert all(e['kinds'] and e['source'] in nodes and e['target'] in nodes for e in graph['edges'])
    claims={m['id']:{k:m[k] for k in ('scope','kind','status')} for m in catalog['mapping']}
    assert {(d,c) for d,n in nodes.items() for c in n['claims']}=={(d,m['id']) for m in catalog['mapping'] for d in m['theorems']}
    assert {d for d,n in nodes.items() if n['claims']}==set(revision['mapped'])
    public=set(revision['printed'])
    assert public=={d for d,n in nodes.items() if n['kind']=='theorem' and not n['private'] and not n['generated']}
    lines={}
    for d,n in nodes.items():
        assert d==n['lean_name'] and n['module']==revision['declarations'][d]['module']
        assert n['source']==n['module'].replace('.','/')+'.lean' and n['module'] in imports
        if d in public:
            if n['source'] not in lines:
                lines[n['source']]=(repo/n['source']).read_text().splitlines()
            assert n['line'] and d.split('.')[-1] in lines[n['source']][n['line']-1], d
    counts=dict(modules=len(imports),imports=sum(map(len,imports.values())),declarations=len(nodes),
                private=sum(n['private'] for n in nodes.values()),public_theorems=len(public),
                dependencies=len(edges),claims=len(claims),mapped=len(set(revision['mapped'])))
    return graph,claims,counts

def memberships(repo,imports):
    g,_,_=read(repo)
    assert {m:sorted(v) for m,v in imports.items()}=={m:sorted(v) for m,v in g['module_imports'].items()}
    result={m:[] for m in imports}
    for n in g['nodes']:
        result[n['module']].append(n['id'])
    return result, {n['id']:(2 if n['claims'] else 1 if n['kind']=='theorem' and not n['private'] and not n['generated'] else 0) for n in g['nodes']}

if __name__=='__main__':
    import sys
    g,c,counts=read(sys.argv[1])
    keep=('id','module','kind','kernel_kind','line','line_origin','private','generated','claims','self_reference','origins','source')
    out=dict(nodes=[{k:n[k] for k in keep} for n in g['nodes']],edges=g['edges'],claims=c,counts=counts)
    Path(sys.argv[2]).write_text(json.dumps(out,ensure_ascii=False,separators=(',',':')))
    print(counts)
