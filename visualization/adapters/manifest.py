"""Verify deliverables against the frozen graph, then record the render inputs and hashes."""
import hashlib, json, subprocess, sys, xml.etree.ElementTree as ET
from collections import Counter
from pathlib import Path
from PIL import Image
from inventory import read

source, geo, out=map(Path,sys.argv[1:])
root=Path(__file__).resolve().parents[1]

def sha(file):
    with file.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def load(file):
    return json.loads(file.read_text())

graph,claims,counts=read(source)
commit=subprocess.check_output(['git','-C',source,'rev-parse','HEAD'],text=True).strip()
assert not subprocess.check_output(['git','-C',source,'status','--porcelain'])
labels=load(root/'config/labels.json')
typography=load(root/'config/typography.json')
overview={m:s for m,s in labels.items() if m not in typography['search_only']}
imports={(dep,m) for m,imps in graph['module_imports'].items() for dep in imps}
owners=Counter((n['module'],n['id']) for n in graph['nodes'])
html=(out/'explorer.html').read_text()
assert not any(x in html for x in ['/Users/','/private/tmp/','LatticeFracture','Supersonic Fracture','file:///'])
payload=json.loads(html.split('<script id="atlas-data" type="application/json">')[1].split('</script>')[0])
assert payload['concepts']==labels and labels.keys()<=graph['module_imports'].keys()
embedded=payload['proofs']
assert embedded['edges']==graph['edges'] and embedded['claims']==claims and embedded['counts']==counts
assert len(embedded['nodes'])==len(graph['nodes'])
for copy,node in zip(embedded['nodes'],graph['nodes']):
    assert all(node[k]==v for k,v in copy.items())
data={}
for layout in ['dendrite','protein-fibers']:
    file=geo/(layout+'-phase.json')
    d=load(file)
    atlas=load(geo/('source-'+layout)/'atlas-manifest.json')
    assert d==payload['catalog'][layout]
    assert d['source_commit']==commit and d['source_tree_dirty'] is False
    assert Counter((e['dependency'],e['dependent']) for e in d['imports'])==Counter(imports)
    assert Counter((b['module'],b['name']) for b in d['memberships'])==owners
    assert {lab['module']:lab['text'] for lab in d['labels']}==overview
    assert d['spine']==atlas['selected_import_path'][::-1]
    assert all(pair in imports for pair in zip(d['spine'],d['spine'][1:]))
    assert {m['id'] for m in d['modules']}==set(graph['module_imports'])
    assert all(sha(source/atlas['source_files'][m])==v for m,v in atlas['source_file_sha256'].items())
    if layout=='dendrite':spine=d['spine']
    assert d['spine']==spine
    stem=layout.title()+'/'+layout
    svg=out/(stem+'.svg')
    exported=geo/('source-'+layout)/(layout+'-strong-phase'+('.print.svg' if layout=='protein-fibers' else '.svg'))
    assert sha(exported)==sha(svg)
    tree=ET.parse(svg)
    captions=tree.findall(".//{*}text")
    assert Counter(t.text for t in captions)==Counter(overview.values())
    assert {int(t.get('font-size')) for t in captions}=={typography[layout]['size']}
    assert all(t.get('font-weight')=='400' for t in captions)
    titles=[x.text for x in tree.findall(".//{*}g[@id='fixed-graph-geometry']/*/{*}title")]
    assert Counter(titles)==Counter([*graph['module_imports'],*(m+' imports '+dep for dep,m in imports),
                                    *(m+' contains '+name for m,name in owners)])
    data[layout]=dict(geometry_sha256=sha(file),svg_sha256=sha(svg),label_checks=atlas['verification'][0]['assertions'],
                      font_size=typography[layout]['size'],canvas=atlas['verification'][0]['canvas'])
videos={}
for name,size,layout in [('Dendrite/dendrite-3d.mp4',(2160,2700),'dendrite'),('Protein-Fibers/protein-fibers-3d.mp4',(3200,1800),'protein-fibers')]:
    stream,=json.loads(subprocess.check_output(['ffprobe','-v','error','-show_streams','-of','json',out/name]))['streams']
    assert (stream['width'],stream['height'])==size and float(stream['duration'])==36
    assert stream['codec_name']=='h264' and stream['pix_fmt']=='yuv420p'
    assert stream['avg_frame_rate']=='30/1' and int(stream['nb_frames'])==1080
    videos[name]=dict(layout=layout,**{k:stream[k] for k in ('width','height','avg_frame_rate','duration','codec_name','pix_fmt','nb_frames')})
files=['explorer.html']
rasters={}
for layout in data:
    stem=layout.title()+'/'+layout
    files.extend([stem+'.svg',stem+'.pdf'])
    for suffix in ['.png','-preview.png']:
        rasters[stem+suffix]=Image.open(out/(stem+suffix)).size
    assert max(rasters[stem+'.png'])>=6000 and 2000<=rasters[stem+'-preview.png'][0]<=2600
files.extend([*rasters,*videos])
info=dict(title='Formalizing Length-Scale Insensitivity in Phase-Field Fracture',
    lean_pf_commit=commit,upstream=load(root/'config/upstream.json'),
    input_sha256={name:sha(source/name) for name in ['verification/proof_graph.json','verification/lean.json','verification/formalization.json','verification/freeze.json']},
    lean_content_sha256=d['source_content_sha256'],counts=counts,
    missing_source_lines=sum(n['line'] is None for n in graph['nodes']),
    reference_roles=Counter(k for e in graph['edges'] for k in e['kinds']),
    directions=dict(imports='prerequisite to importer',membership='module to declaration',references='declaration to directly used declaration'),
    spine=spine,labels=labels,layouts=data,annotations=overview,default_layout='dendrite',
    palette='phase',background=d['background'],font='Liberation Sans',rasters=rasters,
    movies=videos,movie_settings=dict(font_scale=1.45,supersample=1.5,encoder='libx264',crf=17,filter='lanczos',orbit_degrees=360),
    output_sha256={name:sha(out/name) for name in files})
(out/'manifest.json').write_text(json.dumps(info,indent=2,ensure_ascii=False)+'\n')
print('Verified',counts)
