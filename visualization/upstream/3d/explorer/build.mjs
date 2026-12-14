// Lean-PF change: verify and embed the declaration index, optional source URL and licenses.
import {build} from 'esbuild';
import {readFile,writeFile,mkdir} from 'node:fs/promises';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
const dir=path.dirname(fileURLToPath(import.meta.url));
const f=async name=>readFile(path.join(dir,name),'utf8');
const sources=process.argv.slice(2);
let destination=path.join(dir,'dist/index.html');
if(sources[0]==='--out'){
  sources.shift(); const output=sources.shift();
  if(!output)throw new Error('--out expects a filename');
  destination=path.resolve(output);
}
if(!sources.length)throw new Error('Pass one or more atlas3d JSON files as arguments.');
const proofs=JSON.parse(await readFile(sources.shift(),'utf8'));
const config=JSON.parse(await f('../../../config/source.json'));
const concepts=JSON.parse(await f('../../../config/labels.json'));
const credits=(await Promise.all(['../../../NOTICE','../../../LICENSE','licenses/Three.js-LICENSE','licenses/esbuild-LICENSE.md'].map(f))).join('\n\n');
const catalog={};
let identity;
for(const file of sources){
 const d=JSON.parse(await readFile(file,'utf8'));
 if(d.schema_version!==1||!d.layout||!d.audit||!d.modules?.length)throw new Error('Invalid graph '+file);
 if(catalog[d.layout])throw new Error('Duplicate layout '+d.layout);
 const key=JSON.stringify([d.source_commit,d.source_tree_dirty,d.source_content_sha256,d.target,d.potential,d.audit.imports_sha256,d.audit.declarations_sha256]);
 if(identity!==undefined&&identity!==key)throw new Error('Cannot combine different source inventories or targets.');
 const owners=new Map(proofs.nodes.map(n=>[n.id,n.module]));
 if(owners.size!==d.memberships.length || d.memberships.some(b=>owners.get(b.name)!==b.module))
   throw Error('Membership mismatch');
 identity=key;catalog[d.layout]=d;
}
const result=await build({entryPoints:[path.join(dir,'src/app.js')],bundle:true,format:'iife',minify:true,write:false,target:['es2022'],legalComments:'inline'});
const safeJSON=JSON.stringify({catalog,proofs,config,credits,concepts}).replace(/</g,'\\u003c');
const css=await f('src/styles.css');
const html=(await f('src/index.html')).replace('/* CSS */',()=>css).replace('/* DATA */',()=>safeJSON).replace('/* APP */',()=>result.outputFiles[0].text.replace(/<\/script/gi,'<\\/script'));
await mkdir(path.dirname(destination),{recursive:true});
await writeFile(destination,html);
console.log('Self-contained explorer',Buffer.byteLength(html),'bytes,',Object.keys(catalog).join(', '),destination);
