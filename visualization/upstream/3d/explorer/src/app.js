// Lean-PF changes: native declaration inspector, highlights, data and white theme.
import {references} from './declarations.js';
let refs,proofs,config,tips,overlay;
import * as THREE from 'three';
import {OrbitControls} from 'three/addons/controls/OrbitControls.js';
const $=id=>document.getElementById(id),NS='http://www.w3.org/2000/svg';
const dom={canvas:$('graphCanvas'),viewport:$('viewport'),shell:$('graphShell'),labels:$('labelsLayer'),loader:$('loading'),error:$('error'),layout:$('layout'),palette:$('palette'),slider:$('stageSlider'),search:$('searchInput'),results:$('searchResults'),detail:$('detail'),inspector:$('inspector')};
let catalog,renderer,camera,controls,scene,group,selectedMarker,selected=null,highlight=null,data=null,nodeMap,importsFrom,usedBy,declMap,labels=[],bounds,center,variant='dendrite',palette='phase',play=false,autoOrbit=false,showLabels=true,last=0,reached=-1,pointer=null,resizeTimer,dirty=true;
const stageUniform={value:0},pointScale={value:1},bgUniform={value:new THREE.Color(0)},normColor=new THREE.Color(),tmp=new THREE.Vector3();
const PALETTES={
 phase:{name:'Phase · white',bg:'#ffffff',core:'#481d55',surface:'#ffffff',surface2:'#f7f6f9',ink:'#241c30',muted:'#625b6b',line:'#e4dfe7',accent:'#682e7a'},
 noctilux:{name:'Noctilux · black',bg:'#000000',core:'#fff0b8',seq:'0ed8e7 35a8ff 5979f3 8b63fa d058f6 f65a9f ff6b59 ffad47 ffe36e bbef59 59f6a6 00e6c2',surface:'#0b131a',surface2:'#111e26',ink:'#f5f4ef',muted:'#a3b0b9',line:'#25343d',accent:'#a6e5db'},
 prism:{name:'Prism · white',bg:'#ffffff',core:'#611c65',seq:'cd2438 e15f14 af8100 809300 17835b 008f89 007db4 2655b6 6438b5 a621a2 c52370 d44786',surface:'#f6f8f7',surface2:'#edf2f0',ink:'#172831',muted:'#4c655f',line:'#d4dfd9',accent:'#287574'},
 ultraviolet:{name:'Ultraviolet',bg:'#090415',core:'#c8ff86',seq:'8d74ff bd7aff ef62df ff579e ff8769 ffc36b f9e969 b7ee5e 55f4ba 26dbe9 48aafa 6579ee',surface:'#160e25',surface2:'#211632',ink:'#f6ecff',muted:'#b5a8d0',line:'#3e3055',accent:'#c8ff86'},
 volcanic:{name:'Volcanic',bg:'#080808',core:'#fff3a6',seq:'ff603d ff8d31 ffb745 fadc62 9dd94e 36d28f 24d7cf 39b8ed 6a88ff ab75ef ee6fc1 ff7999',surface:'#151111',surface2:'#241c1b',ink:'#f7f2ec',muted:'#bcb0a1',line:'#49352e',accent:'#ffd28b'},
 aurora:{name:'Aurora',bg:'#07121a',core:'#fff0bc',seq:'44c8ab 7edfb3 b8da6f eccb66 f0a75b e28163 ec8aab ba8cdb 899fe9 5bc5e6 3ae5da 9ad9ae',surface:'#0d2029',surface2:'#142d38',ink:'#f4f2eb',muted:'#a8c0c5',line:'#354e54',accent:'#91e6be'}
};
Object.assign(PALETTES,{
 chromatin:{name:'Chromatin',bg:'#111018',core:'#ffe6a4',seq:'83a0df 9789d2 b78ad4 d985c7 e18aa9 eb8e7f e9a96e f5cd8d bbd7ad 76c9c1 6cb8dc 79a7dc',surface:'#1b1725',surface2:'#292337',ink:'#f4edf7',muted:'#b3a8c8',line:'#46374e',accent:'#d8b9eb'},
 solar:{name:'Solar',bg:'#090909',core:'#f9f6ec',seq:'d28a4c e4b866 e0ca8d f3d87d da9154 e77359 dc7c86 ebb3ae a0d8b9 77cbc6 79bacf 99d5d9',surface:'#161515',surface2:'#242222',ink:'#f4f1ea',muted:'#b9b1a1',line:'#48403a',accent:'#eac580'},
 mineral:{name:'Mineral · white',bg:'#ffffff',core:'#603316',seq:'276763 45845a 769037 a58b29 b07121 ab4f30 bc6173 885a8e 5e5b9c 4c7494 246d86 287877',surface:'#f3f6f2',surface2:'#eaf0e8',ink:'#243d40',muted:'#597168',line:'#d2ddd2',accent:'#2b756c'},
 orchid:{name:'Orchid · ivory',bg:'#fffdfa',core:'#7d244b',seq:'396e92 4b67a9 746ca9 9468a6 b2659d ba5d87 bb6956 b58245 9d8d48 5a8a70 30827a 377b9b',surface:'#faf5f3',surface2:'#f2e9ed',ink:'#393047',muted:'#776879',line:'#e5d9e4',accent:'#9d4d84'}
});
const lightPalette=()=>['phase','prism','mineral','orchid'].includes(palette);
const NS_IDX={Foundations:0,Examples:2,Wu2018:0,PhaseField:4,Gamma:6,PlaneStress:10};
const fmt=n=>Number(n).toLocaleString('en-US');
function hash(s){let h=2166136261;for(let i=0;i<s.length;i++)h=Math.imul(h^s.charCodeAt(i),16777619);return (h>>>0)/4294967295;}
function validate(d){
 if(d.schema_version!==1||!Array.isArray(d.modules)||!Array.isArray(d.imports)||!Array.isArray(d.memberships))throw Error('Unsupported graph data schema.');
 const m=new Map(d.modules.map(n=>[n.id,n]));if(m.size!==d.modules.length||!m.has(d.target)||!m.has(d.potential))throw Error('Incomplete module inventory.');
 const edgeSet=new Set();for(const e of d.imports){if(!m.has(e.dependency)||!m.has(e.dependent)||m.get(e.dependency).stage>=m.get(e.dependent).stage||e.stage!==m.get(e.dependent).stage)throw Error('Import/stage validation failed: '+e.dependent);if(!Array.isArray(e.points)||e.points.length<2)throw Error('Invalid import geometry');const k=e.dependency+'\0'+e.dependent;if(edgeSet.has(k))throw Error('Duplicate import');edgeSet.add(k);}
 for(const b of d.memberships){if(!m.has(b.module)||b.stage!==m.get(b.module).stage||!b.name||!Array.isArray(b.points)||b.points.length<2)throw Error('Invalid source declaration membership.');}
 for(let i=1;i<d.spine.length;i++)if(!edgeSet.has(d.spine[i-1]+'\0'+d.spine[i]))throw Error('Spine is not an actual path.');
 return d;
}
function nodeColor(n){if(palette===data.palette)return new THREE.Color(n.color);const p=PALETTES[palette],seq=p.seq.split(' ');if(n.spine)return new THREE.Color(p.core);let idx=NS_IDX[n.group]??NS_IDX[n.id.split('.')[1]]??3;return new THREE.Color('#'+seq[idx%seq.length]).lerp(new THREE.Color('#'+seq[(idx+1)%seq.length]),.16+.32*hash(n.id));}
function pathColor(p,type){if(palette===data.palette)return new THREE.Color(p.color);const owner=nodeMap.get(type==='member'?p.module:(p.administrative?p.dependency:p.dependent));const c=p.spine?new THREE.Color(PALETTES[palette].core):nodeColor(owner);if(type==='member')c.lerp(new THREE.Color(PALETTES[palette].ink),.25+.18*hash(p.name));return c;}
const tubeVertex=`
attribute vec3 aColor; attribute float aReveal; attribute float aOpacity; varying vec3 vColor; varying vec3 vNormal; varying float vReveal; varying float vOpacity;
void main(){vColor=aColor;vNormal=normalize(normalMatrix*normal);vReveal=aReveal;vOpacity=aOpacity;gl_Position=projectionMatrix*modelViewMatrix*vec4(position,1.0);}`;
const tubeFragment=`
uniform float uStage; uniform vec3 uBg; uniform float uGlow;
varying vec3 vColor; varying vec3 vNormal; varying float vReveal; varying float vOpacity;
void main(){if(vReveal>uStage)discard;
 float light=0.74+0.26*abs(dot(normalize(vNormal),normalize(vec3(-.37,.72,.63))));
 vec3 c=mix(uBg,vColor*light,clamp(vOpacity,0.,1.));
 if(uGlow>0.5){gl_FragColor=vec4(vColor,0.08);}else{gl_FragColor=vec4(c,1.);}
 #include <tonemapping_fragment>
 #include <colorspace_fragment>
}`;
function tubeMaterial(glow=false){return new THREE.ShaderMaterial({uniforms:{uStage:stageUniform,uBg:bgUniform,uGlow:{value:glow?1:0}},vertexShader:tubeVertex,fragmentShader:tubeFragment,side:THREE.DoubleSide,transparent:glow,depthWrite:!glow,blending:glow?THREE.AdditiveBlending:THREE.NormalBlending});}
function makeTubes(paths,type,sides=5,glow=false){
 let count=0,indexCount=0;for(const p of paths){count+=p.points.length*sides;indexCount+=(p.points.length-1)*sides*6;}
 const pos=new Float32Array(count*3),normal=new Float32Array(count*3),color=new Float32Array(count*3),reveal=new Float32Array(count),opacity=new Float32Array(count),indices=new Uint32Array(indexCount);
 let v=0,ii=0;const tangent=new THREE.Vector3(),previousNormal=new THREE.Vector3(),radial=new THREE.Vector3(),binormal=new THREE.Vector3(),a=new THREE.Vector3(),b=new THREE.Vector3(),point=new THREE.Vector3(),frame=new THREE.Vector3(),axis=new THREE.Vector3();
 for(const p of paths){
  const n=p.points.length,c=pathColor(p,type),rawWidth=Math.max(type==='member'?.007:.008,Number(p.width)||.014),baseRadius=rawWidth*.58*(glow?2.7:1);const start=v;
  for(let i=0;i<n;i++){
   point.fromArray(p.points[i]);a.fromArray(p.points[Math.max(0,i-1)]);b.fromArray(p.points[Math.min(n-1,i+1)]);tangent.subVectors(b,a).normalize();if(tangent.lengthSq()<.01)tangent.set(0,1,0);
   if(i===0){axis.set(Math.abs(tangent.y)<.9?0:1,Math.abs(tangent.y)<.9?1:0,0);previousNormal.crossVectors(tangent,axis).normalize();}
   else{previousNormal.addScaledVector(tangent,-previousNormal.dot(tangent));if(previousNormal.lengthSq()<.0001){axis.set(0,0,1);previousNormal.crossVectors(tangent,axis);}previousNormal.normalize();}
   binormal.crossVectors(tangent,previousNormal).normalize();const f=i/Math.max(1,n-1),widthMod=.84+.16*Math.sin(Math.PI*f)+.08*Math.sin(f*2*Math.PI+hash(p.name||p.dependent)*4);let r=baseRadius*widthMod;
   const stage=p.stage+(type==='member'?.69+.28*f:.02+.61*f);
   for(let k=0;k<sides;k++){const th=k/sides*Math.PI*2;radial.copy(previousNormal).multiplyScalar(Math.cos(th)).addScaledVector(binormal,Math.sin(th));frame.copy(point).addScaledVector(radial,r);pos.set(frame.toArray(),v*3);normal.set(radial.toArray(),v*3);color.set([c.r,c.g,c.b],v*3);reveal[v]=stage;opacity[v]=lightPalette()?Math.pow(p.opacity??1,p.administrative?.8:.37):(p.opacity??1);v++;}
   if(i>0){for(let k=0;k<sides;k++){const x=start+(i-1)*sides+k,y=start+(i-1)*sides+(k+1)%sides,z=start+i*sides+k,w=start+i*sides+(k+1)%sides;indices[ii++]=x;indices[ii++]=y;indices[ii++]=z;indices[ii++]=y;indices[ii++]=w;indices[ii++]=z;}}
  }
 }
 const g=new THREE.BufferGeometry();g.setAttribute('position',new THREE.BufferAttribute(pos,3));g.setAttribute('normal',new THREE.BufferAttribute(normal,3));g.setAttribute('aColor',new THREE.BufferAttribute(color,3));g.setAttribute('aReveal',new THREE.BufferAttribute(reveal,1));g.setAttribute('aOpacity',new THREE.BufferAttribute(opacity,1));g.setIndex(new THREE.BufferAttribute(indices,1));g.computeBoundingSphere();const mesh=new THREE.Mesh(g,tubeMaterial(glow));mesh.frustumCulled=true;return mesh;
}
const pointVertex=`
attribute vec3 aColor; attribute float aReveal; attribute float aRadius; attribute float aMin; varying vec3 vColor; varying float vReveal;
uniform float uScale;void main(){vColor=aColor;vReveal=aReveal;vec4 mv=modelViewMatrix*vec4(position,1.0);gl_Position=projectionMatrix*mv;gl_PointSize=max(aMin,aRadius*uScale/max(0.1,-mv.z)*2.0);}`;
const pointFragment=`
uniform float uStage; varying vec3 vColor;varying float vReveal;
void main(){if(vReveal>uStage)discard;vec2 q=2.*gl_PointCoord-1.;float r=dot(q,q);if(r>1.)discard;float l=.78+.22*max(0.,1.-length(q+vec2(.22,-.22)));gl_FragColor=vec4(vColor*l,1.);
#include <tonemapping_fragment>
#include <colorspace_fragment>
}`;
function makePoints(){
 let n=data.modules.length+data.memberships.length;const p=new Float32Array(n*3),c=new Float32Array(n*3),reveal=new Float32Array(n),radius=new Float32Array(n),size=new Float32Array(n);let i=0;
 for(const x of data.modules){p.set(x.pos,i*3);const v=nodeColor(x);c.set([v.r,v.g,v.b],i*3);radius[i]=x.radius||.03;reveal[i]=x.stage+.65;size[i]=x.spine?5:3;i++;}
 for(const b of data.memberships){p.set(b.points[b.points.length-1],i*3);const v=pathColor(b,'member');c.set([v.r,v.g,v.b],i*3);radius[i]=b.radius||Math.max(.006,b.width*.6);reveal[i]=b.stage+.98;size[i]=Math.max(1.55,b.radius*73);i++;}
 const g=new THREE.BufferGeometry();g.setAttribute('position',new THREE.BufferAttribute(p,3));g.setAttribute('aColor',new THREE.BufferAttribute(c,3));g.setAttribute('aReveal',new THREE.BufferAttribute(reveal,1));g.setAttribute('aRadius',new THREE.BufferAttribute(radius,1));g.setAttribute('aMin',new THREE.BufferAttribute(size,1));g.computeBoundingSphere();return new THREE.Points(g,new THREE.ShaderMaterial({uniforms:{uStage:stageUniform,uScale:pointScale},vertexShader:pointVertex,fragmentShader:pointFragment}));
}
function disposeGroup(){if(!group)return;scene.remove(group);group.traverse(x=>{if(x.geometry)x.geometry.dispose();if(x.material)x.material.dispose();});group=null;selectedMarker=null;}
function theme(){const p=PALETTES[palette];const root=document.documentElement;for(const key of ['bg','surface','surface2','ink','muted','line','accent'])root.style.setProperty('--'+key,p[key]);root.style.colorScheme=lightPalette()?'light':'dark';root.classList.toggle('prism',lightPalette());bgUniform.value.set(p.bg);scene.background=new THREE.Color(p.bg);}
function indexData(){tips=new Map(data.memberships.map(b=>[b.name,b.points.at(-1)]));nodeMap=new Map(data.modules.map(x=>[x.id,x]));importsFrom=new Map();usedBy=new Map();declMap=new Map();
 for(const e of data.imports){if(!importsFrom.has(e.dependent))importsFrom.set(e.dependent,[]);importsFrom.get(e.dependent).push(e.dependency);if(!usedBy.has(e.dependency))usedBy.set(e.dependency,[]);usedBy.get(e.dependency).push(e.dependent);}
 for(const b of data.memberships){if(!declMap.has(b.module))declMap.set(b.module,[]);declMap.get(b.module).push(b.name);}
 bounds=new THREE.Box3();for(const n of data.modules)bounds.expandByPoint(new THREE.Vector3(...n.pos));for(const p of [...data.imports,...data.memberships])for(const x of p.points)bounds.expandByPoint(new THREE.Vector3(...x));center=bounds.getCenter(new THREE.Vector3());
}
function construct(keepCamera=false){dirty=true;clearOverlay();disposeGroup();theme();group=new THREE.Group();scene.add(group);group.add(makeTubes(data.imports,'import',6));group.add(makeTubes(data.memberships,'member',4));if(!lightPalette())group.add(makeTubes(data.imports.filter(e=>e.spine),'import',7,true));group.add(makePoints());selectedMarker=new THREE.Mesh(new THREE.TorusGeometry(.10,.008,6,32),new THREE.MeshBasicMaterial({color:PALETTES[palette].core,depthTest:false,transparent:true,opacity:.95}));selectedMarker.visible=false;group.add(selectedMarker);rebuildLabels();if(!keepCamera)fit();if(selected&&nodeMap.has(selected))showSelected(selected,false,highlight);}
function fit(){if(!bounds)return;controls.enableDamping=false;controls.update();controls.enableDamping=true;const s=bounds.getSize(new THREE.Vector3()),h=s.y*.5,w=s.x*.5,depth=s.z*.5,cameraDist=Math.max(h,w/Math.max(.15,camera.aspect))/Math.tan(THREE.MathUtils.degToRad(camera.fov/2))*1.094+depth*.65;camera.position.copy(center).add(new THREE.Vector3(0,0,cameraDist));camera.near=.03;camera.far=Math.max(130,cameraDist*6);camera.updateProjectionMatrix();controls.target.copy(center);controls.minDistance=.22;controls.maxDistance=cameraDist*4;controls.update();dirty=true;}
function resize(){dirty=true;const r=dom.viewport.getBoundingClientRect();if(r.width===0||r.height===0)return;renderer.setSize(r.width,r.height,false);camera.aspect=r.width/r.height;camera.updateProjectionMatrix();pointScale.value=r.height*renderer.getPixelRatio()/(2*Math.tan(THREE.MathUtils.degToRad(camera.fov/2)));dom.labels.setAttribute('viewBox','0 0 '+dom.shell.clientWidth+' '+dom.shell.clientHeight);}
function initScene(){renderer=new THREE.WebGLRenderer({canvas:dom.canvas,antialias:true,alpha:false,powerPreference:'high-performance'});renderer.setPixelRatio(Math.min(devicePixelRatio||1,1.6));renderer.outputColorSpace=THREE.SRGBColorSpace;scene=new THREE.Scene();camera=new THREE.PerspectiveCamera(39,1,.03,150);controls=new OrbitControls(camera,dom.canvas);controls.addEventListener('change',()=>{dirty=true;});controls.enableDamping=true;controls.dampingFactor=.07;controls.rotateSpeed=.65;controls.zoomSpeed=.75;controls.panSpeed=.85;controls.autoRotateSpeed=.65;controls.enablePan=true;controls.screenSpacePanning=true;new ResizeObserver(()=>{resize();}).observe(dom.viewport);resize();dom.canvas.addEventListener('pointerdown',e=>{pointer={x:e.clientX,y:e.clientY,button:e.button};});dom.canvas.addEventListener('pointerup',e=>{if(pointer&&pointer.button===0&&Math.hypot(e.clientX-pointer.x,e.clientY-pointer.y)<5)pick(e);pointer=null;});}
function createSVG(tag,cls){const e=document.createElementNS(NS,tag);if(cls)e.setAttribute('class',cls);return e;}
function rebuildLabels(){
 dom.shell.classList.toggle('fibers',data.layout==='protein-fibers');
 resize();
 dom.labels.replaceChildren();labels=[];for(let i=0;i<data.labels.length;i++){const item=data.labels[i],node=nodeMap.get(item.module);if(!node)continue;const g=createSVG('g'),p=createSVG('path','label-line'),dot=createSVG('circle','label-dot'),text=createSVG('text','label-text');text.textContent=item.text;g.append(p,dot,text);dom.labels.appendChild(g);labels.push({item,node,g,p,dot,text,side:item.side||(i%2?'right':'left')});}}
function project(v){const rect=dom.viewport.getBoundingClientRect(),shell=dom.shell.getBoundingClientRect();tmp.fromArray(v).project(camera);return {x:rect.left-shell.left+(tmp.x*.5+.5)*rect.width,y:rect.top-shell.top+(-tmp.y*.5+.5)*rect.height,z:tmp.z,inside:tmp.x>=-1.05&&tmp.x<=1.05&&tmp.y>=-1.05&&tmp.y<=1.05&&tmp.z>=-1&&tmp.z<=1};}
function drawLabels(){
 if(!data||!showLabels)return;dom.labels.style.visibility=dom.shell.clientWidth<=650?"hidden":"visible";if(dom.shell.clientWidth<=650)return;
 const H=dom.shell.clientHeight,W=dom.shell.clientWidth,rect=dom.viewport.getBoundingClientRect(),sr=dom.shell.getBoundingClientRect(),L=rect.left-sr.left,R=rect.right-sr.left;
 // Select one common label size against the actual gutter and longest caption.
 const available=Math.min(L,W-R)-32;
 const fs=Math.min(innerWidth>=1700?20:18,Math.floor(available/11.55));
 const active={left:[],right:[]};
 for(const q of labels){const p=project(q.node.pos);if(q.node.stage+.65>stageUniform.value||!p.inside){q.g.style.display='none';continue;}q.g.style.display='';q.proj=p;active[q.side].push(q);}
 for(const side of ['left','right']){
  if(fs<11){for(const q of active[side])q.g.style.display='none';continue;}
  let list=active[side].sort((a,b)=>a.proj.y-b.proj.y);const searchBottom=document.querySelector('.searchbox').getBoundingClientRect().bottom-sr.top;const minY=side==='left'?Math.max(100,searchBottom+fs+4):24,maxY=H-32,slots=Math.max(0,Math.floor((maxY-minY)/(fs*1.45))+1);
  if(list.length>slots){const priority=q=>q.node.id===data.potential||q.node.id===data.target||q.node.label==='Γ-Convergence'?0:q.node.spine?1:2;const keep=new Set([...list].sort((a,b)=>priority(a)-priority(b)).slice(0,slots));for(const q of list)if(!keep.has(q))q.g.style.display='none';list=list.filter(q=>keep.has(q));}
  const gap=Math.min(fs*2.05,Math.max(fs*1.45,(maxY-minY)/Math.max(1,list.length-1)));let prev=minY-gap;
  for(const q of list){q.y=Math.max(Math.min(q.proj.y,maxY),prev+gap,minY);prev=q.y;}
  for(let i=list.length-1;i>=0;i--)list[i].y=Math.min(list[i].y,i===list.length-1?maxY:list[i+1].y-gap);
  for(const q of list){q.text.style.fontSize=fs+'px';
   const a=q.proj,y=q.y,sideLeft=side==='left',tx=sideLeft?14:W-14;
   const end=tx+(sideLeft?1:-1)*(q.text.getComputedTextLength()+fs*.63);
   const c=palette===data.palette?q.item.color:nodeColor(q.node).getStyle();q.p.setAttribute('d','M'+a.x.toFixed(1)+','+a.y.toFixed(1)+' C'+(a.x+(end-a.x)*.42).toFixed(1)+','+a.y.toFixed(1)+' '+(end-(end-a.x)*.24).toFixed(1)+','+(y-fs*.33).toFixed(1)+' '+end.toFixed(1)+','+(y-fs*.33).toFixed(1));q.p.setAttribute('stroke',c);q.dot.setAttribute('cx',end);q.dot.setAttribute('cy',y-fs*.33);q.dot.setAttribute('fill',c);q.text.setAttribute('x',tx);q.text.setAttribute('y',y);q.text.setAttribute('text-anchor',sideLeft?'start':'end');q.text.setAttribute('fill',c);}
 }
}
function setStage(x,update=true){if(highlight&&x<data.max_stage+1)closeDetail();dirty=true;const max=data.max_stage+1;stageUniform.value=Math.max(0,Math.min(max,x));dom.slider.value=stageUniform.value;const i=Math.floor(stageUniform.value),bucket=Math.floor(stageUniform.value-.65);if(update&&(bucket!==reached||stageUniform.value>=max)){reached=bucket;const n=data.modules.filter(x=>x.stage+.65<=stageUniform.value).length;$('stageReadout').textContent=stageUniform.value>=max?'Complete':'Dependency stage '+Math.min(data.max_stage,i);$('reachedReadout').textContent=fmt(n)+' / '+fmt(data.modules.length)+' modules';}if(stageUniform.value>=max&&play)stopPlay();}
function stopPlay(){play=false;$('playBtn').textContent='Play build';$('playBtn').setAttribute('aria-label','Play build');}
function togglePlay(){if(play){stopPlay();return;}if(stageUniform.value>=data.max_stage+.99)setStage(.66);play=true;$('playBtn').textContent='Pause build';$('playBtn').setAttribute('aria-label','Pause build');}
function tick(now){requestAnimationFrame(tick);const dt=Math.min(.1,(now-last)/1000||0);last=now;if(play)setStage(stageUniform.value+dt*(data.max_stage+1)/32*Number($('speed').value));controls.update();if(!dirty&&!play&&!autoOrbit)return;dirty=false;camera.updateMatrixWorld(true);if(selectedMarker&&selected&&nodeMap.has(selected)){selectedMarker.visible=nodeMap.get(selected).stage+.65<=stageUniform.value;selectedMarker.position.fromArray(highlight?tips.get(highlight):nodeMap.get(selected).pos);selectedMarker.quaternion.copy(camera.quaternion);}drawLabels();renderer.render(scene,camera);}
function mk(tag,cls,text){const e=document.createElement(tag);if(cls)e.className=cls;if(text!==undefined)e.textContent=text;return e;}
function makeButton(text,handler,cls=''){const e=mk('button',cls,text);e.type='button';e.addEventListener('click',handler);return e;}
function addSection(title,items,type,activeDecl){const sec=mk('section','detail-section');sec.append(mk('h3','',title+' · '+fmt(items.length)));if(!items.length){sec.append(mk('p','empty','None in this captured source graph.'));return sec;}const ul=mk('ul');for(const n of items){const li=mk('li');if(type==='module')li.append(makeButton(n,()=>showSelected(n,true),'detail-link'));else{li.className='declaration'+(n===activeDecl?' selected':'');li.append(makeButton(n,()=>jump(n),'detail-link'));}ul.append(li);}sec.append(ul);return sec;}
function clearOverlay(){
 if(!overlay)return;
 group.remove(overlay);
 overlay.traverse(o=>{o.geometry?.dispose();o.material?.dispose();});
 overlay=null;
}
function trace(id,deep=false){
 clearOverlay();
 const first=new Set(refs.direct.get(id).map(e=>e.target));
 const all=deep?refs.closure(id):first;
 const origin=tips.get(id);
 overlay=new THREE.Group();
 group.add(overlay);
 const segments=[];
 const markers=(names,color,size)=>{
  const geo=new THREE.BufferGeometry().setFromPoints([...names].map(name=>new THREE.Vector3(...tips.get(name))));
  const mat=new THREE.PointsMaterial({size:size*renderer.getPixelRatio(),sizeAttenuation:false,depthTest:false,transparent:true,color});
  mat.onBeforeCompile=shader=>{
   shader.fragmentShader=shader.fragmentShader.replace('void main() {','void main() { if(distance(gl_PointCoord,vec2(.5))>.5) discard;');
  };
  const points=new THREE.Points(geo,mat);
  points.renderOrder=5;
  overlay.add(points);
 };
 for(const name of first)segments.push(new THREE.Vector3(...origin),new THREE.Vector3(...tips.get(name)));
 const color=lightPalette()?'#00717c':'#59f6ce';
 const links=new THREE.LineSegments(new THREE.BufferGeometry().setFromPoints(segments),
   new THREE.LineDashedMaterial({color,dashSize:.065,gapSize:.035,transparent:true,opacity:.85,depthTest:false}));
 links.computeLineDistances();
 links.renderOrder=4;
 overlay.add(links);
 if(deep)markers([...all].filter(x=>!first.has(x)), lightPalette()?'#7442ae':'#ba8eff',5);
 markers(first,color,8);
 markers([id],lightPalette()?'#c70e59':'#ff809f',9);
 overlay.userData={id,direct:first.size,highlighted:all.size};
 dirty=true;
}
function jump(id){showSelected(refs.nodes.get(id).module,false,id);}
function referenceList(title,items,key){
 const s=mk('section','detail-section');
 s.append(mk('h3','',title+' · '+fmt(items.length)));
 const ul=mk('ul');
 for(const e of items){
  const li=mk('li'),name=e[key];
  const b=makeButton(name,()=>jump(name),'detail-link');
  li.append(b,mk('small','roles',e.kinds.map(k=>({proof:'proof term',body:'definition body',kernel_metadata:'kernel metadata',type:'type'})[k]||k).join(' · ')));
  ul.append(li);
 }
 s.append(ul);return s;
}
function sourceLink(actions,path,line){
 if(!config.repository||!config.repository.startsWith('https://')||!data.source_commit||data.source_tree_dirty)return;
 const a=mk('a','','View source ↗');
 a.href=config.repository.replace(/\/$/,'')+'/blob/'+encodeURIComponent(data.source_commit)+'/'+path.split('/').map(encodeURIComponent).join('/')+(line?'#L'+line:'');
 a.target='_blank';a.rel='noopener noreferrer';actions.append(a);
}
function declarationView(name){
 const item=refs.nodes.get(name),box=dom.detail;
 box.replaceChildren(mk('h2','detail-title',name.split('.').at(-1)),mk('div','detail-code',name));
 const badges=mk('div','badges');
 for(const value of [item.kind,item.private?'private':'public',item.generated?'generated':'',item.self_reference?'self-reference':''].filter(Boolean))badges.append(mk('span','badge',value));
 box.append(badges,makeButton('Module view · '+item.module,()=>showSelected(item.module,false),'detail-link'));
 box.append(mk('div','detail-code',item.source+(item.line?':'+item.line:' · line unavailable')));
 if(item.origins.length>1)box.append(mk('p','scope','Also emitted in '+item.origins.filter(m=>m!==item.module).join(', ')));
 const actions=mk('div','actions');
 const copy=makeButton('Copy name',async()=>{
  try{await navigator.clipboard.writeText(name);}catch{
   const t=mk('textarea');t.value=name;box.append(t);t.select();const ok=document.execCommand('copy');t.remove();if(!ok)return;
  }
  copy.textContent='Copied';
 });
 actions.append(copy,makeButton('Focus tip',()=>focusNode({pos:tips.get(name)})));
 sourceLink(actions,item.source,item.line);
 box.append(actions);
 for(const claim of item.claims){
  const c=proofs.claims[claim];
  box.append(mk('h3','claim','Scientific claim · '+claim),mk('p','scope',c.scope));
 }
 if(!item.claims.length)box.append(mk('p','scope','No catalogued claim for this declaration.'));
 const deeper=refs.closure(name);
 const details=mk('details','transitive');
 details.append(mk('summary','','Transitive dependencies · '+fmt(deeper.size)));
 details.ontoggle=()=>{
  if(highlight!==name||!details.isConnected)return;
  if(details.open&&!details.querySelector('section'))details.append(addSection('All reachable declarations',[...deeper],'declaration'));
  trace(name,details.open);
 };
 box.append(mk('p','scope legend','Rose marks the selection. Teal marks direct dependencies. Expand to see indirect dependencies in violet.'),details,
   referenceList('Direct dependencies',refs.direct.get(name),'target'), referenceList('Used by',refs.users.get(name),'source'));
 trace(name);
}

function showSelected(id,focus=false,decl=null){const n=nodeMap.get(id);if(!n)return;clearOverlay();selected=id;highlight=decl;stopPlay();if(decl)setStage(data.max_stage+1);$('detailTitle').textContent=decl?'Declaration view':'Module view';dirty=true;const s=n.stage+.99;if(s>stageUniform.value){stopPlay();setStage(s);}dom.inspector.hidden=false;dom.inspector.scrollTop=0;resize();dom.detail.replaceChildren();
 if(decl){declarationView(decl);fit();selectedMarker.scale.setScalar(1.45);return;}
 const heading=mk('h2','detail-title',n.label||n.id.split('.').at(-1));dom.detail.append(heading,mk('div','detail-code',n.id));const badges=mk('div','badges');for(const b of ['Stage '+n.stage,(n.group||'Lean module'),n.spine?'Highlighted import path':null].filter(Boolean))badges.append(mk('span','badge',b));dom.detail.append(badges);
 const actions=mk('div','actions');actions.append(makeButton('Focus node',()=>focusNode(n)),makeButton('Copy module name',async e=>{try{await navigator.clipboard.writeText(n.id);const button=dom.detail.querySelector('.actions button:nth-child(2)');if(button)button.textContent='Copied';}catch{const x=mk('textarea');x.value=n.id;document.body.append(x);x.select();document.execCommand('copy');x.remove();}}));
 dom.detail.append(mk('div','detail-code',n.source_path));sourceLink(actions,n.source_path);dom.detail.append(actions);
 dom.detail.append(addSection('Declarations',(declMap.get(id)||[]).slice().sort(), 'declaration',decl));dom.detail.append(addSection('Imports',(importsFrom.get(id)||[]).slice().sort(),'module'));dom.detail.append(addSection('Imported by',(usedBy.get(id)||[]).slice().sort(),'module'));
 if(focus)focusNode(n);if(selectedMarker){selectedMarker.position.fromArray(n.pos);selectedMarker.scale.setScalar(Math.max(1,n.radius/.045));selectedMarker.visible=true;}

}
function focusNode(n){const target=new THREE.Vector3(...n.pos),delta=target.clone().sub(controls.target);controls.target.copy(target);camera.position.add(delta);const dir=camera.position.clone().sub(target).normalize(),distance=Math.min(camera.position.distanceTo(target),7.2);camera.position.copy(target).addScaledVector(dir,distance);controls.update();}
function closeDetail(){clearOverlay();dirty=true;dom.inspector.hidden=true;selected=null;highlight=null;if(selectedMarker)selectedMarker.visible=false;resize();fit();}
function pick(e){const shell=dom.shell.getBoundingClientRect(),x=e.clientX-shell.left,y=e.clientY-shell.top;let best=null,score=Infinity;for(const n of data.modules){if(n.stage+.65>stageUniform.value)continue;const p=project(n.pos);if(!p.inside)continue;const distance=Math.hypot(p.x-x,p.y-y);if(distance>13)continue;const val=distance+(p.z+1)*.75;if(val<score){score=val;best=n;}}let hit=null;
 for(const b of data.memberships){
  if(b.stage+.98>stageUniform.value)continue;
  const p=project(tips.get(b.name));
  const d=Math.hypot(p.x-x,p.y-y);
  if(p.inside&&d<7&&d+2<score){score=d+2;hit=b.name;}
 }
 if(hit)jump(hit);else if(best)showSelected(best.id,false);}
function search(){dirty=true;const q=dom.search.value.trim().toLowerCase();dom.results.replaceChildren();if(!q){dom.results.hidden=true;return;}const matches=[];for(const n of data.modules){const lower=n.id.toLowerCase(),label=(n.label||'').toLowerCase();if(lower.includes(q)||label.includes(q))matches.push({module:n.id,title:n.label||n.id,score:lower===q?0:label===q?1:lower.startsWith(q)?2:3});for(const d of declMap.get(n.id)||[])if(d.toLowerCase().includes(q))matches.push({module:n.id,title:d,decl:d,score:d.toLowerCase()===q||d.toLowerCase().split('.').at(-1)===q?-1:4});}
 matches.sort((a,b)=>a.score-b.score||a.title.localeCompare(b.title));for(const x of matches.slice(0,20)){const b=makeButton('',()=>{dom.search.blur();showSelected(x.module,true,x.decl);dom.results.hidden=true;dirty=true;dom.search.value=x.decl||x.module;},'result');b.append(mk('span','',x.title),mk('small','',x.module));dom.results.append(b);}if(!matches.length)dom.results.append(mk('p','empty','No matching source module or declaration.'));dom.results.hidden=false;}
function chooseLayout(key,keepCamera=false){variant=key;dom.loader.hidden=false;requestAnimationFrame(()=>setTimeout(()=>{try{data=validate(catalog[key]);indexData();construct(keepCamera);dom.slider.max=data.max_stage+1;reached=-1;setStage(data.max_stage+1);$('metrics').textContent=fmt(proofs.counts.public_theorems)+' Public Theorems · '+fmt(data.modules.length)+' Modules · '+fmt(data.memberships.length)+' Declarations · '+fmt(proofs.edges.length)+' Direct Dependencies';$('sourcePin').textContent='Lean source · '+(data.source_commit||'local').slice(0,12)+(data.source_tree_dirty?' · modified checkout':'');$('aboutSource').textContent='Source: '+(data.source_commit||'local checkout')+(data.source_tree_dirty?' (modified checkout; not identical to commit)':'')+'. '+fmt(data.modules.length)+' modules in the selected local import closure.';dom.loader.hidden=true;if(document.activeElement===dom.search)search();else dom.results.hidden=true;}catch(e){fail(e);}},20));}
function fail(err){console.error(err);dom.loader.hidden=true;dom.error.hidden=false;dom.error.textContent='Could not initialize the 3D atlas: '+err.message+'. Try a WebGL-enabled browser.';}
function bind(){for(const [k,d] of Object.entries(catalog)){const opt=mk('option','',k==='protein-fibers'?'Protein Fibers':k==='dendrite'?'Dendrite':k);opt.value=k;dom.layout.append(opt);}for(const [key,p] of Object.entries(PALETTES)){const opt=mk('option','',p.name);opt.value=key;dom.palette.append(opt);}dom.layout.value=variant;dom.palette.value=palette;
 dom.layout.addEventListener('change',()=>chooseLayout(dom.layout.value));dom.palette.addEventListener('change',()=>{const current=stageUniform.value;palette=dom.palette.value;dom.loader.hidden=false;setTimeout(()=>{try{construct(true);reached=-1;setStage(current);dom.loader.hidden=true;}catch(e){fail(e);}},10);});
 $('resetView').onclick=fit;$('toggleLabels').onclick=()=>{showLabels=!showLabels;$('toggleLabels').classList.toggle('on',showLabels);$('toggleLabels').setAttribute('aria-pressed',String(showLabels));dom.shell.classList.toggle('labels-off',!showLabels);dom.labels.classList.toggle('label-off',!showLabels);setTimeout(()=>{resize();fit();},0);};
 $('playBtn').onclick=togglePlay;$('completeBtn').onclick=()=>{stopPlay();setStage(data.max_stage+1);};$('stepBack').onclick=()=>{stopPlay();setStage(Math.max(0,Math.ceil(stageUniform.value)-1));};$('stepNext').onclick=()=>{stopPlay();setStage(Math.min(data.max_stage+1,Math.floor(stageUniform.value)+1));};dom.slider.addEventListener('input',()=>{stopPlay();setStage(Number(dom.slider.value));});
 $('orbitBtn').onclick=()=>{autoOrbit=!autoOrbit;dirty=true;controls.autoRotate=autoOrbit;$('orbitBtn').classList.toggle('on',autoOrbit);$('orbitBtn').setAttribute('aria-pressed',String(autoOrbit));};
 $('closePanel').onclick=closeDetail;dom.search.addEventListener('input',search);dom.search.addEventListener('keydown',e=>{if(e.key==='Enter'){e.preventDefault();dom.results.querySelector('.result')?.click();}if(e.key==='Escape')dom.results.hidden=true;});document.addEventListener('pointerdown',e=>{if(!dom.search.parentElement.contains(e.target)){dom.results.hidden=true;dirty=true;}});
 $('aboutBtn').onclick=()=>$('about').showModal();$('closeAbout').onclick=$('aboutOK').onclick=()=>$('about').close();document.addEventListener('keydown',e=>{if(e.target.matches('input,select,textarea,button'))return;if(e.code==='Space'){e.preventDefault();togglePlay();}if(e.key==='Escape')closeDetail();});
}
try{const payload=JSON.parse($('atlas-data').textContent);({catalog,proofs,config}=payload);for(const d of Object.values(catalog))for(const m of d.modules)if(payload.concepts[m.id])m.label=payload.concepts[m.id];refs=references(proofs);$('credits').textContent=payload.credits;variant=catalog.dendrite?'dendrite':Object.keys(catalog)[0];if(!variant)throw Error('No graph datasets embedded');palette=PALETTES[catalog[variant].palette]?catalog[variant].palette:'noctilux';initScene();bind();chooseLayout(variant);requestAnimationFrame(tick);window.__ATLAS_QA__={getData:()=>data,getReveal:()=>stageUniform.value,getCamera:()=>camera.position.toArray(),getLabelVisibility:()=>labels.filter(l=>l.g.style.display!=='none').length,select:n=>showSelected(n,true),getSelected:()=>selected,getOverlay:()=>overlay?.userData,project:v=>project(v),getRenderInfo:()=>renderer.info.render};}catch(e){fail(e);}
