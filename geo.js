{
/* ============================================================
   Dessin géométrique
   - les objets (points, droites, cercles…) dépendent les uns des autres :
     déplacer un point libre met à jour toute la figure
   - les coordonnées sont en px de la feuille (96 ppp) : 1 mm = MM px
   ============================================================ */
const $=id=>document.getElementById(id);
const sheet=$('sheet'),cv=$('cv'),c=cv.getContext('2d'),wrap=$('wrap');
const MM=96/25.4,TAU=Math.PI*2;
const FORMATS={A4:{w:794,h:1123,label:'A4'},A3:{w:1123,h:1587,label:'A3'},carre:{w:1000,h:1000,label:'Carré'},infini:{w:1000,h:1000,label:'Toile infinie',inf:true}};
const isInf=()=>S.page?.f==='infini';
// origine des axes : (0,0) sur la toile infinie, centre de la feuille sinon
const origin=()=>isInf()?[0,0]:[W/2,H/2];
const AX_X='#2f9e5b',AX_Y='#d6453d';
const COLORS=['#1d2433','#2f6fd6','#d6453d','#2f9e5b','#e8a21a'];
const SEL='#2f6fd6',BG_DEFAULT='#ffffff';
const INST0={ruler:{on:false,x:120,y:260,a:0},square:{on:false,x:160,y:640,a:0},prot:{on:false,x:420,y:520,a:0},compass:{on:false,nx:300,ny:820,px:430,py:820}};
// outils qui tracent une ligne : chacun garde son style (trait plein ou trait de construction en pointillés)
const STYLED=['segment','line','ray','perp','par','medi','bis','circle','report','arc','angleval','compass'];
const S={tool:'segment',color:COLORS[0],size:2,dashBy:{},magnet:true,unit:'cm',axes:false,rulers:true,showPoints:true,showLen:true,showNames:true,bg:null,page:null,inst:structuredClone(INST0)};
const dashOf=t=>!!S.dashBy[t];
let objs=[],past=[],future=[],sel=new Set(),nid=1,W=794,H=1123,dpr=1,Z=1,OX=0,OY=0,VW=0,VH=0,fitted=true;
let pending=[],mouse=null,snapNow=null,drag=null,pan=null,space=false,hoverObj=null,arcSweep=0,arcLast=null;

// --- sauvegarde locale
try{
  const o=JSON.parse(localStorage.getItem('geometrie')||'null');
  if(o){const inst=o.S&&o.S.inst;Object.assign(S,o.S||{});S.inst={...structuredClone(INST0),...(inst||{})};objs=o.objs||[]}
}catch(e){}
nid=objs.reduce((m,o)=>Math.max(m,o.id+1),1);
if(!S.dashBy||typeof S.dashBy!=='object')S.dashBy={};delete S.dash;
const save=()=>{try{localStorage.setItem('geometrie',JSON.stringify({S,objs}))}catch(e){}};

// --- historique
function commit(keep){past.push(JSON.stringify(objs));if(past.length>150)past.shift();future=[];if(!keep)lastXf=null} // toute autre action arrête Ctrl+D
function undo(){if(!past.length)return;future.push(JSON.stringify(objs));objs=JSON.parse(past.pop());pending=[];sel.clear();save();render()}
function redoF(){if(!future.length)return;past.push(JSON.stringify(objs));objs=JSON.parse(future.pop());pending=[];sel.clear();save();render()}

// --- vecteurs
const sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],mul=(a,k)=>[a[0]*k,a[1]*k];
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1],cross=(a,b)=>a[0]*b[1]-a[1]*b[0],len=a=>Math.hypot(a[0],a[1]);
const norm=a=>{const l=len(a)||1;return[a[0]/l,a[1]/l]},perp=a=>[-a[1],a[0]];
const rot=(a,t)=>[a[0]*Math.cos(t)-a[1]*Math.sin(t),a[0]*Math.sin(t)+a[1]*Math.cos(t)];
const ang=a=>Math.atan2(a[1],a[0]);
const mod=(x,m)=>((x%m)+m)%m;
const fmtNum=(v,d=1)=>(+v.toFixed(d)).toString().replace('.',',');
const cm=px=>S.unit==='mm'?fmtNum(px/MM,1)+' mm':fmtNum(px/MM/10,1)+' cm'; // longueur dans l'unité choisie

// --- noms des points : A, B, … Z, A1, B1, …
function nextName(){
  const used=new Set(objs.filter(o=>o.name).map(o=>o.name));
  for(let k=0;;k++)for(let i=0;i<26;i++){const n=String.fromCharCode(65+i)+(k?k:'');if(!used.has(n))return n}
}
const POINTS=new Set(['pt','on','mid','int','rot']);

// --- calcul de la figure
let G=new Map();
const P=id=>{const g=G.get(id);return g&&g.pt?[g.x,g.y]:null};
const L=id=>{const g=G.get(id);return g&&g.ln?g:null};
const lineFrom=(a,b,kind)=>{const v=sub(b,a),l=len(v);if(l<1e-9)return null;return{ln:1,p:a,d:mul(v,1/l),t0:kind==='line'?-Infinity:0,t1:kind==='seg'?l:Infinity,kind}};
function geom(o){
  switch(o.t){
    case'pt':return{pt:1,x:o.x,y:o.y};
    case'on':{const b=G.get(o.o);if(!b)return null;
      if(b.ln){const k=Math.max(b.t0,Math.min(b.t1,o.k)),q=add(b.p,mul(b.d,k));return{pt:1,x:q[0],y:q[1]}}
      if(b.ci){const q=add(b.c,[b.r*Math.cos(o.k),b.r*Math.sin(o.k)]);return{pt:1,x:q[0],y:q[1]}}return null}
    case'mid':{const a=P(o.a),b=P(o.b);if(!a||!b)return null;return{pt:1,x:(a[0]+b[0])/2,y:(a[1]+b[1])/2}}
    case'int':{const A=G.get(o.o1),B=G.get(o.o2);if(!A||!B)return null;const q=inter(A,B)[o.i];return q?{pt:1,x:q[0],y:q[1]}:null}
    case'rot':{const v=P(o.v),a=P(o.a);if(!v||!a)return null;const q=add(v,rot(sub(a,v),-o.deg*Math.PI/180));return{pt:1,x:q[0],y:q[1]}}
    case'seg':case'line':case'ray':{const a=P(o.a),b=P(o.b);return a&&b?lineFrom(a,b,o.t):null}
    case'perp':case'par':{const l=L(o.l),q=P(o.p);if(!l||!q)return null;return{ln:1,p:q,d:o.t==='perp'?perp(l.d):l.d,t0:-Infinity,t1:Infinity,kind:'line'}}
    case'medi':{const a=P(o.a),b=P(o.b);if(!a||!b||len(sub(b,a))<1e-9)return null;return{ln:1,p:mul(add(a,b),.5),d:perp(norm(sub(b,a))),t0:-Infinity,t1:Infinity,kind:'line'}}
    case'bis':{const a=P(o.a),v=P(o.v),b=P(o.b);if(!a||!v||!b)return null;let u=add(norm(sub(a,v)),norm(sub(b,v)));if(len(u)<1e-9)u=perp(norm(sub(a,v)));return{ln:1,p:v,d:norm(u),t0:0,t1:Infinity,kind:'ray'}}
    case'circ':{const ce=P(o.c),q=P(o.p);if(!ce||!q)return null;return{ci:1,c:ce,r:len(sub(q,ce))}}
    case'circd':{const ce=P(o.c),a=P(o.a),b=P(o.b);if(!ce||!a||!b)return null;return{ci:1,c:ce,r:len(sub(b,a))}}
    case'arc':{const ce=P(o.c),q=P(o.p),e=P(o.q);if(!ce||!q||!e)return null;return{ci:1,c:ce,r:len(sub(q,ce)),arc:[ang(sub(q,ce)),ang(sub(e,ce)),o.ccw]}}
    case'arcfix':{if(o.sw!=null)return{ci:1,c:[o.cx,o.cy],r:o.r,arc:Math.abs(o.sw)>=TAU-1e-9?null:[o.a0,o.a0+o.sw,o.sw<0]};
      return{ci:1,c:[o.cx,o.cy],r:o.r,arc:o.full?null:[o.a0,o.a1,o.ccw]}}
    case'paint':return{paint:1,polys:o.polys,fill:o.fill};
    case'shape':return{shape:1,polys:o.polys,fill:o.fill}; // forme issue du Pathfinder
    case'guide':return o.y!=null?{ln:1,p:[0,o.y],d:[1,0],t0:-Infinity,t1:Infinity,kind:'line',guide:1}:{ln:1,p:[o.x,0],d:[0,1],t0:-Infinity,t1:Infinity,kind:'line',guide:1}; // repère tiré d'une règle
    // éléments figés : ils gardent leur forme mais ne dépendent plus de rien
    case'lnfix':return{ln:1,p:[o.px,o.py],d:[o.dx,o.dy],t0:o.t0==null?-Infinity:o.t0,t1:o.t1==null?Infinity:o.t1,kind:o.kind};
    case'cotefix':{const A=[o.ax,o.ay],B=[o.bx,o.by];return{co:1,A,B,n:perp(norm(sub(B,A))),off:o.off}}
    case'coterfix':return{co:1,radial:1,c:[o.cx,o.cy],r:o.r,ang:o.ang};
    case'angfix':return{an:1,v:[o.vx,o.vy],a0:o.a0,a1:o.a1,ccw:o.ccw,deg:o.deg};
    case'cote':{const a=P(o.a),b=P(o.b);if(!a||!b||len(sub(b,a))<1e-9)return null;return{co:1,A:a,B:b,n:perp(norm(sub(b,a))),off:o.off}}
    case'coter':{const g=G.get(o.o);if(!g||!g.ci)return null;return{co:1,radial:1,c:g.c,r:g.r,ang:o.ang}}
    case'ang':{const a=P(o.a),v=P(o.v),b=P(o.b);if(!a||!v||!b)return null;
      const a0=ang(sub(a,v)),a1=ang(sub(b,v));let d=mod(a1-a0,TAU);const ccw=d>Math.PI;const deg=(ccw?TAU-d:d)*180/Math.PI;
      return{an:1,v,a0,a1,ccw,deg}}
  }
  return null;
}
function compute(){G=new Map();for(const o of objs)G.set(o.id,geom(o))}
function onArc(t,arc){
  if(!arc)return true;const[a0,a1,ccw]=arc,e=1e-6;
  return ccw?mod(a0-t,TAU)<=mod(a0-a1,TAU)+e:mod(t-a0,TAU)<=mod(a1-a0,TAU)+e;
}
const inRange=(g,t)=>t>=g.t0-1e-6&&t<=g.t1+1e-6;
function inter(A,B){ // intersections (avec null aux positions écartées, pour garder des indices stables)
  if(A.ln&&B.ln){
    const cr=cross(A.d,B.d);if(Math.abs(cr)<1e-9)return[];
    const w=sub(B.p,A.p),t=cross(w,B.d)/cr,s=cross(w,A.d)/cr;
    return[inRange(A,t)&&inRange(B,s)?add(A.p,mul(A.d,t)):null];
  }
  if(A.ci&&B.ln)return inter(B,A);
  if(A.ln&&B.ci){
    const f=sub(A.p,B.c),b=dot(f,A.d),q=dot(f,f)-B.r*B.r,disc=b*b-q;if(disc<0)return[];
    const r=Math.sqrt(disc);
    return[-b-r,-b+r].map(t=>{if(!inRange(A,t))return null;const p=add(A.p,mul(A.d,t));return onArc(ang(sub(p,B.c)),B.arc)?p:null});
  }
  if(A.ci&&B.ci){
    const dv=sub(B.c,A.c),d=len(dv);if(d<1e-9||d>A.r+B.r+1e-9||d<Math.abs(A.r-B.r)-1e-9)return[];
    const a=(A.r*A.r-B.r*B.r+d*d)/(2*d),h=Math.sqrt(Math.max(0,A.r*A.r-a*a)),m=add(A.c,mul(dv,a/d)),n=mul(perp(dv),h/d);
    return[add(m,n),sub(m,n)].map(p=>onArc(ang(sub(p,A.c)),A.arc)&&onArc(ang(sub(p,B.c)),B.arc)?p:null);
  }
  return[];
}
function distTo(g,q){ // distance d'un point à un objet
  if(g.pt)return len(sub(q,[g.x,g.y]));
  if(g.ln){const t=Math.max(g.t0,Math.min(g.t1,dot(sub(q,g.p),g.d)));return len(sub(q,add(g.p,mul(g.d,t))))}
  if(g.ci){const v=sub(q,g.c),t=ang(v);if(onArc(t,g.arc))return Math.abs(len(v)-g.r);
    const e=[g.arc[0],g.arc[1]].map(a=>add(g.c,[g.r*Math.cos(a),g.r*Math.sin(a)]));return Math.min(...e.map(p=>len(sub(q,p))))}
  if(g.an){const R=ANG_R,v=sub(q,g.v),t=ang(v);return onArc(t,[g.a0,g.a1,g.ccw])?Math.abs(len(v)-R):1e9}
  if(g.co){const[a,b]=coteEnds(g);return segProj(q,a,b).d}
  if(g.paint)return hitCtx.isPointInPath(paintPath(g),q[0],q[1],'evenodd')?tolPx()*.95:1e9; // les traits proches passent avant
  if(g.shape){let d=1e9;for(const r of g.polys)for(let i=0;i<r.length;i++)d=Math.min(d,segProj(q,r[i],r[(i+1)%r.length]).d);
    if(g.fill&&hitCtx.isPointInPath(paintPath(g),q[0],q[1],'evenodd'))d=Math.min(d,tolPx()*.95);return d}
  return 1e9;
}
const ANG_R=22;

// --- dépendances
const REFS=['a','b','v','c','p','q','l','o','o1','o2'];
const FIX=new Set(['lnfix','cotefix','coterfix','angfix']);
// fige un élément à sa place actuelle : il ne dépend plus des autres (même forme, même style, même nom)
function freezeObj(o){
  const g=G.get(o.id);if(!g)return false;
  const keep={id:o.id,color:o.color,size:o.size,dash:o.dash,name:o.name,grp:o.grp};
  let n=null;
  if(g.pt)n={t:'pt',x:g.x,y:g.y};
  else if(g.ln)n={t:'lnfix',px:g.p[0],py:g.p[1],dx:g.d[0],dy:g.d[1],t0:isFinite(g.t0)?g.t0:null,t1:isFinite(g.t1)?g.t1:null,kind:g.kind};
  else if(g.ci){const sw=g.arc?sweepOf(g):null;n={t:'arcfix',cx:g.c[0],cy:g.c[1],r:g.r,a0:sw?sw.a0:0,sw:sw?sw.sw:TAU}}
  else if(g.co)n=g.radial?{t:'coterfix',cx:g.c[0],cy:g.c[1],r:g.r,ang:g.ang}:{t:'cotefix',ax:g.A[0],ay:g.A[1],bx:g.B[0],by:g.B[1],off:g.off};
  else if(g.an)n={t:'angfix',vx:g.v[0],vy:g.v[1],a0:g.a0,a1:g.a1,ccw:g.ccw,deg:g.deg};
  if(!n)return false;
  for(const k of Object.keys(o))delete o[k];
  Object.assign(o,keep,n);if(o.name==null)delete o.name;if(o.grp==null)delete o.grp;return true;
}
// supprimer un seul élément : ce qui était construit à partir de lui reste en place, figé
function removeOnly(id){
  compute();
  for(const o of objs)if(o.id!==id&&REFS.some(k=>o[k]===id))freezeObj(o);
  const before=objs.length;objs=objs.filter(o=>o.id!==id);
  return before-objs.length;
}
const removeWithDeps=removeOnly; // les éléments sont indépendants : on n'efface jamais ce qui en dépend

// --- création d'objets
function addObj(o){
  o.id=nid++;o.color=S.color;o.size=S.size;o.dash=dashOf(S.tool);
  if(POINTS.has(o.t))o.name=nextName();
  objs.push(o);compute();return o.id;
}
const tolPx=()=>10/Z; // tolérance de clic : 10 px à l'écran
let altDown=false;
function snapAt(q,opt={}){
  if((!S.magnet||altDown)&&!opt.hit)return{type:'free',x:q[0],y:q[1]}; // aimant désactivé
  const T=tolPx();let best=null;
  for(const o of objs){const g=G.get(o.id);if(g&&g.pt){const d=len(sub(q,[g.x,g.y]));if(d<T&&(!best||d<best.d))best={d,type:'pt',id:o.id,x:g.x,y:g.y}}}
  if(best)return best;
  const curves=objs.filter(o=>{const g=G.get(o.id);return g&&(g.ln||g.ci)&&distTo(g,q)<T*2});
  for(let i=0;i<curves.length;i++)for(let j=i+1;j<curves.length;j++){
    inter(G.get(curves[i].id),G.get(curves[j].id)).forEach((p,k)=>{if(!p)return;const d=len(sub(q,p));if(d<T&&(!best||d<best.d))best={d,type:'int',o1:curves[i].id,o2:curves[j].id,i:k,x:p[0],y:p[1]}});
  }
  if(best)return best;
  if(opt.pointsOnly)return{type:'free',x:q[0],y:q[1]};
  for(const o of curves){const g=G.get(o.id),d=distTo(g,q);if(d<T&&(!best||d<best.d)){
    if(g.ln){const k=Math.max(g.t0,Math.min(g.t1,dot(sub(q,g.p),g.d))),p=add(g.p,mul(g.d,k));best={d,type:'on',o:o.id,k,x:p[0],y:p[1]}}
    else if(onArc(ang(sub(q,g.c)),g.arc)){const k=ang(sub(q,g.c)),p=add(g.c,[g.r*Math.cos(k),g.r*Math.sin(k)]);best={d,type:'on',o:o.id,k,x:p[0],y:p[1]}}
  }}
  if(best)return best;
  // espacement identique entre parallèles
  {const sp=spacingSnap(q,T);if(sp)return{...sp,d:sp.e,type:'free',edge:1}}
  // origine et axes (quand ils sont affichés)
  if(S.axes){const o=origin(),d=len(sub(q,o));if(d<T)return{d,type:'free',x:o[0],y:o[1],edge:1};
    for(const[a,b]of[[[o[0]-1e6,o[1]],[o[0]+1e6,o[1]]],[[o[0],o[1]-1e6],[o[0],o[1]+1e6]]]){const r=segProj(q,a,b);if(r.d<T&&(!best||r.d<best.d))best={d:r.d,type:'free',x:r.q[0],y:r.q[1],edge:1}}}
  // bords des instruments (règle, équerre) : le point se pose contre le bord
  for(const e of instEdges()){const r=segProj(q,e[0],e[1]);if(r.d<T&&(!best||r.d<best.d))best={d:r.d,type:'free',x:r.q[0],y:r.q[1],edge:1}}
  return best||{type:'free',x:q[0],y:q[1]};
}
function segProj(p,a,b){const v=sub(b,a),l=dot(v,v);let t=l?dot(sub(p,a),v)/l:0;t=Math.max(0,Math.min(1,t));const q=add(a,mul(v,t));return{q,d:len(sub(p,q)),t}}
function materialize(s){
  if(s.type==='pt')return s.id;
  if(s.type==='int')return addObj({t:'int',o1:s.o1,o2:s.o2,i:s.i});
  if(s.type==='on')return addObj({t:'on',o:s.o,k:s.k});
  return addObj({t:'pt',x:s.x,y:s.y});
}
function hitObj(q,filter=()=>true){ // objet (hors points) le plus proche
  let best=null;const T=tolPx();
  for(const o of objs){const g=G.get(o.id);if(!g||!filter(o,g))continue;const d=distTo(g,q);if(d<T&&(!best||d<best.d))best={d,o,g}}
  return best;
}
const isPointObj=o=>POINTS.has(o.t);

/* ============================================================
   Instruments (règle, équerre, rapporteur, compas)
   ============================================================ */
const RUL={len:150*MM,l0:-6*MM,l1:156*MM,h:28*MM};  // règle de 15 cm
const SQ={a:120*MM,b:80*MM};                         // équerre 12 × 8 cm
const PR={r:62*MM};                                  // rapporteur, rayon 6,2 cm
const LEG=95*MM;                                     // longueur des branches du compas
const toLocal=(q,o,a)=>rot(sub(q,o),-a),toPage=(q,o,a)=>add(o,rot(q,a));
function instEdges(){
  const e=[],I=S.inst;
  if(I.ruler.on){const o=[I.ruler.x,I.ruler.y];e.push([toPage([RUL.l0,0],o,I.ruler.a),toPage([RUL.l1,0],o,I.ruler.a)])}
  if(I.square.on){const o=[I.square.x,I.square.y];e.push([o,toPage([SQ.a,0],o,I.square.a)],[o,toPage([0,-SQ.b],o,I.square.a)])}
  if(I.prot.on){const o=[I.prot.x,I.prot.y];e.push([toPage([-PR.r-4*MM,0],o,I.prot.a),toPage([PR.r+4*MM,0],o,I.prot.a)])}
  return e;
}
function compassGeo(){
  const C=S.inst.compass,N=[C.nx,C.ny],Pn=[C.px,C.py],v=sub(Pn,N),d=len(v),m=mul(add(N,Pn),.5);
  const up=d>1e-6?perp(norm(v)):[0,-1],h=Math.sqrt(Math.max(0,LEG*LEG-(d/2)**2));
  const hinge=add(m,mul(up,-h)),knob=add(hinge,mul(norm(sub(hinge,m).every(x=>!x)?[0,-1]:sub(hinge,m)),12*MM));
  return{N,Pn,hinge,knob,r:d};
}
function instHit(q){
  const I=S.inst,T=tolPx();
  if(I.compass.on){const g=compassGeo();
    if(len(sub(q,g.knob))<6*MM)return{n:'compass',part:'knob'};
    if(len(sub(q,g.N))<Math.max(T,5*MM))return{n:'compass',part:'needle'};
    if(len(sub(q,g.Pn))<Math.max(T,5*MM))return{n:'compass',part:'pencil'};
    if(segProj(q,g.N,g.hinge).d<3*MM||segProj(q,g.Pn,g.hinge).d<3*MM)return{n:'compass',part:'body'};
  }
  if(I.prot.on){const p=I.prot,l=toLocal(q,[p.x,p.y],p.a);
    if(len(sub(l,[0,-PR.r*.42]))<6*MM)return{n:'prot',part:'rot'};
    if((l[1]<=0&&len(l)<=PR.r)||(l[1]>0&&l[1]<6*MM&&Math.abs(l[0])<PR.r+4*MM))return{n:'prot',part:'body'};
  }
  if(I.square.on){const s=I.square,l=toLocal(q,[s.x,s.y],s.a);
    if(len(sub(l,[24*MM,-16*MM]))<5*MM)return{n:'square',part:'rot'};
    if(l[0]>=0&&l[1]<=0&&l[0]/SQ.a+(-l[1])/SQ.b<=1)return{n:'square',part:'body'};
  }
  if(I.ruler.on){const r=I.ruler,l=toLocal(q,[r.x,r.y],r.a);
    if(len(sub(l,[RUL.l1-10*MM,RUL.h-9*MM]))<5*MM)return{n:'ruler',part:'rot'};
    if(l[0]>=RUL.l0&&l[0]<=RUL.l1&&l[1]>=0&&l[1]<=RUL.h)return{n:'ruler',part:'body'};
  }
  return null;
}
// dessin des instruments
function drawRuler(x){
  const r=S.inst.ruler;x.save();x.translate(r.x,r.y);x.rotate(r.a);
  x.fillStyle='rgba(240,246,255,.72)';x.strokeStyle='#5b6b85';x.lineWidth=1;
  x.beginPath();x.roundRect(RUL.l0,0,RUL.l1-RUL.l0,RUL.h,3*MM);x.fill();x.stroke();
  x.strokeStyle='#1d2433';x.fillStyle='#1d2433';x.font=`${3.2*MM}px Inter,sans-serif`;x.textAlign='center';x.textBaseline='top';
  x.beginPath();
  for(let mm=0;mm<=150;mm++){const X=mm*MM,h=mm%10===0?6*MM:mm%5===0?4*MM:2.4*MM;x.moveTo(X,0);x.lineTo(X,h)}
  x.lineWidth=.6;x.stroke();
  for(let k=0;k<=15;k++)x.fillText(k,k*10*MM,7*MM);
  x.font=`${2.6*MM}px Inter,sans-serif`;x.fillStyle='#5b6b85';x.textAlign='left';x.fillText('cm',2*MM,RUL.h-6*MM);
  rotKnob(x,[RUL.l1-10*MM,RUL.h-9*MM]);
  x.restore();
}
function drawSquare(x){
  const s=S.inst.square;x.save();x.translate(s.x,s.y);x.rotate(s.a);
  x.fillStyle='rgba(255,248,230,.72)';x.strokeStyle='#8a6d3b';x.lineWidth=1;
  x.beginPath();x.moveTo(0,0);x.lineTo(SQ.a,0);x.lineTo(0,-SQ.b);x.closePath();x.fill();x.stroke();
  // évidement intérieur
  x.beginPath();x.moveTo(22*MM,-12*MM);x.lineTo(SQ.a-48*MM,-12*MM);x.lineTo(22*MM,-SQ.b+34*MM);x.closePath();x.stroke();
  x.strokeStyle='#1d2433';x.fillStyle='#1d2433';x.beginPath();
  for(let mm=0;mm<=115;mm++){const h=mm%10===0?5*MM:mm%5===0?3.5*MM:2*MM;x.moveTo(mm*MM,0);x.lineTo(mm*MM,-h)}
  for(let mm=0;mm<=75;mm++){const h=mm%10===0?5*MM:mm%5===0?3.5*MM:2*MM;x.moveTo(0,-mm*MM);x.lineTo(h,-mm*MM)}
  x.lineWidth=.6;x.stroke();
  x.font=`${3*MM}px Inter,sans-serif`;x.textAlign='center';x.textBaseline='bottom';
  for(let k=1;k<=11;k++)x.fillText(k,k*10*MM,-6*MM);
  x.textAlign='left';x.textBaseline='middle';
  for(let k=1;k<=7;k++)x.fillText(k,6*MM,-k*10*MM);
  // angle droit
  x.strokeStyle='#d6453d';x.lineWidth=1.2;x.strokeRect(0,-6*MM,6*MM,6*MM);
  rotKnob(x,[24*MM,-16*MM]);
  x.restore();
}
function drawProt(x){
  const p=S.inst.prot,R=PR.r;x.save();x.translate(p.x,p.y);x.rotate(p.a);
  x.fillStyle='rgba(235,250,248,.72)';x.strokeStyle='#2f7f78';x.lineWidth=1;
  x.beginPath();x.moveTo(-R-4*MM,6*MM);x.lineTo(-R-4*MM,0);x.arc(0,0,R,Math.PI,TAU);x.lineTo(R+4*MM,0);x.lineTo(R+4*MM,6*MM);x.closePath();x.fill();x.stroke();
  x.strokeStyle='#1d2433';x.beginPath();
  for(let d=0;d<=180;d++){const t=-d*Math.PI/180,u=[Math.cos(t),Math.sin(t)],h=d%10===0?6*MM:d%5===0?4*MM:2.2*MM;x.moveTo(u[0]*R,u[1]*R);x.lineTo(u[0]*(R-h),u[1]*(R-h))}
  x.moveTo(-R,0);x.lineTo(R,0);x.lineWidth=.6;x.stroke();
  x.fillStyle='#1d2433';x.textAlign='center';x.textBaseline='middle';
  for(let d=0;d<=180;d+=10){
    const t=-d*Math.PI/180;
    x.font=`${3*MM}px Inter,sans-serif`;x.fillStyle='#1d2433';x.fillText(d,Math.cos(t)*(R-10*MM),Math.sin(t)*(R-10*MM));
    x.font=`${2.4*MM}px Inter,sans-serif`;x.fillStyle='#d6453d';x.fillText(180-d,Math.cos(t)*(R-15.5*MM),Math.sin(t)*(R-15.5*MM));
  }
  // centre
  x.strokeStyle='#d6453d';x.lineWidth=1.2;x.beginPath();x.moveTo(-3*MM,0);x.lineTo(3*MM,0);x.moveTo(0,-3*MM);x.lineTo(0,3*MM);x.stroke();
  rotKnob(x,[0,-R*.42]);
  x.restore();
}
function drawCompass(x){
  const g=compassGeo();x.save();x.lineCap='round';
  x.strokeStyle='rgba(70,80,100,.9)';x.lineWidth=2.4*MM;
  x.beginPath();x.moveTo(...g.hinge);x.lineTo(...add(g.N,mul(norm(sub(g.hinge,g.N)),4*MM)));x.moveTo(...g.hinge);x.lineTo(...add(g.Pn,mul(norm(sub(g.hinge,g.Pn)),6*MM)));x.stroke();
  // pointe sèche et mine
  x.lineWidth=.8*MM;x.strokeStyle='#5b6577';x.beginPath();x.moveTo(...g.N);x.lineTo(...add(g.N,mul(norm(sub(g.hinge,g.N)),4*MM)));x.stroke();
  x.strokeStyle=S.color;x.lineWidth=1.4*MM;x.beginPath();x.moveTo(...g.Pn);x.lineTo(...add(g.Pn,mul(norm(sub(g.hinge,g.Pn)),6*MM)));x.stroke();
  // tête
  x.fillStyle='#1d2433';x.beginPath();x.arc(...g.hinge,3.2*MM,0,TAU);x.fill();
  x.strokeStyle='#1d2433';x.lineWidth=1.6*MM;x.beginPath();x.moveTo(...g.hinge);x.lineTo(...g.knob);x.stroke();
  x.fillStyle='#d6453d';x.beginPath();x.arc(...g.knob,3.4*MM,0,TAU);x.fill();
  x.fillStyle='#fff';x.font=`600 ${3.4*MM}px Inter,sans-serif`;x.textAlign='center';x.textBaseline='middle';x.fillText('↻',g.knob[0],g.knob[1]+.2*MM);
  // ouverture
  x.font=`${3.2*MM}px Inter,sans-serif`;x.fillStyle='#1d2433';x.textBaseline='bottom';
  const mid=mul(add(add(g.N,g.Pn),mul(g.hinge,2)),.25);x.fillText(cm(g.r),mid[0],mid[1]-2*MM);
  x.restore();
}
function rotKnob(x,p){
  x.save();x.fillStyle='rgba(29,36,51,.85)';x.beginPath();x.arc(p[0],p[1],3.8*MM,0,TAU);x.fill();
  x.fillStyle='#fff';x.font=`600 ${4*MM}px Inter,sans-serif`;x.textAlign='center';x.textBaseline='middle';x.fillText('↻',p[0],p[1]+.3*MM);x.restore();
}

/* ============================================================
   Rendu
   ============================================================ */
const view=(x,K=dpr)=>x.setTransform(K*Z,0,0,K*Z,K*OX,K*OY);
let outlineNow=false; // mode Contours (Ctrl+Y) : traits de 1 px à l'écran, sans remplissage ni pointillés
function strokeStyle(x,o,hl){
  if(outlineNow){x.strokeStyle=hl?SEL:'#1d2433';x.lineWidth=(hl?2:1)/Z;x.setLineDash([]);return}
  x.strokeStyle=hl?SEL:o.color;x.lineWidth=hl?o.size+2/Z:o.size;
  x.setLineDash(o.dash?[6,5]:[]);
}
function drawObj(x,o,g,hl){
  if(g.guide){const vr=viewRect();x.save();x.setLineDash([]);x.strokeStyle=hl?SEL:GUIDE;x.lineWidth=(hl?2:1)/Z;x.beginPath();
    if(o.y!=null){x.moveTo(vr[0],o.y);x.lineTo(vr[2],o.y)}else{x.moveTo(o.x,vr[1]);x.lineTo(o.x,vr[3])}x.stroke();x.restore();return}
  if(g.ln){
    const vc=[(VW/2-OX)/Z,(VH/2-OY)/Z],tc=dot(sub(vc,g.p),g.d),B=Math.max(W+H,(VW+VH)/Z)*1.5; // couvre la vue et la feuille
    const t0=Math.max(g.t0,Math.min(tc,0)-B),t1=Math.min(g.t1,Math.max(tc,0)+B),a=add(g.p,mul(g.d,t0)),b=add(g.p,mul(g.d,t1));
    strokeStyle(x,o,hl);x.beginPath();x.moveTo(...a);x.lineTo(...b);x.stroke();
  }else if(g.ci){
    strokeStyle(x,o,hl);x.beginPath();
    if(g.arc)x.arc(g.c[0],g.c[1],g.r,g.arc[0],g.arc[1],g.arc[2]);else x.arc(g.c[0],g.c[1],g.r,0,TAU);x.stroke();
  }else if(g.shape){const P=paintPath(g);if(o.fill&&!outlineNow){x.fillStyle=o.fill;x.fill(P,'evenodd')}if(outlineNow){strokeStyle(x,o,hl);x.stroke(P);return}if(o.color||hl){strokeStyle(x,{...o,color:o.color||o.fill},hl);x.stroke(P)}
  }else if(g.co){drawCote(x,g,hl?SEL:o.color);
  }else if(g.an){
    x.setLineDash([]);x.strokeStyle=hl?SEL:o.color;x.lineWidth=1.4;
    x.beginPath();
    if(Math.abs(g.deg-90)<.05){ // angle droit : petit carré
      const u=[Math.cos(g.a0),Math.sin(g.a0)],w=[Math.cos(g.a1),Math.sin(g.a1)],k=12;
      x.moveTo(...add(g.v,mul(u,k)));x.lineTo(...add(g.v,add(mul(u,k),mul(w,k))));x.lineTo(...add(g.v,mul(w,k)));
    }else x.arc(g.v[0],g.v[1],ANG_R,g.a0,g.a1,g.ccw);
    x.stroke();
    const mid=g.a0+(g.ccw?-1:1)*(g.deg*Math.PI/360),lp=add(g.v,[Math.cos(mid)*(ANG_R+16),Math.sin(mid)*(ANG_R+16)]);
    label(x,fmtNum(g.deg,1)+'°',lp,hl?SEL:o.color,'center');
  }
}
// --- cotation : ligne de cote avec flèches et mesure écrite le long de l'élément
function coteEnds(g){
  if(g.radial)return[g.c,add(g.c,[g.r*Math.cos(g.ang),g.r*Math.sin(g.ang)])];
  return[add(g.A,mul(g.n,g.off)),add(g.B,mul(g.n,g.off))];
}
function arrow(x,tip,dir,k=7){const b=sub(tip,mul(dir,k)),w=mul(perp(dir),k*.38);x.beginPath();x.moveTo(...tip);x.lineTo(...add(b,w));x.lineTo(...sub(b,w));x.closePath();x.fill()}
function drawCote(x,g,col){
  const[a,b]=coteEnds(g),d=norm(sub(b,a));
  x.save();x.setLineDash([]);x.strokeStyle=col;x.fillStyle=col;x.lineWidth=1;
  if(!g.radial&&Math.abs(g.off)>2){ // lignes de rappel
    const s=Math.sign(g.off);x.beginPath();
    for(const[p,q]of[[g.A,a],[g.B,b]]){x.moveTo(...add(p,mul(g.n,3*s)));x.lineTo(...add(q,mul(g.n,4*s)))}
    x.stroke();
  }
  x.beginPath();x.moveTo(...a);x.lineTo(...b);x.stroke();
  if(!g.radial)arrow(x,a,mul(d,-1));arrow(x,b,d);
  // texte, toujours lisible (jamais à l'envers), au-dessus de la ligne
  const L=g.radial?g.r:len(sub(g.B,g.A)),t=(g.radial?'r = ':'')+cm(L);
  let an=ang(d);if(an>Math.PI/2||an<-Math.PI/2)an+=Math.PI;
  const m=mul(add(a,b),.5);x.translate(...m);x.rotate(an);
  x.font='600 13px Inter,sans-serif';x.textAlign='center';x.textBaseline='bottom';
  x.lineWidth=3;x.strokeStyle='rgba(255,255,255,.9)';x.strokeText(t,0,-3);x.fillText(t,0,-3);
  x.restore();
}
function label(x,t,p,col,al='left'){
  const u=UI();x.save();x.setLineDash([]);x.font=`${13*u}px Inter,sans-serif`;x.textAlign=al;x.textBaseline='middle';
  x.lineWidth=3*u;x.strokeStyle='rgba(255,255,255,.85)';x.strokeText(t,p[0],p[1]);x.fillStyle=col;x.fillText(t,p[0],p[1]);x.restore();
}
const UI=()=>1/Math.min(Z,1); // en vue réduite, croix et textes gardent une taille lisible à l'écran
function drawPoint(x,o,g,hl){
  const u=UI(),q=[g.x,g.y],k=4.5*u;
  x.setLineDash([]);x.strokeStyle=hl?SEL:o.color;x.lineWidth=(hl?2.6:1.6)*u;
  x.beginPath();x.moveTo(q[0]-k,q[1]-k);x.lineTo(q[0]+k,q[1]+k);x.moveTo(q[0]+k,q[1]-k);x.lineTo(q[0]-k,q[1]+k);x.stroke();
  if(S.showNames&&o.name){x.save();x.font=`600 ${15*u}px Inter,sans-serif`;x.textBaseline='bottom';x.lineWidth=3*u;x.strokeStyle='rgba(255,255,255,.9)';x.strokeText(o.name,q[0]+6*u,q[1]-4*u);x.fillStyle=hl?SEL:o.color;x.fillText(o.name,q[0]+6*u,q[1]-4*u);x.restore()}
}
function drawFigure(x,overlay){
  for(const o of objs){const g=G.get(o.id);if(g&&g.paint){x.save();if(outlineNow){x.strokeStyle='#1d2433';x.lineWidth=1/Z;x.setLineDash([2/Z,2/Z]);x.stroke(paintPath(g));x.restore();continue}x.fillStyle=o.fill;x.fill(paintPath(g),'evenodd');
    if(overlay&&(sel.has(o.id)||o.id===hoverObj)){x.setLineDash([]);x.strokeStyle=SEL;x.lineWidth=2/Z;x.stroke(paintPath(g))}x.restore()}}
  // cadre pointillé autour des groupes sélectionnés
  if(overlay){const gs=new Set(objs.filter(o=>sel.has(o.id)&&o.grp!=null).map(o=>o.grp));
    for(const gid of gs){const b=boxOf(objs.filter(o=>o.grp===gid));if(b){x.save();x.setLineDash([5/Z,4/Z]);x.strokeStyle=SEL;x.lineWidth=1/Z;x.strokeRect(b[0]-8/Z,b[1]-8/Z,b[2]-b[0]+16/Z,b[3]-b[1]+16/Z);x.restore()}}}
  for(const o of objs){const g=G.get(o.id);if(g&&!g.pt&&(overlay||!g.guide))drawObj(x,o,g,overlay&&(sel.has(o.id)||o.id===hoverObj))} // les repères ne sont pas exportés
  if(S.showLen)for(const o of objs){const g=G.get(o.id);if(g&&g.ln&&o.t==='seg'){const m=add(g.p,mul(g.d,g.t1/2)),n=perp(g.d);label(x,cm(g.t1),add(m,mul(n[1]>0?mul(n,-1):n,12)),o.color,'center')}}
  for(const o of objs){const g=G.get(o.id);if(!g||!g.pt)continue;const hl=overlay&&(sel.has(o.id)||o.id===hoverObj);if(S.showPoints||hl)drawPoint(x,o,g,hl)} // points masqués : visibles seulement s'ils sont sélectionnés ou survolés
}
function render(){
  compute();
  c.setTransform(1,0,0,1,0,0);c.clearRect(0,0,cv.width,cv.height);view(c);
  // feuille (ou toile infinie qui remplit toute la vue)
  const vr=viewRect();
  if(isInf()){c.fillStyle=S.bg||BG_DEFAULT;c.fillRect(vr[0],vr[1],vr[2]-vr[0],vr[3]-vr[1])}
  else{c.save();c.shadowColor='rgba(20,30,60,.28)';c.shadowBlur=24*dpr;c.shadowOffsetY=8*dpr;c.fillStyle=S.bg||BG_DEFAULT;c.fillRect(0,0,W,H);c.restore()}
  c.save();if(!isInf()){c.beginPath();c.rect(0,0,W,H);c.clip()}c.lineCap='round';c.lineJoin='round';
  if(S.axes)drawAxes(c,vr);
  outlineNow=!!S.outline;drawFigure(c,true);outlineNow=false;
  sbDraw();drawSpacing();
  preview();
  c.restore();
  // instruments par-dessus la feuille
  if(S.inst.ruler.on)drawRuler(c);
  if(S.inst.square.on)drawSquare(c);
  if(S.inst.prot.on)drawProt(c);
  if(S.inst.compass.on)drawCompass(c);
  if(drag&&drag.trace)traceArc(c);
  drawSelBox();drawXfAids();drawGuideGhost();
  // cadre de sélection
  if(drag&&drag.mode==='marquee'){const[a,b]=[drag.a,drag.b];c.save();c.setLineDash([4/Z,3/Z]);c.strokeStyle=SEL;c.lineWidth=1/Z;c.fillStyle='rgba(47,111,214,.08)';c.fillRect(a[0],a[1],b[0]-a[0],b[1]-a[1]);c.strokeRect(a[0],a[1],b[0]-a[0],b[1]-a[1]);c.restore()}
  // repère d'accroche
  if(snapNow&&snapNow.type!=='free'||snapNow&&snapNow.edge){c.setLineDash([]);c.strokeStyle=SEL;c.lineWidth=1.5/Z;c.beginPath();c.arc(snapNow.x,snapNow.y,7/Z,0,TAU);c.stroke()}
  liveMeasure();
  if(S.tool==='builder'&&SB.mouse)Pathfinder.badge(c,SB.mouse[0],SB.mouse[1],SB.mode);
  $('undo').disabled=!past.length;$('redo').disabled=!future.length;$('del').disabled=!sel.size;
  updateBars();drawRulers();
}
// --- mesure en direct : toujours lisible à côté de la souris, quel que soit le zoom
const nm=id=>{const o=objs.find(x=>x.id===id);return o&&o.name||''};
const degBetween=(a,v,b)=>{let d=mod(ang(sub(b,v))-ang(sub(a,v)),TAU);if(d>Math.PI)d=TAU-d;return d*180/Math.PI};
function measureText(){
  if(drag){
    if(drag.mode==='pt'||drag.mode==='sel'&&drag.done){ // point déplacé : longueurs des segments qui en partent
      const id=drag.mode==='pt'?drag.o.id:drag.id;
      const segs=objs.filter(o=>o.t==='seg'&&(o.a===id||o.b===id)).map(o=>{const g=G.get(o.id);return g?nm(o.a)+nm(o.b)+' = '+cm(g.t1):null}).filter(Boolean);
      return segs.slice(0,3).join('   ')||null;
    }
    if(drag.n==='compass'&&drag.part!=='body')return'r = '+cm(compassGeo().r)+(drag.trace?'   '+fmtNum(Math.abs(drag.trace.sweep)*180/Math.PI,1)+'°':'');
    if(drag.mode==='xf'||drag.mode==='rotdrag')return drag.info||null;
    if(drag.part==='rot'){const a=S.inst[drag.n].a;return fmtNum(mod(-a*180/Math.PI,360),1)+'°'}
    return null;
  }
  if(!mouse||!pending.length)return null;
  const t=S.tool,sn=snapNow||{x:mouse[0],y:mouse[1]},q=[sn.x,sn.y],pp=pending.map(p=>typeof p==='number'?P(p):null);
  const a=pp[0],b=pp[1];
  switch(t){
    case'segment':case'line':case'ray':case'mid':case'medi':return a?(t==='segment'?'':'')+cm(len(sub(q,a))):null;
    case'circle':return a?'r = '+cm(len(sub(q,a))):null;
    case'report':{const r=reportR();return r!=null?'r = '+cm(r):a?cm(len(sub(q,a))):null}
    case'arc':return b?'r = '+cm(len(sub(b,a)))+'   '+fmtNum(Math.abs(arcSweep)*180/Math.PI,1)+'°':a?'r = '+cm(len(sub(q,a))):null;
    case'angle':case'bis':case'angleval':return b?fmtNum(degBetween(a,b,q),1)+'°':a?cm(len(sub(q,a))):null;
    case'cote':{const pl=pending[0].place;if(pl){if(pl.t==='cote'){const A=P(pl.a),B=P(pl.b);return A&&B?cm(len(sub(B,A))):null}const g=G.get(pl.o);return g?'r = '+cm(g.r):null}return a?cm(len(sub(q,a))):null}
  }
  return null;
}
function liveMeasure(){
  const txt=measureText();if(!txt||!mouse)return;
  const sx=mouse[0]*Z+OX,sy=mouse[1]*Z+OY;
  c.save();c.setTransform(dpr,0,0,dpr,0,0);c.setLineDash([]);c.font='600 13px Inter,sans-serif';
  const w=c.measureText(txt).width+16,h=24;let x=sx+16,y=sy+16;
  if(x+w>VW-4)x=sx-16-w;if(y+h>VH-4)y=sy-16-h;
  c.fillStyle='rgba(29,36,51,.92)';c.beginPath();c.roundRect(x,y,w,h,7);c.fill();
  c.fillStyle='#fff';c.textBaseline='middle';c.textAlign='left';c.fillText(txt,x+8,y+h/2+.5);
  c.restore();
}
function viewRect(){return[-OX/Z,-OY/Z,(VW-OX)/Z,(VH-OY)/Z]}
// axes X (vert) et Y (rouge), gradués en cm (ou mm), le pas des étiquettes s'adapte au zoom
function drawAxes(x,vr){
  const[ox,oy]=origin(),cmPx=10*MM,ppc=cmPx*Z;
  const step=ppc>=34?1:ppc>=17?2:ppc>=7?5:ppc>=3.5?10:ppc>=1.5?20:50; // étiquette tous les « step » cm
  const tick=ppc>=8?1:step;                                        // petite graduation
  let[x0,y0,x1,y1]=vr;if(!isInf()){x0=Math.max(0,x0);y0=Math.max(0,y0);x1=Math.min(W,x1);y1=Math.min(H,y1)}
  const k=1/Z;x.save();x.setLineDash([]);x.lineCap='butt';
  const lab=v=>S.unit==='mm'?String(v*10):String(v);
  // axe X
  if(oy>=y0&&oy<=y1){
    x.strokeStyle=AX_X;x.fillStyle=AX_X;x.lineWidth=1.6*k;x.beginPath();x.moveTo(x0,oy);x.lineTo(x1,oy);x.stroke();
    x.lineWidth=1*k;x.beginPath();
    for(let i=Math.ceil((x0-ox)/cmPx/tick)*tick;ox+i*cmPx<=x1;i+=tick){const X=ox+i*cmPx,h=(i%step===0?5:3)*k;x.moveTo(X,oy-h);x.lineTo(X,oy+h)}
    x.stroke();
    x.font=`${11*k}px Inter,sans-serif`;x.textAlign='center';x.textBaseline='top';
    for(let i=Math.ceil((x0-ox)/cmPx/step)*step;ox+i*cmPx<=x1;i+=step)if(i)x.fillText(lab(i),ox+i*cmPx,oy+7*k);
    arrowHead(x,[x1-2*k,oy],[1,0],AX_X,k);x.font=`600 ${13*k}px Inter,sans-serif`;x.textAlign='right';x.textBaseline='bottom';x.fillText('x',x1-6*k,oy-6*k);
  }
  // axe Y (vers le haut)
  if(ox>=x0&&ox<=x1){
    x.strokeStyle=AX_Y;x.fillStyle=AX_Y;x.lineWidth=1.6*k;x.beginPath();x.moveTo(ox,y0);x.lineTo(ox,y1);x.stroke();
    x.lineWidth=1*k;x.beginPath();
    for(let i=Math.ceil((oy-y1)/cmPx/tick)*tick;oy-i*cmPx>=y0;i+=tick){const Y=oy-i*cmPx,h=(i%step===0?5:3)*k;x.moveTo(ox-h,Y);x.lineTo(ox+h,Y)}
    x.stroke();
    x.font=`${11*k}px Inter,sans-serif`;x.textAlign='right';x.textBaseline='middle';
    for(let i=Math.ceil((oy-y1)/cmPx/step)*step;oy-i*cmPx>=y0;i+=step)if(i)x.fillText(lab(i),ox-8*k,oy-i*cmPx);
    arrowHead(x,[ox,y0+2*k],[0,-1],AX_Y,k);x.font=`600 ${13*k}px Inter,sans-serif`;x.textAlign='left';x.textBaseline='top';x.fillText('y',ox+8*k,y0+4*k);
  }
  if(ox>=x0&&ox<=x1&&oy>=y0&&oy<=y1){x.fillStyle='#1d2433';x.font=`${11*k}px Inter,sans-serif`;x.textAlign='right';x.textBaseline='top';x.fillText('0',ox-5*k,oy+5*k)}
  x.restore();
}
function arrowHead(x,tip,dir,col,k){const b=sub(tip,mul(dir,9*k)),w=mul(perp(dir),4*k);x.fillStyle=col;x.beginPath();x.moveTo(...tip);x.lineTo(...add(b,w));x.lineTo(...sub(b,w));x.closePath();x.fill()}
function traceArc(x){
  const t=drag.trace;x.save();x.strokeStyle=S.color;x.lineWidth=S.size;
  x.setLineDash(dashOf('compass')?[6,5]:[]);x.beginPath();if(Math.abs(t.sweep)>=TAU)x.arc(t.c[0],t.c[1],t.r,0,TAU);else x.arc(t.c[0],t.c[1],t.r,t.a0,t.a0+t.sweep,t.sweep<0);x.stroke();x.restore();
}

/* ============================================================
   Outils de construction
   ============================================================ */
const TOOLS=[
  {t:'move',n:'Sélection',k:'V',h:'Sélection : Maj+clic pour ajouter, glisser dans le vide pour encadrer, glisser pour déplacer, Suppr pour effacer. Double-clic : renommer un point, changer la longueur d’un segment.',i:'<path d="M4 2l10 7.5-5 .8-2.3 4.7z" fill="currentColor"/>'},
  {t:'hand',n:'Main',k:'H',h:'Main : glissez pour déplacer la vue. Astuce : maintenez Espace avec n’importe quel outil.',i:'<path d="M6 9V4a1.2 1.2 0 012.4 0v4M8.4 8V3a1.2 1.2 0 012.4 0v5M10.8 8V4a1.2 1.2 0 012.4 0v6c0 3-2 6-5 6-2 0-3-1-4.5-3L2 10a1.2 1.2 0 012-1.4L6 11"/>'},
  {t:'point',n:'Point',k:'P',h:'Point : cliquez pour placer un point. Il s’accroche aux intersections et aux objets.',i:'<path d="M5 5l8 8M13 5l-8 8"/>'},
  {t:'segment',n:'Segment',k:'S',h:'Segment : cliquez deux points.',i:'<path d="M3 14L15 4"/><path d="M1.5 12.5l3 3M2.5 15.5l1-1M13.5 2.5l3 3" stroke-width="1.3"/>'},
  {t:'line',n:'Droite',k:'D',h:'Droite : cliquez deux points.',i:'<path d="M1 16L17 2"/><path d="M5 10.5l2.5 2.5M10.5 5l2.5 2.5" stroke-width="1.3"/>'},
  {t:'ray',n:'Demi-droite',k:'R',h:'Demi-droite : cliquez l’origine, puis un point de la demi-droite.',i:'<path d="M3 14L17 2"/><path d="M1.5 12.5l3 3" stroke-width="1.3"/>'},
  {t:'mid',n:'Milieu',k:'M',h:'Milieu : cliquez un segment, ou deux points.',i:'<path d="M2 13L16 5"/><path d="M7 7l4 4M11 7l-4 4" stroke-width="1.3"/>'},
  {t:'perp',n:'Perpendiculaire (équerre)',k:'E',h:'Perpendiculaire : cliquez une droite (ou un segment), puis le point par lequel elle passe.',i:'<path d="M2 15h14M7 15V2"/><path d="M7 11h4v4" stroke-width="1.2"/>'},
  {t:'par',n:'Parallèle',k:'L',h:'Parallèle : cliquez une droite (ou un segment), puis le point par lequel elle passe.',i:'<path d="M2 12L12 2M6 16L16 6"/>'},
  {t:'medi',n:'Médiatrice',k:'N',h:'Médiatrice : cliquez un segment, ou deux points.',i:'<path d="M2 12h14"/><path d="M9 2v14" stroke-dasharray="2 2"/><path d="M5 10.5v3M13 10.5v3" stroke-width="1.2"/>'},
  {t:'bis',n:'Bissectrice',k:'B',h:'Bissectrice : cliquez un point du premier côté, le sommet, puis un point du second côté.',i:'<path d="M2 15h15M2 15L12 3"/><path d="M2 15l14-6" stroke-dasharray="2 2"/>'},
  {t:'circle',n:'Cercle (compas)',k:'C',h:'Cercle : cliquez le centre, puis un point du cercle. Le rayon s’affiche pendant le tracé.',i:'<circle cx="9" cy="9" r="6.5"/><circle cx="9" cy="9" r="1" fill="currentColor"/>'},
  {t:'report',n:'Report de longueur (compas)',k:'K',h:'Report de longueur : cliquez un segment (ou deux points) pour prendre l’écartement, puis le centre du cercle.',i:'<circle cx="11" cy="10" r="5.5"/><path d="M1.5 3h6" /><path d="M1.5 1.8v2.4M7.5 1.8v2.4" stroke-width="1.2"/>'},
  {t:'arc',n:'Arc de cercle',k:'A',h:'Arc : cliquez le centre, le point de départ, puis tournez jusqu’au point d’arrivée.',i:'<path d="M3 14A9 9 0 0 1 14 4"/><circle cx="14" cy="14" r="1" fill="currentColor"/>'},
  {t:'angle',n:'Mesurer un angle (rapporteur)',k:'G',h:'Mesurer un angle : cliquez un point du premier côté, le sommet, puis un point du second côté.',i:'<path d="M2 15h14M2 15L11 3"/><path d="M8 15A6 6 0 0 0 5.6 10.2"/>'},
  {t:'cote',n:'Cotation',k:'Q',h:'Cotation : cliquez un segment, deux points ou un cercle, puis déplacez la souris pour placer la cote et cliquez.',i:'<path d="M3 13h12"/><path d="M3 10v6M15 10v6" stroke-width="1.1"/><path d="M5.5 11.4L3.4 13l2.1 1.6M12.5 11.4l2.1 1.6-2.1 1.6" stroke-width="1.1"/><path d="M6 6.5h6" stroke-width="2.4"/>'},
  {t:'angleval',n:'Angle de mesure donnée',k:'T',h:'Angle donné : cliquez un point du premier côté, puis le sommet, et entrez la mesure.',i:'<path d="M2 15h14M2 15L11 3"/><text x="10" y="13" font-size="7" fill="currentColor" stroke="none">°</text>'},
  {t:'rotate',n:'Rotation autour d’un point',k:'Maj+R',h:'Rotation : sélectionnez (V), cliquez le centre, puis glissez pour tourner (Maj : 15°, Alt au relâchement : copie) ou entrez l’angle. Ctrl+D répète.',i:'<path d="M14.5 9A5.5 5.5 0 1 1 9 3.5"/><path d="M9 1.2l2.4 2.3L9 5.8"/><circle cx="9" cy="9" r="1.3" fill="currentColor"/>'},
  {t:'reflect',n:'Symétrie axiale',k:'Maj+O',h:'Symétrie axiale : sélectionnez des éléments (V), puis cliquez l’axe (droite, segment) ou deux points. Crée le symétrique ; Maj+clic déplace l’original. Ctrl+D répète.',i:'<path d="M9 1.5v15" stroke-dasharray="2 2"/><path d="M7 4L2 14h5zM11 4l5 10h-5z"/>'},
  {t:'symc',n:'Symétrie centrale',k:'',h:'Symétrie centrale : sélectionnez des éléments (V), puis cliquez le centre. Crée le symétrique ; Maj+clic déplace l’original. Ctrl+D répète.',i:'<path d="M2 12l4-7 3 4M16 6l-4 7-3-4"/><circle cx="9" cy="9" r="1.4" fill="currentColor"/>'},
  {t:'scissors',n:'Ciseaux',k:'X',h:'Ciseaux : cliquez sur un segment pour le couper en deux à cet endroit. Un cercle s’ouvre à la 1re coupe et se sépare à la 2e.',i:'<circle cx="5" cy="13.5" r="2.3"/><circle cx="13" cy="13.5" r="2.3"/><path d="M6.6 11.8L13 2.5M11.4 11.8L5 2.5"/>'},
  {t:'builder',n:'Concepteur de forme — glisser pour réunir (+), Ctrl ou Alt pour retirer (−)',k:'Maj+M',h:'Concepteur de forme : cliquez ou glissez sur les zones. Sans touche (ou Maj) : « + » réunit ; avec Ctrl ou Alt : « − » retire. Agit sur la sélection, ou sur toute la figure.',i:'<path d="M2 3h8v8H2z"/><path d="M6 7h9v8H6z"/><path d="M6 7h4v4H6z" fill="currentColor"/><path d="M13 1.5v4M11 3.5h4" stroke-width="1.6"/>'},
  {t:'glue',n:'Colle — grouper / dégrouper la sélection',k:'Ctrl+G',h:'',i:'<path d="M7 7h4l1 9H6z"/><path d="M8 7V4.5a1 1 0 012 0V7"/><path d="M9 2v.5" stroke-width="2"/>'},
  {t:'fill',n:'Remplissage',k:'F',h:'Remplissage : cliquez dans une zone fermée par des traits, même formée par plusieurs éléments. Alt+clic retire la couleur. La couleur ne suit pas si la figure bouge ensuite.',i:'<path d="M3.5 8.5L9 3l5.5 5.5L9 14z"/><path d="M3.5 8.5h11"/><path d="M15.5 11.5s1.2 1.6 1.2 2.4a1.2 1.2 0 01-2.4 0c0-.8 1.2-2.4 1.2-2.4z" fill="currentColor"/>'},
  {t:'erase',n:'Gomme',k:'Maj+E',h:'Gomme : cliquez ou glissez sur les éléments à effacer. Ce qui en dépendait reste en place.',i:'<path d="M7 15l-4-4 7-7 5 5-6 6H7zM16 15H9"/>'}
];
const INSTS=[
  {n:'ruler',t:'Règle graduée',i:'<rect x="1.5" y="6" width="15" height="6" rx="1"/><path d="M4 6v2M6.5 6v3M9 6v2M11.5 6v3M14 6v2" stroke-width="1.1"/>'},
  {n:'square',t:'Équerre',i:'<path d="M3 15V3l12 12z"/><path d="M3 12h3v3" stroke-width="1.1"/>'},
  {n:'prot',t:'Rapporteur',i:'<path d="M1.5 13a7.5 7.5 0 0115 0z"/><path d="M9 13l3.5-5" stroke-width="1.1"/>'},
  {n:'compass',t:'Compas',i:'<path d="M9 2v3M9 5L4 16M9 5l5 11"/><circle cx="9" cy="5" r="1.4" fill="currentColor"/>'}
];
const svg=d=>`<svg viewBox="0 0 18 18" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round">${d}</svg>`;
$('toolGrid').innerHTML=TOOLS.map(t=>`<div class="tcell"><button data-t="${t.t}" title="${t.n}${t.k?` (${t.k})`:''}" aria-label="${t.n}">${svg(t.i)}</button>${STYLED.includes(t.t)?`<button class="tstyle" data-s="${t.t}" aria-label="Trait de construction pour l’outil ${t.n}"><i></i></button>`:'<span class="tstyle none"></span>'}</div>`).join('');
$('instGrid').innerHTML=INSTS.map(t=>`<div class="tcell"><button class="inst" data-i="${t.n}" title="${t.t} : afficher ou ranger" aria-label="${t.t}">${svg(t.i)}</button>${t.n==='compass'?`<button class="tstyle" data-s="compass" aria-label="Trait de construction pour le compas"><i></i></button>`:'<span class="tstyle none"></span>'}</div>`).join('');
function syncStyles(){
  document.querySelectorAll('.tstyle[data-s]').forEach(b=>{const d=dashOf(b.dataset.s);b.setAttribute('aria-pressed',d);b.title=d?'Trait de construction (pointillés) — cliquer pour un trait plein':'Trait plein — cliquer pour un trait de construction (pointillés)'});
  const has=STYLED.includes(S.tool);
  $('dash').querySelectorAll('button').forEach(b=>{b.disabled=!has&&S.tool!=='move';b.setAttribute('aria-pressed',has?(b.dataset.v==='1')===dashOf(S.tool):false)});
}
document.querySelectorAll('.tgrid').forEach(g=>g.addEventListener('click',e=>{
  const b=e.target.closest('.tstyle[data-s]');if(!b)return;e.stopPropagation();
  S.dashBy[b.dataset.s]=!dashOf(b.dataset.s);syncStyles();save();
  toastQuiet(dashOf(b.dataset.s)?'Trait de construction':'Trait plein');
},true));
const toolBtns=[...document.querySelectorAll('#toolGrid [data-t]')];
function setTool(t){
  closePop();xfCenter=null;pending=[];S.tool=t;cv.dataset.t=t;if(!['move','builder','rotate','reflect','symc'].includes(t))sel.clear();hoverObj=null;
  toolBtns.forEach(b=>b.setAttribute('aria-pressed',b.dataset.t===t));SB.key='';SB.chosen=null;
  $('hint').textContent=$('hint').title=(TOOLS.find(x=>x.t===t)||{}).h||'';syncStyles();save();render();
}
$('toolGrid').addEventListener('click',e=>{const b=e.target.closest('button[data-t]');if(!b)return;if(b.dataset.t==='glue'){glue();return}setTool(b.dataset.t)});
function syncInst(){document.querySelectorAll('#instGrid [data-i]').forEach(b=>b.setAttribute('aria-pressed',!!S.inst[b.dataset.i].on))}
$('instGrid').addEventListener('click',e=>{
  const b=e.target.closest('button[data-i]');if(!b)return;const it=S.inst[b.dataset.i];
  it.on=!it.on;
  if(it.on){ // chaque instrument apparaît à sa place dans la partie visible de la feuille
    const inf=isInf(),x0=inf?-OX/Z:Math.max(0,-OX/Z),y0=inf?-OY/Z:Math.max(0,-OY/Z),x1=inf?(VW-OX)/Z:Math.min(W,(VW-OX)/Z),y1=inf?(VH-OY)/Z:Math.min(H,(VH-OY)/Z);
    const at=(u,v)=>[x0+(x1-x0)*u,y0+(y1-y0)*v];
    const n=b.dataset.i;
    if(n==='compass'){const p=at(.66,.6);it.nx=p[0];it.ny=Math.max(p[1],y0+115*MM);it.px=p[0]+45*MM;it.py=it.ny} // la tête du compas reste visible
    else{const p=n==='ruler'?at(.12,.82):n==='prot'?at(.3,.45):at(.62,.9);it.x=p[0];it.y=p[1];it.a=0}
  }
  syncInst();save();render();
});

// --- aperçu de l'objet en cours de construction
function preview(){
  if(!mouse)return;
  const t=S.tool,s=snapNow||{x:mouse[0],y:mouse[1]},q=[s.x,s.y],pp=pending.map(p=>P(p)).filter(Boolean);
  c.save();c.strokeStyle=SEL;c.lineWidth=1.2/Z;c.setLineDash([5/Z,4/Z]);
  const ghostLine=(a,b,kind)=>{const g=lineFrom(a,b,kind);if(g)drawObj(c,{color:SEL,size:1.2/Z,dash:true},g,false)};
  if(['segment','line','ray'].includes(t)&&pp.length===1){ghostLine(pp[0],q,t==='segment'?'seg':t);}
  if((t==='mid'||t==='medi')&&pp.length===1){ghostLine(pp[0],q,'seg');if(t==='medi'){const m=mul(add(pp[0],q),.5);ghostLine(m,add(m,perp(sub(q,pp[0]))),'line')}}
  if((t==='perp'||t==='par')&&pending.length===1){const l=L(pending[0]);if(l)drawObj(c,{color:SEL,size:1.2/Z,dash:true},{ln:1,p:q,d:t==='perp'?perp(l.d):l.d,t0:-Infinity,t1:Infinity},false)}
  if(t==='bis'&&pp.length>=1){ghostLine(pp.length===2?pp[1]:pp[0],pp.length===2?pp[0]:q,'ray');if(pp.length===2)ghostLine(pp[1],q,'ray')}
  if(t==='circle'&&pp.length===1){const r=len(sub(q,pp[0]));c.beginPath();c.arc(pp[0][0],pp[0][1],r,0,TAU);c.stroke();c.restore();return}
  if(t==='report'){
    const r=reportR();
    if(r!=null){c.beginPath();c.arc(q[0],q[1],r,0,TAU);c.stroke();c.restore();return}
    if(pp.length===1)ghostLine(pp[0],q,'seg');
  }
  if(t==='arc'&&pp.length>=1){
    const ce=pp[0];
    if(pp.length===1)ghostLine(ce,q,'seg');
    else{const r=len(sub(pp[1],ce)),a0=ang(sub(pp[1],ce)),a1=ang(sub(q,ce));c.beginPath();c.arc(ce[0],ce[1],r,a0,a1,arcSweep<0);c.stroke()}
  }
  if(t==='cote'&&pending.length){
    if(pending[0].place){
      const pl=pending[0].place;let g=null;
      if(pl.t==='cote'){const A=P(pl.a),B=P(pl.b);if(A&&B){const n=perp(norm(sub(B,A)));g={co:1,A,B,n,off:dot(sub(mouse,A),n)}}}
      else{const ci=G.get(pl.o);if(ci)g={co:1,radial:1,c:ci.c,r:ci.r,ang:ang(sub(mouse,ci.c))}}
      c.restore();if(g)drawCote(c,g,SEL);return;
    }
    if(pp.length===1)ghostLine(pp[0],q,'seg');
  }
  if((t==='angle'||t==='angleval')&&pp.length>=1){
    if(pp.length===1)ghostLine(pp[0],q,t==='angle'?'seg':'ray');
    else ghostLine(pp[1],q,'ray');
  }
  c.restore();
}
function reportR(){ // écartement pris pour le report de longueur
  if(pending.length&&pending[0].seg){const g=L(pending[0].seg);return g?g.t1:null}
  if(pending.length===2){const a=P(pending[0]),b=P(pending[1]);return a&&b?len(sub(b,a)):null}
  return null;
}

// --- clics
function toolClick(q,e){
  const t=S.tool,s=(e&&e.shiftKey&&shiftPoint(q))||snapAt(q); // Maj : horizontale, verticale ou 45°
  const takePoint=()=>{if(s.type!=='pt')commit();const id=materialize(s);save();return id};
  const segUnder=()=>s.type==='pt'?null:hitObj(q,(o,g)=>g.ln&&o.t==='seg');
  const finish=o=>{commit();addObj(o);pending=[];save()};
  switch(t){
    case'point':if(s.type!=='pt')takePoint();break;
    case'segment':case'line':case'ray':{
      const id=takePoint();
      if(pending.length&&pending[0]!==id){finish({t:t==='segment'?'seg':t,a:pending[0],b:id})}else pending=[id];break}
    case'mid':case'medi':{
      const h=!pending.length&&segUnder();
      if(h){finish({t,a:h.o.a,b:h.o.b});break}
      const id=takePoint();if(pending.length&&pending[0]!==id)finish({t,a:pending[0],b:id});else pending=[id];break}
    case'perp':case'par':{
      if(!pending.length){const h=hitObj(q,(o,g)=>!!g.ln);if(h){pending=[h.o.id];hoverObj=h.o.id}else toast('Cliquez d’abord une droite ou un segment');break}
      const id=takePoint();finish({t,l:pending[0],p:id});hoverObj=null;break}
    case'bis':case'angle':{
      const id=takePoint();if(pending.includes(id))break;pending.push(id);
      if(pending.length===3)finish(t==='bis'?{t,a:pending[0],v:pending[1],b:pending[2]}:{t:'ang',a:pending[0],v:pending[1],b:pending[2]});break}
    case'circle':{const id=takePoint();if(pending.length&&pending[0]!==id)finish({t:'circ',c:pending[0],p:id});else pending=[id];break}
    case'report':{
      if(reportR()!=null){const id=takePoint();const so=pending[0].seg&&objs.find(o=>o.id===pending[0].seg),src=so?{a:so.a,b:so.b}:{a:pending[0],b:pending[1]};finish({t:'circd',c:id,...src});break}
      const h=!pending.length&&segUnder();if(h){pending=[{seg:h.o.id}];break}
      const id=takePoint();if(!pending.includes(id))pending.push(id);break}
    case'arc':{
      const id=takePoint();if(pending.includes(id)&&pending.length<2)break;
      if(pending.length===2){finish({t:'arc',c:pending[0],p:pending[1],q:id,ccw:arcSweep<0})}
      else{pending.push(id);if(pending.length===2){arcSweep=0;arcLast=ang(sub(P(pending[1]),P(pending[0])))}}break}
    case'cote':{
      if(pending.length&&pending[0].place){ // dernier clic : on pose la cote là où se trouve la souris
        const pl=pending[0].place,o={...pl};
        if(o.t==='cote'){const A=P(o.a),B=P(o.b);o.off=dot(sub(q,A),perp(norm(sub(B,A))))}else{const g=G.get(o.o);o.ang=ang(sub(q,g.c))}
        delete o.place;finish(o);break;
      }
      if(!pending.length){
        if(s.type!=='pt'){
          const h=hitObj(q,(o,g)=>(g.ln&&o.t==='seg')||!!g.ci);
          if(h){pending=[{place:h.g.ci?{t:'coter',o:h.o.id}:{t:'cote',a:h.o.a,b:h.o.b}}];break}
          if(s.type==='free'){toast('Cliquez un segment, un point ou un cercle');break}
        }
        pending=[takePoint()];break;
      }
      const id=takePoint();if(id===pending[0])break;
      pending=[{place:{t:'cote',a:pending[0],b:id}}];break}
    case'angleval':{
      const id=takePoint();if(pending.includes(id))break;pending.push(id);
      if(pending.length===2)askAngle();break}
    case'erase':{
      const sp=snapAt(q,{pointsOnly:true,hit:true}),pt=sp.type==='pt'?sp.id:null,h=pt?null:hitObj(q);const id=pt||(h&&h.o.id);
      if(id!=null){commit();removeOnly(id);save()}break}
  }
  render();
}

// --- petite fenêtre (renommer un point, mesure d'angle)
const pop=$('pop');
function closePop(){pop.hidden=true;pop.innerHTML=''}
function placePop(p){const x=p[0]*Z+OX+sheet.offsetLeft,y=p[1]*Z+OY+sheet.offsetTop;pop.style.left=Math.max(4,Math.min(VW-260,x+12))+'px';pop.style.top=Math.max(4,Math.min(VH-60,y+12))+'px'}
function askAngle(){
  const v=P(pending[1]);
  pop.innerHTML=`<label for="degIn">Angle</label><input id="degIn" type="number" inputmode="decimal" step="any" value="60"><span>°</span>
    <div class="seg" id="dirSeg"><button data-d="1" aria-pressed="true" title="Sens inverse des aiguilles d’une montre">↺</button><button data-d="-1" aria-pressed="false" title="Sens des aiguilles d’une montre">↻</button></div>
    <button class="ib ok" id="degOk">Tracer</button>`;
  pop.hidden=false;placePop(v);
  let dir=1;
  pop.querySelector('#dirSeg').onclick=e=>{const b=e.target.closest('button');if(!b)return;dir=+b.dataset.d;pop.querySelectorAll('#dirSeg button').forEach(x=>x.setAttribute('aria-pressed',x===b))};
  const go=()=>{
    const d=parseFloat(pop.querySelector('#degIn').value.replace(',','.'));
    if(!isFinite(d)){toast('Entrez une mesure en degrés');return}
    commit();
    const a=pending[0],vv=pending[1];
    const pid=addObj({t:'rot',v:vv,a,deg:d*dir});
    addObj({t:'ray',a:vv,b:pid});addObj({t:'ang',a,v:vv,b:pid});
    pending=[];closePop();save();render();
  };
  pop.querySelector('#degOk').onclick=go;
  const inp=pop.querySelector('#degIn');inp.onkeydown=e=>{if(e.key==='Enter')go();if(e.key==='Escape'){pending=[];closePop();render()}};
  setTimeout(()=>{inp.focus();inp.select()},0);
}
function askLength(seg){
  const g=G.get(seg.id);if(!g)return;
  const A=objs.find(o=>o.id===seg.a),B=objs.find(o=>o.id===seg.b);
  // on déplace l'extrémité libre : B de préférence, sinon A
  const mov=B&&B.t==='pt'?'b':A&&A.t==='pt'?'a':null;
  if(!mov){toast('Les deux extrémités sont construites : la longueur ne peut pas être changée');return}
  let unit=S.unit;const val=()=>unit==='mm'?fmtNum(g.t1/MM,1):fmtNum(g.t1/MM/10,2);
  pop.innerHTML=`<label for="lenIn">${nm(seg.a)}${nm(seg.b)} =</label><input id="lenIn" type="text" inputmode="decimal" value="${val()}">
    <div class="seg" id="lenUnit"><button data-u="cm" aria-pressed="${unit==='cm'}">cm</button><button data-u="mm" aria-pressed="${unit==='mm'}">mm</button></div>
    <button class="ib ok" id="lenOk">OK</button>`;
  pop.hidden=false;placePop(add(g.p,mul(g.d,g.t1/2)));
  const inp=pop.querySelector('#lenIn');
  pop.querySelector('#lenUnit').onclick=e=>{const b=e.target.closest('button');if(!b)return;
    const v=parseFloat(inp.value.replace(',','.'));if(isFinite(v))inp.value=fmtNum(b.dataset.u==='mm'&&unit==='cm'?v*10:b.dataset.u==='cm'&&unit==='mm'?v/10:v,2);
    unit=b.dataset.u;pop.querySelectorAll('#lenUnit button').forEach(x=>x.setAttribute('aria-pressed',x===b))};
  const go=()=>{
    const v=parseFloat(inp.value.replace(',','.'));if(!(v>0)){toast('Entrez une longueur positive');return}
    const L=unit==='mm'?v*MM:v*10*MM;
    commit();
    if(mov==='b'){const q=add(g.p,mul(g.d,L));B.x=q[0];B.y=q[1]}
    else{const end=add(g.p,mul(g.d,g.t1)),q=sub(end,mul(g.d,L));A.x=q[0];A.y=q[1]}
    closePop();save();render();toastQuiet(nm(seg.a)+nm(seg.b)+' = '+cm(L));
  };
  pop.querySelector('#lenOk').onclick=go;
  inp.onkeydown=e=>{if(e.key==='Enter')go();if(e.key==='Escape')closePop()};
  setTimeout(()=>{inp.focus();inp.select()},0);
}
function askName(id){
  const o=objs.find(x=>x.id===id),g=G.get(id);if(!o||!g)return;
  pop.innerHTML=`<label for="nmIn">Nom</label><input id="nmIn" maxlength="6" value="${o.name.replace(/[&<>"']/g,'')}"><button class="ib ok" id="nmOk">OK</button>`;
  pop.hidden=false;placePop([g.x,g.y]);
  const inp=pop.querySelector('#nmIn');
  const go=()=>{const v=inp.value.trim();if(v){commit();o.name=v;save()}closePop();render()};
  pop.querySelector('#nmOk').onclick=go;inp.onkeydown=e=>{if(e.key==='Enter')go();if(e.key==='Escape')closePop()};
  setTimeout(()=>{inp.focus();inp.select()},0);
}

/* ============================================================
   Ciseaux, colle (groupes), remplissage
   ============================================================ */
// --- ciseaux
// les points qui dépendaient de l'élément coupé deviennent des points libres à leur place ;
// les perpendiculaires/parallèles qui s'appuyaient dessus s'appuient sur le premier morceau
function freezeDeps(id,newLine){
  for(const o of objs){
    if(o.id===id||!REFS.some(k=>o[k]===id))continue;
    if(o.l===id&&newLine!=null&&!POINTS.has(o.t))o.l=newLine; // perpendiculaire/parallèle : s'appuie sur le 1er morceau
    else freezeObj(o);
  }
}
function sweepOf(g){ // départ et sens de parcours d'un arc
  const[a0,a1,ccw]=g.arc;return{a0,sw:ccw?-mod(a0-a1,TAU):mod(a1-a0,TAU)};
}
// point où les ciseaux couperont : intersection ou point proche (aimant), sinon le point le plus proche sur le tracé
function cutPreview(q){
  const h=hitObj(q,(o,g)=>(g.ln&&o.t==='seg')||!!g.ci);if(!h)return null;
  const s=snapAt(q,{pointsOnly:true});
  if(s.type!=='free'&&distTo(h.g,[s.x,s.y])<1)return{id:h.o.id,x:s.x,y:s.y};
  const g=h.g;let p;
  if(g.ln)p=add(g.p,mul(g.d,Math.max(0,Math.min(g.t1,dot(sub(q,g.p),g.d)))));else{const t=ang(sub(q,g.c));p=add(g.c,[g.r*Math.cos(t),g.r*Math.sin(t)])}
  return{id:h.o.id,x:p[0],y:p[1]};
}
function cutAt(q){
  const h=hitObj(q,(o,g)=>(g.ln&&o.t==='seg')||!!g.ci);
  if(!h){toast('Cliquez sur un segment, un cercle ou un arc');return}
  const o=h.o,g=h.g,base={color:o.color,size:o.size,dash:o.dash,grp:o.grp};
  const s=snapAt(q,{pointsOnly:true}),onIt=s.type!=='free'&&distTo(g,[s.x,s.y])<1;
  if(g.ln){
    let p=onIt?[s.x,s.y]:add(g.p,mul(g.d,Math.max(0,Math.min(g.t1,dot(sub(q,g.p),g.d)))));
    const t=dot(sub(p,g.p),g.d);if(t<1e-3||t>g.t1-1e-3){toast('Coupez entre les deux extrémités');return}
    commit();
    let pid=onIt&&s.type==='pt'?s.id:null;
    const i=objs.indexOf(o);
    if(pid==null){pid=nid++;objs.splice(i,0,{id:pid,t:'pt',x:p[0],y:p[1],name:nextName(),color:o.color,size:o.size,dash:false})}
    const s1={...base,id:nid++,t:'seg',a:o.a,b:pid},s2={...base,id:nid++,t:'seg',a:pid,b:o.b};
    compute();freezeDeps(o.id,s1.id);
    objs.splice(objs.indexOf(o),1,s1,s2);
    sel=new Set();save();render();toast('Segment coupé en deux');return;
  }
  // cercle ou arc : on fige sa forme puis on le coupe
  const t=onIt?ang(sub([s.x,s.y],g.c)):ang(sub(q,g.c));
  commit();compute();freezeDeps(o.id);
  const i=objs.indexOf(o),fix=(a0,sw)=>({...base,id:nid++,t:'arcfix',cx:g.c[0],cy:g.c[1],r:g.r,a0,sw});
  if(!g.arc&&o.cut==null){ // cercle entier : la 1re coupe l'ouvre
    const n=fix(t,TAU);n.cut=t;objs.splice(i,1,n);toast('Cercle ouvert — coupez une seconde fois pour le séparer');
  }else{
    const{a0,sw}=g.arc?sweepOf(g):{a0:o.cut,sw:TAU};
    const d=sw>=0?mod(t-a0,TAU):-mod(a0-t,TAU);
    if(Math.abs(d)<1e-3||Math.abs(d)>Math.abs(sw)-1e-3){objs.splice(i,1,{...o});past.pop();toast('Coupez entre les deux bouts de l’arc');return}
    objs.splice(i,1,fix(a0,d),fix(a0+d,sw-d));toast('Arc coupé en deux');
  }
  sel=new Set();save();render();
}
// --- colle : grouper / dégrouper la sélection
const groupOf=id=>{const o=objs.find(x=>x.id===id);return o&&o.grp!=null?objs.filter(x=>x.grp===o.grp).map(x=>x.id):[id]};
function glue(){
  if(sel.size<2){
    const ids=[...sel],o=ids.length&&objs.find(x=>x.id===ids[0]);
    if(o&&o.grp!=null){commit();for(const x of objs)if(x.grp===o.grp)delete x.grp;save();render();toast('Éléments décollés');return}
    toast('Sélectionnez au moins deux éléments (outil Sélection), puis la colle');setTool('move');return;
  }
  const list=objs.filter(o=>sel.has(o.id)),g0=list[0].grp;
  commit();
  if(g0!=null&&list.every(o=>o.grp===g0)&&objs.filter(o=>o.grp===g0).length===list.length){
    for(const o of list)delete o.grp;toast('Éléments décollés');
  }else{
    const gid=Math.max(0,...objs.map(o=>o.grp||0))+1;for(const o of list)o.grp=gid;toast(list.length+' éléments collés ensemble');
  }
  save();render();
}
// --- remplissage : la zone fermée par les traits autour du clic
const hitCtx=document.createElement('canvas').getContext('2d');
function paintPath(g){const P=new Path2D();for(const r of g.polys){r.forEach((q,i)=>i?P.lineTo(...q):P.moveTo(...q));P.closePath()}return P}
const paintsAt=q=>objs.filter(o=>{const g=G.get(o.id);return g&&g.paint&&hitCtx.isPointInPath(paintPath(g),q[0],q[1],'evenodd')});
function fillAt(q,remove){
  const old=paintsAt(q);
  if(remove){if(old.length){commit();objs=objs.filter(o=>!old.includes(o));save();render()}return}
  const r=floodRegion(q);
  if(r.status==='open'){toast(isInf()?'Cette zone n’est pas fermée (dans la partie visible)':'Cette zone n’est pas fermée');return}
  if(r.status!=='ok')return;
  commit();objs=objs.filter(o=>!old.includes(o));
  objs.unshift({id:nid++,t:'paint',polys:r.polys,fill:S.color,color:S.color,size:1,dash:false});
  save();render();
}
function floodRegion(q){
  const vr=viewRect(),[x0,y0,x1,y1]=isInf()?vr:[0,0,W,H],ww=x1-x0,hh=y1-y0;
  const k=Math.min(2*Z,Math.sqrt(3e6/(ww*hh))),w=Math.ceil(ww*k),h=Math.ceil(hh*k),n=w*h;
  const sx=Math.floor((q[0]-x0)*k),sy=Math.floor((q[1]-y0)*k);
  if(sx<1||sy<1||sx>=w-1||sy>=h-1)return{status:'out'};
  // 1. toutes les lignes et tous les cercles deviennent des murs (traits pleins, même en pointillés)
  const cc=document.createElement('canvas');cc.width=w;cc.height=h;
  const x=cc.getContext('2d',{willReadFrequently:true});x.setTransform(k,0,0,k,-x0*k,-y0*k);x.lineCap='round';x.strokeStyle='#000';
  for(const o of objs){const g=G.get(o.id);if(g&&g.shape){x.lineWidth=Math.max(1.5/k,o.size);x.stroke(paintPath(g));continue}if(!g||!(g.ln||g.ci)||g.guide)continue;x.lineWidth=Math.max(1.5/k,o.size);x.beginPath();
    if(g.ln){const B=(ww+hh)*2+len(sub(g.p,[x0,y0])),t0=Math.max(g.t0,-B),t1=Math.min(g.t1,B);x.moveTo(...add(g.p,mul(g.d,t0)));x.lineTo(...add(g.p,mul(g.d,t1)))}
    else if(g.arc)x.arc(g.c[0],g.c[1],g.r,g.arc[0],g.arc[1],g.arc[2]);else x.arc(g.c[0],g.c[1],g.r,0,TAU);
    x.stroke()}
  const data=x.getImageData(0,0,w,h).data,wall=new Uint8Array(n);
  for(let i=0;i<n;i++)wall[i]=data[i*4+3]>60;
  if(wall[sy*w+sx])return{status:'wall'};
  // 2. diffusion depuis le clic ; si elle touche le bord, la zone est ouverte
  const m=new Uint8Array(n),st=new Int32Array(n);let top=0;st[top++]=sy*w+sx;m[sy*w+sx]=1;
  while(top){const i=st[--top],xx=i%w,yy=(i-xx)/w;
    if(xx===0||yy===0||xx===w-1||yy===h-1)return{status:'open'};
    for(const j of[i-1,i+1,i-w,i+w])if(!m[j]&&!wall[j]){m[j]=1;st[top++]=j}}
  // 3. léger élargissement pour passer sous les traits
  const R=2,tmp=new Uint8Array(n);
  for(let y=0;y<h;y++)for(let xx=0;xx<w;xx++){const i=y*w+xx;if(m[i])for(let d=-R;d<=R;d++){const X=xx+d;if(X>=0&&X<w)tmp[i+d]=1}}
  m.fill(0);
  for(let y=0;y<h;y++)for(let xx=0;xx<w;xx++){if(tmp[y*w+xx])for(let d=-R;d<=R;d++){const Y=y+d;if(Y>=0&&Y<h)m[Y*w+xx]=1}}
  // 4. contour → polygones en coordonnées de la feuille
  const V=w+1,n1=new Int32Array(V*(h+1)).fill(-1),n2=new Int32Array(V*(h+1)).fill(-1);
  const addE=(a,b)=>{if(n1[a]<0)n1[a]=b;else n2[a]=b};
  for(let y=0;y<h;y++)for(let xx=0;xx<w;xx++){if(!m[y*w+xx])continue;const tl=y*V+xx,tr=tl+1,bl=tl+V,br=bl+1;
    if(y===0||!m[(y-1)*w+xx])addE(tl,tr);if(xx===w-1||!m[y*w+xx+1])addE(tr,br);if(y===h-1||!m[(y+1)*w+xx])addE(br,bl);if(xx===0||!m[y*w+xx-1])addE(bl,tl)}
  const polys=[];
  for(let s0=0;s0<n1.length;s0++){if(n1[s0]<0)continue;const ring=[];let v=s0,guard=0;
    do{ring.push([v%V,(v-v%V)/V]);if(n1[v]<0)break;const nx=n1[v];n1[v]=n2[v];n2[v]=-1;v=nx}while(v!==s0&&++guard<4e6);
    if(ring.length<4)continue;polys.push(simplify(ring,1.1).map(([a,b])=>[x0+a/k,y0+b/k]))}
  return polys.length?{status:'ok',polys}:{status:'none'};
}
function simplify(ring,eps){
  const rdp=pts=>{if(pts.length<3)return pts;let mi=0,md=0;const a=pts[0],b=pts.at(-1);
    for(let i=1;i<pts.length-1;i++){const dd=segProj(pts[i],a,b).d;if(dd>md){md=dd;mi=i}}
    if(md<=eps)return[a,b];return[...rdp(pts.slice(0,mi+1)).slice(0,-1),...rdp(pts.slice(mi))]};
  let far=0,fd=0;ring.forEach((q,i)=>{const dd=len(sub(q,ring[0]));if(dd>fd){fd=dd;far=i}});
  const A=rdp(ring.slice(0,far+1)),B=rdp([...ring.slice(far),ring[0]]);return[...A.slice(0,-1),...B.slice(0,-1)];
}
// --- Pathfinder : réunion, soustraction, intersection, exclusion, diviser
// formes acceptées : cercles entiers, zones remplies, résultats du Pathfinder,
// et polygones fermés formés par des segments sélectionnés (triangle, carré…)
function pfInputs(ids=sel){
  const list=objs.filter(o=>ids.has(o.id)),out=[];
  for(const o of list){const g=G.get(o.id);if(!g)continue;
    if(g.ci&&!g.arc)out.push({objs:[o],rings:[Pathfinder.circle(g.c,g.r)],style:o});
    else if(g.paint)out.push({objs:[o],rings:g.polys,style:{color:null,size:S.size,dash:false,fill:o.fill}});
    else if(g.shape)out.push({objs:[o],rings:g.polys,style:o});}
  // segments : chaque boucle fermée (chaque sommet relié à exactement deux segments) devient un polygone
  const segs=list.filter(o=>o.t==='seg'&&G.get(o.id)),deg=new Map();
  for(const sg of segs)for(const v of[sg.a,sg.b])deg.set(v,(deg.get(v)||0)+1);
  const used=new Set();
  for(const s0 of segs){if(used.has(s0.id)||deg.get(s0.a)!==2||deg.get(s0.b)!==2)continue;
    const loop=[s0],ring=[s0.a];let v=s0.b,cur=s0,ok=true;used.add(s0.id);
    while(v!==s0.a){ring.push(v);const nx=segs.find(t=>!used.has(t.id)&&t!==cur&&(t.a===v||t.b===v));
      if(!nx||deg.get(v)!==2){ok=false;break}used.add(nx.id);loop.push(nx);v=nx.a===v?nx.b:nx.a;cur=nx}
    if(ok&&ring.length>=3)out.push({objs:loop,rings:[ring.map(P)],style:s0});
  }
  // ordre d'empilement : l'élément créé le plus tôt est « derrière »
  return out.sort((a,b)=>objs.indexOf(a.objs[0])-objs.indexOf(b.objs[0]));
}
// --- Concepteur de forme (Maj+M) : cliquer / glisser sur les zones délimitées par les formes
// sans touche ou Maj : « + » réunit les zones ; Ctrl ou Alt : « − » les retire
const SB={key:'',pieces:[],hover:-1,chosen:null,mode:'plus',list:[],mouse:null};
function sbList(){let l=pfInputs();if(l.length<2)l=pfInputs(new Set(objs.map(o=>o.id)));return l} // la sélection, sinon toute la figure
function sbRefresh(){
  compute();const l=sbList(),key=JSON.stringify(l.map(x=>x.rings));
  if(key===SB.key)return;SB.key=key;SB.list=l;SB.hover=-1;
  try{SB.pieces=l.length>=1?Pathfinder.run('divide',l.map(x=>x.rings)):[]}catch(e){SB.pieces=[]}
}
const sbAt=q=>SB.pieces.findIndex(pc=>Pathfinder.inside(pc.rings,q));
function sbApply(){
  const idx=[...SB.chosen];SB.chosen=null;if(!idx.length){render();return}
  const list=SB.list,first=SB.pieces[idx[0]];
  let res;try{res=Pathfinder.build(list.map(x=>x.rings),idx.map(i=>SB.pieces[i].rings),SB.mode,first.src)}catch(e){toast('Calcul impossible sur ces formes');return}
  commit();
  // les éléments de départ sont remplacés ; leurs points restent en place
  for(const x of list)for(const o of x.objs){if(!objs.includes(o))continue;compute();freezeDeps(o.id);objs=objs.filter(t=>t!==o)}
  const made=res.map(r=>{const st=list[r.src].style;return{id:nid++,t:'shape',polys:r.rings,color:st.color,size:st.size||S.size,dash:!!st.dash,fill:st.fill||null}});
  objs.push(...made);sel=new Set(made.map(m=>m.id));SB.key='';save();render();
  toast(SB.mode==='plus'?(idx.length>1?idx.length+' zones réunies':'Zone séparée'):(idx.length>1?idx.length+' zones retirées':'Zone retirée'));
}
function sbDraw(){
  if(S.tool!=='builder')return;sbRefresh();
  SB.pieces.forEach((pc,i)=>{
    const on=SB.chosen&&SB.chosen.has(i),hov=i===SB.hover&&!SB.chosen;if(!on&&!hov)return;
    const P=paintPath({polys:pc.rings});c.save();c.fillStyle=SB.mode==='minus'?'rgba(214,69,61,.28)':'rgba(47,111,214,.25)';c.fill(P,'evenodd');
    c.setLineDash([4/Z,3/Z]);c.strokeStyle=SB.mode==='minus'?'#d6453d':SEL;c.lineWidth=1.5/Z;c.stroke(P);c.restore();
  });
}

/* ============================================================
   Transformations : cadre (agrandir / tourner), rotation autour d'un point,
   symétries, copier-coller, Ctrl+D (répéter la transformation), espacement identique
   ============================================================ */
// --- transformations affines : M=[a,b,c,d,e,f] ⇒ x'=a·x+c·y+e, y'=b·x+d·y+f
const Mx={
  id:()=>[1,0,0,1,0,0],
  tr:(tx,ty)=>[1,0,0,1,tx,ty],
  mul:(A,B)=>[A[0]*B[0]+A[2]*B[1],A[1]*B[0]+A[3]*B[1],A[0]*B[2]+A[2]*B[3],A[1]*B[2]+A[3]*B[3],A[0]*B[4]+A[2]*B[5]+A[4],A[1]*B[4]+A[3]*B[5]+A[5]], // A∘B
  at:(p,L)=>Mx.mul(Mx.tr(p[0],p[1]),Mx.mul(L,Mx.tr(-p[0],-p[1]))),
  rot:(p,t)=>Mx.at(p,[Math.cos(t),Math.sin(t),-Math.sin(t),Math.cos(t),0,0]),
  scale:(p,sx,sy)=>Mx.at(p,[sx,0,0,sy,0,0]),
  refl:(p,u)=>Mx.at(p,[2*u[0]*u[0]-1,2*u[0]*u[1],2*u[0]*u[1],2*u[1]*u[1]-1,0,0]),
  ap:(M,p)=>[M[0]*p[0]+M[2]*p[1]+M[4],M[1]*p[0]+M[3]*p[1]+M[5]],
  lin:(M,v)=>[M[0]*v[0]+M[2]*v[1],M[1]*v[0]+M[3]*v[1]],
  det:M=>M[0]*M[3]-M[1]*M[2]
};
// applique M à un élément à partir de sa copie d'origine v (seuls les éléments libres ou figés bougent ;
// les éléments construits suivent les points dont ils dépendent)
function applyAffine(o,v,M){
  const P=(x,y)=>Mx.ap(M,[v[x],v[y]]),A=t=>ang(Mx.lin(M,[Math.cos(t),Math.sin(t)])),k=Math.sqrt(Math.abs(Mx.det(M))),flip=Mx.det(M)<0;
  const set=(x,y,p)=>{o[x]=p[0];o[y]=p[1]};
  switch(o.t){
    case'pt':set('x','y',P('x','y'));break;
    case'guide':if(v.y!=null)o.y=Mx.ap(M,[0,v.y])[1];else o.x=Mx.ap(M,[v.x,0])[0];break;
    case'paint':case'shape':o.polys=v.polys.map(r=>r.map(p=>Mx.ap(M,p)));break;
    case'arcfix':{set('cx','cy',P('cx','cy'));o.r=v.r*k;
      const sw=v.sw!=null?v.sw:(v.full?TAU:v.ccw?-mod(v.a0-v.a1,TAU):mod(v.a1-v.a0,TAU));
      o.a0=A(v.a0);o.sw=flip?-sw:sw;delete o.a1;delete o.ccw;delete o.full;break}
    case'lnfix':{set('px','py',P('px','py'));const d=Mx.lin(M,[v.dx,v.dy]),f=len(d);[o.dx,o.dy]=mul(d,1/f);o.t0=v.t0==null?null:v.t0*f;o.t1=v.t1==null?null:v.t1*f;break}
    case'cotefix':{const a=P('ax','ay'),b=P('bx','by'),n0=perp(norm([v.bx-v.ax,v.by-v.ay])),q=Mx.ap(M,[v.ax+n0[0]*v.off,v.ay+n0[1]*v.off]);
      set('ax','ay',a);set('bx','by',b);o.off=dot(sub(q,a),perp(norm(sub(b,a))));break}
    case'coterfix':set('cx','cy',P('cx','cy'));o.r=v.r*k;o.ang=A(v.ang);break;
    case'angfix':set('vx','vy',P('vx','vy'));o.a0=A(v.a0);o.a1=A(v.a1);o.ccw=flip?!v.ccw:v.ccw;break;
  }
}
// copie profonde des éléments qu'on peut déplacer (points libres, éléments figés…) dont dépend la sélection
function movableOf(ids){
  const out=new Map(),seen=new Set(),byId=new Map(objs.map(o=>[o.id,o]));
  const walk=id=>{if(seen.has(id))return;seen.add(id);const o=byId.get(id);if(!o)return;
    if(o.t==='pt'||o.t==='arcfix'||o.t==='paint'||o.t==='shape'||o.t==='guide'||FIX.has(o.t))out.set(id,structuredClone(o));
    for(const k of REFS)if(o[k]!=null)walk(o[k]);};
  for(const id of ids)walk(id);
  return out;
}
const transformIds=(ids,M)=>{const m=movableOf(ids);for(const o of objs){const v=m.get(o.id);if(v)applyAffine(o,v,M)}};
// --- copier : la sélection et tout ce dont elle dépend, avec de nouveaux identifiants et de nouveaux noms (A → A′)
function cloneSet(ids){
  const need=new Set(),byId=new Map(objs.map(o=>[o.id,o]));
  const walk=id=>{if(need.has(id)||!byId.has(id))return;need.add(id);const o=byId.get(id);for(const k of REFS)if(o[k]!=null)walk(o[k])};
  for(const id of ids)walk(id);
  return objs.filter(o=>need.has(o.id)).map(o=>structuredClone(o));
}
function pasteClones(list){ // ajoute des copies ; renvoie les nouveaux identifiants qui correspondent à ce qui était sélectionné
  const map=new Map(),grpMap=new Map(),used=new Set(objs.filter(o=>o.name).map(o=>o.name));
  for(const o of list)map.set(o.id,nid++);
  const made=list.map(o=>{const n=structuredClone(o);n.id=map.get(o.id);for(const k of REFS)if(n[k]!=null&&map.has(n[k]))n[k]=map.get(n[k]);
    if(n.name){let nm=n.name+'′';while(used.has(nm)&&nm.length<n.name.length+3)nm+='′'; // A → A′ → A″…
      if(used.has(nm)){nm=null;for(let k=0;!nm;k++)for(let i=0;i<26&&!nm;i++){const c=String.fromCharCode(65+i)+(k||'');if(!used.has(c))nm=c}}
      used.add(nm);n.name=nm.replace(/′′/g,'″')}
    if(n.grp!=null){if(!grpMap.has(n.grp))grpMap.set(n.grp,Math.max(0,...objs.map(x=>x.grp||0),...grpMap.values())+1);n.grp=grpMap.get(n.grp)}
    return n});
  objs.push(...made);compute();
  return{made,map};
}
let clip=null;
function copySel(){if(!sel.size)return false;clip={list:cloneSet(sel),top:[...sel]};toastQuiet(sel.size+' élément'+(sel.size>1?'s':'')+' copié'+(sel.size>1?'s':''));return true}
function pasteClip(){
  if(!clip){toast('Rien à coller : copiez d’abord une sélection (Ctrl+C)');return}
  commit(true);setTool('move');
  const{map}=pasteClones(structuredClone(clip.list)),ids=clip.top.map(i=>map.get(i)).filter(Boolean);
  const off=Mx.tr(5*MM,5*MM);transformIds(ids,off);sel=new Set(ids);
  recordXf(off,true);save();render();toastQuiet('Collé');
}
// --- Ctrl+D : répéter la dernière transformation (avec copie si elle en avait fait une)
let lastXf=null,keepXf=false;
function recordXf(M,copy){
  const ids=[...sel].sort().join();
  // coller (ou copier en transformant) puis transformer la copie = une seule transformation qui crée une copie
  if(lastXf&&lastXf.copy&&!copy&&lastXf.ids===ids)lastXf={M:Mx.mul(M,lastXf.M),copy:true,ids};
  else lastXf={M,copy,ids};
}
function runXf(M,copy){ // transforme la sélection (ou une copie de la sélection) et le mémorise pour Ctrl+D
  if(!sel.size){toast('Sélectionnez d’abord les éléments (outil Sélection, V)');return false}
  commit(true);
  if(copy){const{map}=pasteClones(cloneSet(sel)),ids=[...sel].map(i=>map.get(i)).filter(Boolean);transformIds(ids,M);sel=new Set(ids)}
  else transformIds(sel,M);
  recordXf(M,copy);save();render();return true;
}
function again(){
  if(!sel.size){toast('Sélectionnez d’abord les éléments');return}
  if(!lastXf){runXf(Mx.tr(5*MM,5*MM),true);toastQuiet('Dupliqué');return} // rien à répéter : on duplique
  const{M,copy}=lastXf;
  commit(true);
  if(copy){const{map}=pasteClones(cloneSet(sel)),ids=[...sel].map(i=>map.get(i)).filter(Boolean);transformIds(ids,M);sel=new Set(ids)}
  else transformIds(sel,M);
  lastXf.ids=[...sel].sort().join();save();render();toastQuiet('Transformation répétée');
}
// --- cadre de transformation de la sélection (outil Sélection)
function selBox(){
  if(!sel.size)return null;const list=objs.filter(o=>sel.has(o.id));
  if(list.length===1&&POINTS.has(list[0].t))return null; // un point seul : pas de cadre
  const b=boxOf(list);if(!b||b[2]-b[0]<1e-6&&b[3]-b[1]<1e-6)return null;return b;
}
function boxHandles(b){
  const[x0,y0,x1,y1]=b,mx=(x0+x1)/2,my=(y0+y1)/2,pad=8/Z;
  const X0=x0-pad,Y0=y0-pad,X1=x1+pad,Y1=y1+pad;
  return{rect:[X0,Y0,X1,Y1],rot:[mx,Y0-26/Z],h:[
    {k:'nw',p:[X0,Y0],ax:[X1,Y1]},{k:'n',p:[mx,Y0],ax:[mx,Y1]},{k:'ne',p:[X1,Y0],ax:[X0,Y1]},{k:'e',p:[X1,my],ax:[X0,my]},
    {k:'se',p:[X1,Y1],ax:[X0,Y0]},{k:'s',p:[mx,Y1],ax:[mx,Y0]},{k:'sw',p:[X0,Y1],ax:[X1,Y0]},{k:'w',p:[X0,my],ax:[X1,my]}]};
}
function handleAt(q){
  if(S.tool!=='move')return null;const b=selBox();if(!b)return null;const H=boxHandles(b),T=8/Z;
  if(len(sub(q,H.rot))<T)return{k:'rot',b,H};
  for(const h of H.h)if(Math.max(Math.abs(q[0]-h.p[0]),Math.abs(q[1]-h.p[1]))<T)return{...h,b,H};
  return null;
}
function drawSelBox(){
  if(S.tool!=='move'||drag&&drag.mode==='marquee')return;const b=selBox();if(!b)return;const H=boxHandles(b),[X0,Y0,X1,Y1]=H.rect,q=1/Z;
  c.save();c.setLineDash([]);c.strokeStyle=SEL;c.lineWidth=q;c.strokeRect(X0,Y0,X1-X0,Y1-Y0);
  c.beginPath();c.moveTo((X0+X1)/2,Y0);c.lineTo(...H.rot);c.stroke();
  c.fillStyle='#fff';for(const h of H.h){c.fillRect(h.p[0]-4*q,h.p[1]-4*q,8*q,8*q);c.strokeRect(h.p[0]-4*q,h.p[1]-4*q,8*q,8*q)}
  c.beginPath();c.arc(...H.rot,5*q,0,TAU);c.fill();c.stroke();c.restore();
}
function xfDrag(q,e){ // agrandir ou tourner en tirant une poignée
  const d=drag,b=d.b;let M;
  if(d.k==='rot'){
    const ctr=[(b[0]+b[2])/2,(b[1]+b[3])/2];let t=ang(sub(q,ctr))-ang(sub(d.start,ctr));
    if(e.shiftKey)t=Math.round(t/(Math.PI/12))*(Math.PI/12);
    t=mod(t+Math.PI,TAU)-Math.PI;M=Mx.rot(ctr,t);d.info=fmtNum(-t*180/Math.PI,1)+'°';
  }else{
    const ax=e.altKey?[(b[0]+b[2])/2,(b[1]+b[3])/2]:d.ax,p0=d.start;
    const fx=d.k==='n'||d.k==='s'?1:(q[0]-ax[0])/((p0[0]-ax[0])||1e-9),fy=d.k==='e'||d.k==='w'?1:(q[1]-ax[1])/((p0[1]-ax[1])||1e-9);
    let sx=fx,sy=fy;
    if(e.shiftKey&&d.k.length===2){const f=Math.abs(fx)>Math.abs(fy)?fx:fy;sx=sy=f} // Maj : garder les proportions
    M=Mx.scale(ax,sx,sy);d.info=Math.round(Math.abs(sx)*100)+' % × '+Math.round(Math.abs(sy)*100)+' %';
  }
  if(!d.done){commit(true);d.done=true}
  for(const o of objs){const v=d.orig.get(o.id);if(v)applyAffine(o,v,M)}
  d.M=M;
}
// --- rotation autour d'un point, symétries
let xfCenter=null;
function askRotate(ctr){
  xfCenter=ctr;
  pop.innerHTML=`<label for="rotIn">Rotation</label><input id="rotIn" type="number" inputmode="decimal" step="any" value="90"><span>°</span>
    <div class="seg" id="rotDir"><button data-d="1" aria-pressed="true" title="Sens inverse des aiguilles d’une montre">↺</button><button data-d="-1" aria-pressed="false" title="Sens des aiguilles d’une montre">↻</button></div>
    <button class="ib" id="rotMove" title="Tourner les éléments sélectionnés">Tourner</button><button class="ib ok" id="rotCopy" title="Tourner une copie (Entrée)">Copier</button>`;
  pop.hidden=false;placePop(ctr);let dir=1;
  pop.querySelector('#rotDir').onclick=e=>{const b=e.target.closest('button');if(!b)return;dir=+b.dataset.d;pop.querySelectorAll('#rotDir button').forEach(x=>x.setAttribute('aria-pressed',x===b))};
  const go=copy=>{const v=parseFloat(pop.querySelector('#rotIn').value.replace(',','.'));if(!isFinite(v)){toast('Entrez un angle en degrés');return}
    const M=Mx.rot(ctr,-v*dir*Math.PI/180);closePop();xfCenter=null;if(runXf(M,copy))toastQuiet((copy?'Copie tournée de ':'Tourné de ')+fmtNum(v,1)+'° — Ctrl+D pour répéter')};
  pop.querySelector('#rotMove').onclick=()=>go(false);pop.querySelector('#rotCopy').onclick=()=>go(true);
  const inp=pop.querySelector('#rotIn');inp.onkeydown=e=>{if(e.key==='Enter')go(true);if(e.key==='Escape'){closePop();xfCenter=null;render()}};
  setTimeout(()=>{inp.focus();inp.select()},0);render();
}
function xfClick(q,e){ // outils Rotation, Symétrie axiale, Symétrie centrale
  if(!sel.size){toast('Sélectionnez d’abord les éléments à transformer (outil Sélection, V)');return}
  const t=S.tool,s=snapAt(q,{pointsOnly:true}),p=s.type!=='free'?[s.x,s.y]:q,copy=!e.shiftKey; // Maj : transformer l'original
  if(t==='rotate'){askRotate(p);return}
  if(t==='symc'){if(runXf(Mx.rot(p,Math.PI),copy))toastQuiet((copy?'Symétrique créé':'Symétrie appliquée')+' — Ctrl+D pour répéter');return}
  if(t==='reflect'){
    if(!pending.length){
      const h=s.type==='free'?hitObj(q,(o,g)=>!!g.ln):null;
      if(h){if(runXf(Mx.refl(h.g.p,h.g.d),copy))toastQuiet((copy?'Symétrique créé':'Symétrie appliquée')+' — Ctrl+D pour répéter');return}
      pending=[p];render();return; // 1er point de l'axe
    }
    const a=pending[0];pending=[];if(len(sub(p,a))<1e-6)return;
    if(runXf(Mx.refl(a,norm(sub(p,a))),copy))toastQuiet((copy?'Symétrique créé':'Symétrie appliquée')+' — Ctrl+D pour répéter');
  }
}
function drawXfAids(){
  if(xfCenter){const q=1/Z;c.save();c.setLineDash([]);c.strokeStyle=SEL;c.lineWidth=1.5*q;c.beginPath();c.arc(...xfCenter,6*q,0,TAU);c.moveTo(xfCenter[0]-10*q,xfCenter[1]);c.lineTo(xfCenter[0]+10*q,xfCenter[1]);c.moveTo(xfCenter[0],xfCenter[1]-10*q);c.lineTo(xfCenter[0],xfCenter[1]+10*q);c.stroke();c.restore()}
  if(S.tool==='reflect'&&pending.length&&Array.isArray(pending[0])&&mouse){const a=pending[0],s=snapNow||{x:mouse[0],y:mouse[1]},b=[s.x,s.y],g=lineFrom(a,b,'line');if(g)drawObj(c,{color:SEL,size:1.2/Z,dash:true},g,false)}
}
// --- espacement identique entre droites parallèles
// on repère les écarts entre droites/segments parallèles ; un point qui arrive à la même distance d'une de ces droites s'y aimante
function spacingSnap(q,T){
  const L=objs.map(o=>({o,g:G.get(o.id)})).filter(x=>x.g&&x.g.ln);if(L.length<2)return null;
  const par=(a,b)=>Math.abs(cross(a.d,b.d))<Math.sin(.5*Math.PI/180),off=(g,p)=>cross(g.d,sub(p,g.p)); // distance signée
  const refs=[];
  for(let i=0;i<L.length;i++)for(let j=i+1;j<L.length;j++){const A=L[i].g,B=L[j].g;if(!par(A,B))continue;const s=Math.abs(off(A,B.p));if(s>2)refs.push({s,A,B})}
  if(!refs.length)return null;
  let best=null;
  for(const{g}of L){
    const dq=off(g,q);
    for(const r of refs){
      if(!par(g,r.A))continue;
      const e=Math.abs(Math.abs(dq)-r.s);if(e>=T||(best&&e>=best.e))continue;
      // pas déjà occupé par une autre droite de la même famille
      const target=Math.sign(dq||1)*r.s;if(L.some(x=>x.g!==g&&par(x.g,g)&&Math.abs(off(g,x.g.p)-target)<1))continue;
      const p=sub(q,mul(perp(g.d),dq-target)); // on glisse le point perpendiculairement à la droite
      best={e,x:p[0],y:p[1],eq:{g,s:r.s,ref:r,p}};
    }
  }
  return best;
}
function drawSpacing(){
  if(!snapNow||!snapNow.eq)return;const{g,s,ref,p}=snapNow.eq,q=1/Z,PINK='#d6337a';
  const foot=(G2,pt)=>add(G2.p,mul(G2.d,dot(sub(pt,G2.p),G2.d)));
  const dim=(a,b)=>{c.beginPath();c.moveTo(...a);c.lineTo(...b);c.stroke();const dd=norm(sub(b,a));arrow(c,a,mul(dd,-1),7*q);arrow(c,b,dd,7*q);
    const m=mul(add(a,b),.5),t=S.unit==='mm'?fmtNum(s/MM,1)+' mm':fmtNum(s/MM/10,2)+' cm';
    c.save();c.font=`600 ${12*q}px Inter,sans-serif`;c.textAlign='left';c.textBaseline='middle';c.lineWidth=3*q;c.strokeStyle='#fff';c.strokeText(t,m[0]+6*q,m[1]);c.fillStyle=PINK;c.fillText(t,m[0]+6*q,m[1]);c.restore()};
  c.save();c.setLineDash([]);c.strokeStyle=PINK;c.fillStyle=PINK;c.lineWidth=1.2*q;
  // écart de référence (entre les deux droites qui le définissent)
  const mid=add(ref.A.p,mul(ref.A.d,isFinite(ref.A.t1)?ref.A.t1/2:0));dim(foot(ref.A,mid),foot(ref.B,mid));
  // nouvel écart
  dim(foot(g,p),p);
  // guide pointillé à la distance trouvée
  c.setLineDash([4*q,4*q]);const B=(VW+VH)/Z;c.beginPath();c.moveTo(...sub(p,mul(g.d,B)));c.lineTo(...add(p,mul(g.d,B)));c.stroke();
  c.restore();
}

/* ============================================================
   Règles et repères, enregistrement de l'image, rotation à la souris, Maj pendant le tracé
   ============================================================ */
// --- Maj pendant le tracé : horizontale, verticale ou diagonale (pas de 45°)
const SHIFT_TOOLS=['segment','line','ray','mid','medi','cote'];
function shiftPoint(q){
  if(!SHIFT_TOOLS.includes(S.tool)||pending.length!==1||typeof pending[0]!=='number')return null;
  const a=P(pending[0]);if(!a)return null;
  const v=sub(q,a),t=Math.round(ang(v)/(Math.PI/4))*(Math.PI/4),u=[Math.cos(t),Math.sin(t)],p=add(a,mul(u,dot(v,u)));
  return{type:'free',x:p[0],y:p[1],edge:1,shift:1};
}
// --- rotation à la souris : après avoir cliqué le centre, glisser fait tourner la sélection
// Maj : angles aimantés tous les 15° ; Alt au relâchement : tourner une copie
function rotDrag(q,e){
  const d=drag;if(!d.done&&len(sub(q,d.start))*Z<3)return;
  if(!d.done){commit(true);d.done=true;closePop()}
  let t=ang(sub(q,d.ctr))-ang(sub(d.start,d.ctr));if(e.shiftKey)t=Math.round(t/(Math.PI/12))*(Math.PI/12);
  t=mod(t+Math.PI,TAU)-Math.PI;d.M=Mx.rot(d.ctr,t);d.alt=e.altKey;d.info=fmtNum(-t*180/Math.PI,1)+'°'+(e.altKey?'  (copie)':'');
  for(const o of objs){const v=d.orig.get(o.id);if(v)applyAffine(o,v,d.M)}
}
function rotDragEnd(){
  const d=drag;drag=null;
  if(!d.done){xfClick(d.start,{shiftKey:false});return} // simple clic : nouveau centre
  if(d.alt){for(const o of objs){const v=d.orig.get(o.id);if(v)applyAffine(o,v,Mx.id())}past.pop();runXf(d.M,true);toastQuiet('Copie tournée — Ctrl+D pour répéter')}
  else{recordXf(d.M,false);save();render();toastQuiet('Tourné — Ctrl+D pour répéter')}
}
// --- règles (en haut et à gauche) et repères
const RUL_W=20,GUIDE='#19b4d8';
let guideDrag=null;
function drawRulers(){
  if(!S.rulers)return;
  const mpos=mouse;
  for(const[id,hz]of[['rulT',true],['rulL',false]]){
    const el=$(id),w=el.clientWidth,h=el.clientHeight;if(!w||!h)continue;
    if(el.width!==Math.round(w*dpr)||el.height!==Math.round(h*dpr)){el.width=Math.round(w*dpr);el.height=Math.round(h*dpr)}
    const x=el.getContext('2d');x.setTransform(dpr,0,0,dpr,0,0);x.clearRect(0,0,w,h);
    x.fillStyle=getComputedStyle(el).backgroundColor||'#fff';x.fillRect(0,0,w,h);
    const O=hz?OX:OY,L=hz?w:h,mmPx=MM*Z;
    // pas des graduations selon le zoom
    const minor=mmPx>=6?1:mmPx>=2?5:mmPx>=.6?10:50,major=mmPx>=6?10:mmPx>=2?10:mmPx>=.6?50:100,labelEvery=mmPx*major>=38?major:major*5;
    const w0=(0-O)/mmPx,w1=(L-O)/mmPx;
    x.strokeStyle='#8a93a6';x.fillStyle='#5b6577';x.lineWidth=1;x.font='10px Inter,sans-serif';
    x.beginPath();
    for(let m=Math.ceil(w0/minor)*minor;m<=w1;m+=minor){
      const s=Math.round(m*mmPx+O)+.5,big=m%major===0,len2=m%labelEvery===0?RUL_W:big?RUL_W*.55:RUL_W*.3;
      if(hz){x.moveTo(s,h);x.lineTo(s,h-len2)}else{x.moveTo(w,s);x.lineTo(w-len2,s)}
    }
    x.stroke();
    x.textBaseline='top';x.textAlign='left';
    for(let m=Math.ceil(w0/labelEvery)*labelEvery;m<=w1;m+=labelEvery){
      const s=m*mmPx+O,t=S.unit==='mm'?String(m):fmtNum(m/10,1);
      if(hz)x.fillText(t,s+3,2);else{x.save();x.translate(2,s-3);x.rotate(-Math.PI/2);x.fillText(t,0,0);x.restore()}
    }
    // position de la souris
    if(mpos){const s=(hz?mpos[0]:mpos[1])*Z+O;x.strokeStyle='#d6453d';x.beginPath();if(hz){x.moveTo(s,0);x.lineTo(s,h)}else{x.moveTo(0,s);x.lineTo(w,s)}x.stroke()}
    x.strokeStyle='#d5dce7';x.beginPath();if(hz){x.moveTo(0,h-.5);x.lineTo(w,h-.5)}else{x.moveTo(w-.5,0);x.lineTo(w-.5,h)}x.stroke();
  }
}
// points d'accroche des repères : tous les points et toutes les intersections (sauf avec le repère déplacé lui-même)
function guideTargets(skipId){
  const out=[];
  for(const o of objs){const g=G.get(o.id);if(g&&g.pt)out.push([g.x,g.y])}
  const curves=objs.filter(o=>o.id!==skipId&&(()=>{const g=G.get(o.id);return g&&(g.ln||g.ci)})());
  for(let i=0;i<curves.length;i++)for(let j=i+1;j<curves.length;j++)for(const p of inter(G.get(curves[i].id),G.get(curves[j].id)))if(p)out.push(p);
  return out;
}
// un repère s'accroche à la hauteur (ou l'abscisse) d'un point ou d'une intersection proche ; q = position de la souris
function guideSnap(v,hz,q,targets){
  guideHit=null;if(!S.magnet||altDown)return v;
  const T=8/Z;let best=null;
  for(const p of targets||guideTargets()){const d=Math.abs((hz?p[1]:p[0])-v);if(d>=T)continue;
    const far=q?Math.abs((hz?p[0]:p[1])-(hz?q[0]:q[1])):0; // à écart égal, le plus proche de la souris
    if(!best||d<best.d-1e-6||(Math.abs(d-best.d)<1e-6&&far<best.far))best={d,far,p}}
  if(!best)return v;guideHit=best.p;return hz?best.p[1]:best.p[0];
}
let guideHit=null;

for(const[id,hz]of[['rulT',true],['rulL',false]]){
  const el=$(id);
  el.addEventListener('pointerdown',e=>{e.preventDefault();el.setPointerCapture(e.pointerId);guideDrag={hz,v:null,inside:false,targets:(compute(),guideTargets())}});
  el.addEventListener('pointermove',e=>{
    if(!guideDrag)return;const r=sheet.getBoundingClientRect(),q=pos(e);
    guideDrag.inside=e.clientX>=r.left&&e.clientX<=r.right&&e.clientY>=r.top&&e.clientY<=r.bottom;
    guideDrag.v=guideSnap(hz?q[1]:q[0],hz,q,guideDrag.targets);mouse=q;render();
  });
  el.addEventListener('pointerup',()=>{
    const g=guideDrag;guideDrag=null;guideHit=null;
    if(g&&g.inside&&g.v!=null){commit();objs.push({id:nid++,t:'guide',...(g.hz?{y:g.v}:{x:g.v}),color:GUIDE,size:1,dash:false});save();toastQuiet('Repère ajouté — sélectionnez-le pour le déplacer ou le supprimer')}
    render();
  });
}
function drawGuideHit(){
  if(!guideHit||!(guideDrag||drag&&drag.mode==='sel'))return;const q=1/Z;
  c.save();c.setLineDash([]);c.strokeStyle=SEL;c.lineWidth=1.5*q;c.beginPath();c.arc(guideHit[0],guideHit[1],7*q,0,TAU);c.stroke();c.restore();
}
function drawGuideGhost(){
  drawGuideHit();
  if(!guideDrag||guideDrag.v==null)return;const vr=viewRect(),q=1/Z;
  c.save();c.setLineDash([5*q,4*q]);c.strokeStyle=GUIDE;c.lineWidth=q;c.beginPath();
  if(guideDrag.hz){c.moveTo(vr[0],guideDrag.v);c.lineTo(vr[2],guideDrag.v)}else{c.moveTo(guideDrag.v,vr[1]);c.lineTo(guideDrag.v,vr[3])}
  c.stroke();c.restore();
}
function applyRulers(){$('wrap').classList.toggle('rulers',!!S.rulers);$('showRulers').checked=!!S.rulers}
// --- enregistrer l'image
const exp={zone:'fig',margin:10,scale:2,fmt:'png',bg:'sheet',axes:false,center:true,name:'figure'};
try{Object.assign(exp,JSON.parse(localStorage.getItem('geometrie-export')||'{}'))}catch(e){}
function exportCanvas(o,maxSide){
  compute();
  const vr=viewRect(),fb=figureBox(),m=o.margin*MM;let x0,y0,w,h,shift=[0,0];
  if(o.zone==='page'&&!isInf()){
    x0=0;y0=0;w=W;h=H;
    if(o.center&&fb)shift=[W/2-(fb[0]+fb[2])/2,H/2-(fb[1]+fb[3])/2]; // la figure est centrée sur la feuille
  }else{
    const b=fb||vr;x0=b[0]-m;y0=b[1]-m;w=b[2]-b[0]+2*m;h=b[3]-b[1]+2*m; // la figure, centrée, avec la marge tout autour
  }
  let k=o.scale;if(maxSide)k=Math.min(k,maxSide/Math.max(w,h));
  const cc=document.createElement('canvas');cc.width=Math.max(1,Math.round(w*k));cc.height=Math.max(1,Math.round(h*k));
  const x=cc.getContext('2d');
  if(o.bg!=='transparent'||o.fmt==='jpeg'){x.fillStyle=S.bg||BG_DEFAULT;x.fillRect(0,0,cc.width,cc.height)}
  x.setTransform(k,0,0,k,(-x0+shift[0])*k,(-y0+shift[1])*k);x.lineCap='round';x.lineJoin='round';
  const Zs=Z;Z=1; // tailles des croix et des textes : celles de la feuille réelle
  if(o.axes)drawAxes(x,[x0-shift[0],y0-shift[1],x0+w-shift[0],y0+h-shift[1]]);
  drawFigure(x,false);Z=Zs;
  return{cc,w:Math.round(w*o.scale),h:Math.round(h*o.scale)};
}
const expDlg=$('expDlg');
function syncExp(){
  expDlg.querySelectorAll('[data-k]').forEach(b=>b.setAttribute('aria-pressed',String(exp[b.dataset.k])===b.dataset.v));
  $('expMargin').value=exp.margin;$('expAxes').checked=exp.axes;$('expCenter').checked=exp.center;$('expName').value=exp.name;
  $('expCenterRow').hidden=exp.zone!=='page'||isInf();$('expMarginRow').hidden=$('expMarginBox').hidden=exp.zone==='page'&&!isInf();
  expDlg.querySelector('[data-k=zone][data-v=page]').disabled=isInf();
  expDlg.querySelector('[data-k=bg][data-v=transparent]').disabled=exp.fmt==='jpeg';
  const r=exportCanvas(exp,520);$('expSize').textContent=r.w+' × '+r.h+' px';
  $('expPrev').src=r.cc.toDataURL(exp.fmt==='jpeg'?'image/jpeg':'image/png',.92);
  try{localStorage.setItem('geometrie-export',JSON.stringify(exp))}catch(e){}
}
expDlg.addEventListener('click',e=>{const b=e.target.closest('[data-k]');if(!b||b.disabled)return;const v=b.dataset.v;exp[b.dataset.k]=b.dataset.k==='scale'?+v:v;if(exp.fmt==='jpeg'&&exp.bg==='transparent')exp.bg='sheet';syncExp()});
$('expMargin').oninput=e=>{exp.margin=Math.max(0,parseFloat(e.target.value)||0);syncExp()};
$('expAxes').onchange=e=>{exp.axes=e.target.checked;syncExp()};
$('expCenter').onchange=e=>{exp.center=e.target.checked;syncExp()};
$('expName').oninput=e=>{exp.name=e.target.value};
$('exportBtn').onclick=()=>{if(isInf()&&exp.zone==='page')exp.zone='fig';syncExp();try{expDlg.showModal()}catch(e){expDlg.setAttribute('open','')}};
$('expCancel').onclick=()=>expDlg.close();
$('expGo').onclick=()=>{
  const r=exportCanvas(exp),type=exp.fmt==='jpeg'?'image/jpeg':'image/png',ext=exp.fmt==='jpeg'?'jpg':'png';
  const name=(exp.name||'figure').replace(/[^\p{L}\p{N} ._-]/gu,'').trim()||'figure';
  r.cc.toBlob(blob=>{
    const url=URL.createObjectURL(blob),a=document.createElement('a');a.href=url;a.download=name+'.'+ext;document.body.appendChild(a);
    try{a.click()}catch(e){}
    setTimeout(()=>{a.remove();URL.revokeObjectURL(url)},4000);
    toast('Image enregistrée : '+name+'.'+ext+' (si rien ne se passe : clic droit sur l’aperçu → Enregistrer l’image sous)');
  },type,.92);
};

// --- gomme : efface au clic et en glissant
function eraseAt(q){
  const sp=snapAt(q,{pointsOnly:true,hit:true}),pt=sp.type==='pt'?sp.id:null,h=pt?null:hitObj(q);const id=pt??(h&&h.o.id);
  if(id==null)return;
  if(!drag||!drag.done){commit();if(drag)drag.done=true}
  removeWithDeps(id);sel.delete(id);compute();save();render();
}

/* ============================================================
   Pointeur
   ============================================================ */
const pos=e=>{const b=cv.getBoundingClientRect();return[(e.clientX-b.left-OX)/Z,(e.clientY-b.top-OY)/Z]};
const draggable=o=>o&&(o.t==='pt'||o.t==='on');
function passThrough(q){ // un clic près d'un bord d'instrument ou d'un point va à l'outil, pas à l'instrument
  if(S.tool==='move'||S.tool==='hand')return false;
  const s=snapAt(q,{hit:true});return s.type==='pt'||s.type==='int'||!!s.edge;
}
cv.addEventListener('pointerdown',e=>{
  if(!pop.hidden&&S.tool!=='angleval')closePop();
  if(e.button===1||(e.button===0&&(space||S.tool==='hand'))){e.preventDefault();cv.setPointerCapture(e.pointerId);pan={x:e.clientX,y:e.clientY};cv.dataset.pan='1';return}
  if(e.button>0)return;
  cv.setPointerCapture(e.pointerId);
  const q=pos(e);
  // instruments
  const ih=instHit(q);
  if(ih&&(ih.part!=='body'||!passThrough(q))){startInst(ih,q);return}
  if(S.tool==='move'){
    const hd=handleAt(q);if(hd){drag={mode:'xf',k:hd.k,ax:hd.ax,b:hd.b,start:q,orig:movableOf(sel),done:false};render();return}
    const s=snapAt(q,{pointsOnly:true,hit:true}),h=s.type==='pt'?null:hitObj(q),id=s.type==='pt'?s.id:h?h.o.id:null;
    if(id!=null){
      const grp=groupOf(id); // un élément collé entraîne tout son groupe
      if(e.shiftKey){if(sel.has(id))grp.forEach(i=>sel.delete(i));else grp.forEach(i=>sel.add(i));render();return} // Maj+clic : ajouter ou retirer
      if(!sel.has(id))sel=new Set(grp);
      const o=objs.find(x=>x.id===id);
      drag=sel.size===1&&o.t==='on'&&o.grp==null?{mode:'pt',o,done:false}:{mode:'sel',start:q,orig:movable(),done:false,id};
    }else{if(!e.shiftKey)sel.clear();drag={mode:'marquee',a:q,b:q,base:new Set(sel)}} // glisser dans le vide : cadre de sélection
    render();return;
  }
  if(S.tool==='angleval'&&!pop.hidden)return;
  if(S.tool==='rotate'&&xfCenter&&sel.size){drag={mode:'rotdrag',ctr:xfCenter,start:q,orig:movableOf(sel),done:false};return} // glisser : rotation à la souris
  if(['rotate','reflect','symc'].includes(S.tool)){xfClick(q,e);return}
  if(S.tool==='builder'){sbRefresh();SB.mode=Pathfinder.modeOf(e);const i=sbAt(q);SB.chosen=new Set(i>=0?[i]:[]);drag={mode:'build',last:q};render();return}
  if(S.tool==='erase'){drag={mode:'erase',done:false};eraseAt(q);return}
  if(S.tool==='scissors'){cutAt(q);return}
  if(S.tool==='fill'){fillAt(q,e.altKey);return}
  toolClick(q,e);
});
cv.addEventListener('dblclick',e=>{
  if(S.tool!=='move')return;const q=pos(e),s=snapAt(q,{pointsOnly:true,hit:true});
  if(s.type==='pt'){askName(s.id);return}
  const h=hitObj(q,(o,g)=>g.ln&&o.t==='seg');if(h)askLength(h.o); // double-clic sur un segment : sa longueur
});
cv.addEventListener('pointermove',e=>{
  if(pan){panBy(e.clientX-pan.x,e.clientY-pan.y);pan={x:e.clientX,y:e.clientY};return}
  const q=pos(e);mouse=q;
  if(S.tool==='builder'){const b=cv.getBoundingClientRect();SB.mouse=[e.clientX-b.left,e.clientY-b.top];SB.mode=Pathfinder.modeOf(e)}
  if(drag&&drag.mode==='build'){ // on ramasse toutes les zones traversées
    const a=drag.last,n=Math.max(1,Math.ceil(len(sub(q,a))*Z/4));
    for(let k=1;k<=n;k++){const i=sbAt(add(a,mul(sub(q,a),k/n)));if(i>=0)SB.chosen.add(i)}
    drag.last=q;render();return;
  }
  if(S.tool==='builder'){sbRefresh();SB.hover=sbAt(q);snapNow=null;render();return}
  if(S.tool==='scissors'){const p=cutPreview(q);hoverObj=p?p.id:null;snapNow=p?{type:'int',x:p.x,y:p.y}:null;render();return}
  if(drag){moveDrag(q,e);render();return}
  const ih=instHit(q),hd=handleAt(q);
  if(hd){cv.dataset.over=hd.k==='rot'?'rot':'tip';snapNow=null;hoverObj=null;render();return}
  cv.dataset.over=ih?(ih.part==='body'?(passThrough(q)?'':'inst'):ih.part==='rot'||ih.part==='knob'?'rot':'tip'):'';
  const pick=S.tool==='scissors'||(S.tool==='cote'&&!pending.length)||['perp','par'].includes(S.tool)&&!pending.length||S.tool==='erase'||S.tool==='move'||((S.tool==='mid'||S.tool==='medi'||S.tool==='report')&&!pending.length);
  snapNow=e.shiftKey&&shiftPoint(q)?shiftPoint(q):['move','hand'].includes(S.tool)?null:(['perp','par'].includes(S.tool)&&!pending.length?null:snapAt(q));
  if(pick){const s=snapAt(q,{pointsOnly:true,hit:true});const h=s.type==='pt'?null:hitObj(q,S.tool==='perp'||S.tool==='par'?(o,g)=>!!g.ln:S.tool==='erase'||S.tool==='move'?()=>true:S.tool==='scissors'?(o,g)=>(g.ln&&o.t==='seg')||!!g.ci:S.tool==='cote'?(o,g)=>(g.ln&&o.t==='seg')||!!g.ci:(o,g)=>g.ln&&o.t==='seg');hoverObj=s.type==='pt'&&(S.tool==='erase'||S.tool==='move')?s.id:h?h.o.id:null;if(hoverObj!=null&&S.tool!=='erase'&&S.tool!=='move')snapNow=null}
  else if(!(['perp','par'].includes(S.tool)&&pending.length))hoverObj=null;
  if(S.tool==='arc'&&pending.length===2){const ce=P(pending[0]);if(ce){const a=ang(sub(q,ce));let d=a-arcLast;d=mod(d+Math.PI,TAU)-Math.PI;arcSweep+=d;arcLast=a}}
  render();
});
cv.addEventListener('pointerleave',()=>{if(!drag&&!pan){mouse=null;snapNow=null;SB.mouse=null;SB.hover=-1;render()}});
cv.addEventListener('contextmenu',e=>{if(S.tool==='builder')e.preventDefault()}); // Ctrl+clic sur Mac
for(const ev of['keydown','keyup'])document.addEventListener(ev,e=>{if(S.tool==='builder'&&['Control','Alt','Meta','Shift'].includes(e.key)){SB.mode=Pathfinder.modeOf(e);render()}});
function endPointer(){
  if(pan){pan=null;delete cv.dataset.pan;return}
  if(drag&&drag.mode==='build'){drag=null;sbApply();return}
  if(drag&&drag.mode==='rotdrag'){rotDragEnd();return}
  if(drag){
    if(drag.mode==='sel'&&!drag.done)sel=new Set(groupOf(drag.id)); // simple clic dans une sélection : ne garder que cet élément
    if(drag.mode==='sel'&&drag.done&&drag.d)recordXf(Mx.tr(...drag.d),false); // un déplacement compte pour Ctrl+D
    if(drag.mode==='xf'&&drag.done&&drag.M)recordXf(drag.M,false);
    if(drag.trace){const t=drag.trace;if(Math.abs(t.sweep)>.02){commit();const full=Math.abs(t.sweep)>=TAU-1e-3;objs.push({id:nid++,t:'arcfix',cx:t.c[0],cy:t.c[1],r:t.r,a0:t.a0,sw:full?TAU:t.sweep,color:S.color,size:S.size,dash:dashOf('compass')})}}
    if(drag.mode==='inst'&&drag.n!=='compass')settleInst(drag.n);
    drag=null;snapNow=null;guideHit=null;save();render();
  }
}
cv.addEventListener('pointerup',endPointer);cv.addEventListener('pointercancel',endPointer);

function startInst(ih,q){
  const I=S.inst[ih.n];
  if(ih.n==='compass'){
    const g=compassGeo();
    if(ih.part==='knob')drag={mode:'inst',n:'compass',part:'knob',trace:{c:g.N,r:g.r,a0:ang(sub(g.Pn,g.N)),sweep:0,last:ang(sub(g.Pn,g.N))}};
    else drag={mode:'inst',n:'compass',part:ih.part,start:q,orig:{...I}};
  }else if(ih.part==='rot'){const o=[I.x,I.y];drag={mode:'inst',n:ih.n,part:'rot',a0:I.a,m0:ang(sub(q,o))}}
  else drag={mode:'inst',n:ih.n,part:'body',start:q,orig:{...I}};
  render();
}
// Quand on pose la règle, l'équerre ou le rapporteur (aimant actif) :
// 1. son bord s'aligne sur une droite ou un segment presque parallèle et proche ;
// 2. son origine (0 de la règle, angle droit de l'équerre, centre du rapporteur) s'accroche à un point proche.
function settleInst(n){
  if(!S.magnet)return;
  const I=S.inst[n],o=[I.x,I.y],T=16/Z,ATOL=5*Math.PI/180;
  const edges=n==='square'?[0,-Math.PI/2]:[0]; // directions des bords qui passent par l'origine
  let best=null;
  for(const ob of objs){const g=G.get(ob.id);if(!g||!g.ln)continue;
    for(const off of edges){
      const dir=I.a+off,la=ang(g.d);let da=mod(la-dir+Math.PI/2,Math.PI)-Math.PI/2; // écart d'angle, au demi-tour près
      if(Math.abs(da)>ATOL)continue;
      // distance du bord à la droite : on mesure au milieu du bord, pour une règle posée de travers sur un segment
      const mid=add(o,mul([Math.cos(dir),Math.sin(dir)],n==='ruler'?RUL.len/2:n==='square'?(off?SQ.b:SQ.a)/2:0)),d=Math.abs(cross(g.d,sub(mid,g.p)));
      const dorig=Math.abs(cross(g.d,sub(o,g.p)));
      if(Math.min(d,dorig)<T&&(!best||d<best.d))best={d,da,g};
    }
  }
  if(best){I.a+=best.da;const f=sub(o,best.g.p),t=dot(f,best.g.d),pr=add(best.g.p,mul(best.g.d,t));I.x=pr[0];I.y=pr[1]}
  // origine sur un point proche (en restant sur la droite si on vient de s'aligner)
  const s=snapAt([I.x,I.y],{pointsOnly:true});
  if(s.type!=='free'&&len(sub([s.x,s.y],[I.x,I.y]))<T){I.x=s.x;I.y=s.y}
  if(best||s.type!=='free')toastQuiet('Aimanté');
}
// points libres (et arcs tracés au compas) dont dépend la sélection : ce sont eux qu'on déplace
function movable(){return movableOf(sel)}
function movableOLD(){
  const out=new Map(),seen=new Set(),byId=new Map(objs.map(o=>[o.id,o]));
  const walk=id=>{if(seen.has(id))return;seen.add(id);const o=byId.get(id);if(!o)return;
    if(o.t==='pt')out.set(id,{x:o.x,y:o.y});else if(o.t==='arcfix')out.set(id,{cx:o.cx,cy:o.cy});else if(o.t==='paint'||o.t==='shape')out.set(id,{polys:o.polys});else if(FIX.has(o.t))out.set(id,{...o});
    for(const k of REFS)if(o[k]!=null)walk(o[k]);};
  for(const id of sel)walk(id);
  return out;
}
// l'objet touche-t-il le cadre ? (il suffit qu'une partie soit dedans)
function segHitsRect(p,q,x0,y0,x1,y1){
  const ins=r=>r[0]>=x0&&r[0]<=x1&&r[1]>=y0&&r[1]<=y1;if(ins(p)||ins(q))return true;
  const C=[[x0,y0],[x1,y0],[x1,y1],[x0,y1]];
  for(let i=0;i<4;i++){const a=C[i],b=C[(i+1)%4],r=sub(q,p),s2=sub(b,a),den=cross(r,s2);if(Math.abs(den)<1e-12)continue;
    const t=cross(sub(a,p),s2)/den,u=cross(sub(a,p),r)/den;if(t>=0&&t<=1&&u>=0&&u<=1)return true}
  return false;
}
function touches(o,g,a,b){
  const x0=Math.min(a[0],b[0]),x1=Math.max(a[0],b[0]),y0=Math.min(a[1],b[1]),y1=Math.max(a[1],b[1]);
  const poly=pts=>{for(let i=0;i<pts.length-1;i++)if(segHitsRect(pts[i],pts[i+1],x0,y0,x1,y1))return true;return false};
  if(g.pt)return x0<=g.x&&g.x<=x1&&y0<=g.y&&g.y<=y1;
  if(g.ln){const B=(W+H)*2,t0=Math.max(g.t0,-B),t1=Math.min(g.t1,B);return poly([add(g.p,mul(g.d,t0)),add(g.p,mul(g.d,t1))])}
  if(g.ci||g.an){
    const c0=g.ci?g.c:g.v,r=g.ci?g.r:ANG_R,arc=g.ci?g.arc:[g.a0,g.a1,g.ccw];
    let a0=0,span=TAU;if(arc){a0=arc[0];span=arc[2]?-mod(arc[0]-arc[1],TAU):mod(arc[1]-arc[0],TAU)}
    const n=64,pts=[];for(let i=0;i<=n;i++){const t=a0+span*i/n;pts.push(add(c0,[r*Math.cos(t),r*Math.sin(t)]))}
    return poly(pts);
  }
  if(g.co)return poly(coteEnds(g));
  if(g.paint||g.shape)return g.polys.some(r=>poly([...r,r[0]]))||hitCtx.isPointInPath(paintPath(g),(x0+x1)/2,(y0+y1)/2,'evenodd');
  return false;
}
function inRect(o,g,a,b){ // l'objet est-il entièrement dans le cadre ?
  const x0=Math.min(a[0],b[0]),x1=Math.max(a[0],b[0]),y0=Math.min(a[1],b[1]),y1=Math.max(a[1],b[1]);
  const ins=p=>p&&p[0]>=x0&&p[0]<=x1&&p[1]>=y0&&p[1]<=y1;
  if(g.pt)return ins([g.x,g.y]);
  if(g.an)return ins(g.v);
  if(g.ln){if(g.kind==='seg')return ins(g.p)&&ins(add(g.p,mul(g.d,g.t1)));
    const pts=['a','b','v','p'].map(k=>o[k]!=null?P(o[k]):null).filter(Boolean);return pts.length>0&&pts.every(ins)}
  if(g.ci){if(!g.arc)return ins(sub(g.c,[g.r,g.r]))&&ins(add(g.c,[g.r,g.r]));
    const[a0,a1,ccw]=g.arc,span=ccw?-mod(a0-a1,TAU):mod(a1-a0,TAU);
    for(let i=0;i<=16;i++){const t=a0+span*i/16;if(!ins(add(g.c,[g.r*Math.cos(t),g.r*Math.sin(t)])))return false}return true}
  return false;
}
function applyMove(o,v,d){
  if(o.t==='guide'){if(v.y!=null)o.y=v.y+d[1];else o.x=v.x+d[0];return}
  if(FIX.has(o.t)){const pairs={lnfix:[['px','py']],cotefix:[['ax','ay'],['bx','by']],coterfix:[['cx','cy']],angfix:[['vx','vy']]}[o.t];
    for(const[x,y]of pairs){o[x]=v[x]+d[0];o[y]=v[y]+d[1]}return}
  if(o.t==='pt'){o.x=v.x+d[0];o.y=v.y+d[1]}else if(o.t==='paint'||o.t==='shape')o.polys=v.polys.map(r=>r.map(p=>add(p,d)));else{o.cx=v.cx+d[0];o.cy=v.cy+d[1]}}
function shiftSel(d){ // déplacer la sélection d'un vecteur (px de la feuille)
  const m=movable();if(!m.size)return;commit(true);
  for(const o of objs){const v=m.get(o.id);if(v)applyMove(o,v,d)}
  recordXf(Mx.tr(...d),false);save();render();
}
function deleteSel(){
  if(!sel.size)return;commit();let n=0;for(const id of[...sel])if(objs.some(o=>o.id===id))n+=removeWithDeps(id);
  sel.clear();save();render();toastQuiet(n+' objet'+(n>1?'s':'')+' supprimé'+(n>1?'s':''));
}
function moveDrag(q,e){
  if(drag.mode==='erase'){eraseAt(q);return}
  if(drag.mode==='marquee'){
    drag.b=q;sel=new Set(drag.base);
    for(const o of objs){const g=G.get(o.id);if(g&&touches(o,g,drag.a,drag.b))groupOf(o.id).forEach(i=>sel.add(i))}
    return;
  }
  if(drag.mode==='xf'){xfDrag(q,e);return}
  if(drag.mode==='rotdrag'){rotDrag(q,e);return}
  if(drag.mode==='sel'){
    let d=sub(q,drag.start);if(!drag.done&&len(d)*Z<2)return; // petit seuil pour ne pas déplacer sur un simple clic
    if(!drag.done){commit(true);drag.done=true}
    // un repère seul s'aimante aux points et aux intersections
    const only=sel.size===1&&objs.find(o=>sel.has(o.id));
    if(only&&only.t==='guide'){const v0=drag.orig.get(only.id),hz=v0.y!=null;
      if(!drag.targets)drag.targets=guideTargets(only.id);
      const nv=guideSnap((hz?v0.y:v0.x)+(hz?d[1]:d[0]),hz,q,drag.targets);d=hz?[0,nv-v0.y]:[nv-v0.x,0]}
    else guideHit=null;
    drag.d=d;
    for(const o of objs){const v=drag.orig.get(o.id);if(v)applyMove(o,v,d)}
    return;
  }
  if(drag.mode==='pt'){
    const o=drag.o;if(!drag.done){commit();drag.done=true}
    if(o.t==='pt'){o.x=isInf()?q[0]:Math.max(0,Math.min(W,q[0]));o.y=isInf()?q[1]:Math.max(0,Math.min(H,q[1]))}
    else{const b=G.get(o.o);if(b&&b.ln)o.k=Math.max(b.t0,Math.min(b.t1,dot(sub(q,b.p),b.d)));else if(b&&b.ci)o.k=ang(sub(q,b.c))}
    return;
  }
  const I=S.inst[drag.n];
  if(drag.n==='compass'){
    if(drag.part==='knob'){
      const t=drag.trace,a=ang(sub(q,t.c));let d=mod(a-t.last+Math.PI,TAU)-Math.PI;t.sweep=Math.max(-TAU,Math.min(TAU,t.sweep+d));t.last=a;
      const p=add(t.c,[t.r*Math.cos(t.a0+t.sweep),t.r*Math.sin(t.a0+t.sweep)]);I.px=p[0];I.py=p[1];return;
    }
    if(drag.part==='body'){
      let d=sub(q,drag.start);
      // la pointe sèche se pose sur un point ou une intersection proche (aimant)
      const tip=[drag.orig.nx+d[0],drag.orig.ny+d[1]],s=snapAt(tip,{pointsOnly:true});
      if(s.type!=='free'){d=sub([s.x,s.y],[drag.orig.nx,drag.orig.ny]);snapNow=s}else snapNow=null;
      I.nx=drag.orig.nx+d[0];I.ny=drag.orig.ny+d[1];I.px=drag.orig.px+d[0];I.py=drag.orig.py+d[1];return}
    // pointe ou mine : s'accroche aux points ; écartement limité par les branches
    const s=snapAt(q,{pointsOnly:drag.part==='needle'});let p=s.type!=='free'||s.edge?[s.x,s.y]:q;snapNow=s.type!=='free'||s.edge?s:null;
    const other=drag.part==='needle'?[I.px,I.py]:[I.nx,I.ny],v=sub(p,other);if(len(v)>LEG*1.9)p=add(other,mul(norm(v),LEG*1.9));
    if(drag.part==='needle'){I.nx=p[0];I.ny=p[1]}else{I.px=p[0];I.py=p[1]}
    return;
  }
  if(drag.part==='rot'){let a=drag.a0+ang(sub(q,[I.x,I.y]))-drag.m0;if(e.shiftKey)a=Math.round(a/(Math.PI/12))*(Math.PI/12);I.a=a;toastQuiet(fmtNum(mod(-a*180/Math.PI,360),1)+'°');return}
  const d=sub(q,drag.start);I.x=drag.orig.x+d[0];I.y=drag.orig.y+d[1];
}

/* ============================================================
   Vue : zoom et déplacement (comme pour le quadrillage)
   ============================================================ */
function pageSize(){const f=FORMATS[S.page?.f]||FORMATS.A4,land=S.page?.o==='paysage'&&f.w!==f.h;return land?[f.h,f.w]:[f.w,f.h]}
const fmtLabel=()=>{const f=FORMATS[S.page?.f]||FORMATS.A4;return f.label+(f.inf||f.w===f.h?'':' · '+(S.page?.o==='paysage'?'paysage':'portrait'))};
const ZMIN=.05,ZMAX=8,M=16;
const fitZ=()=>Math.max(ZMIN,Math.min((VW-2*M)/W,(VH-2*M)/H));
function redraw(){$('zoomVal').textContent=Math.round(Z*100)+' %';render()}
function toOrigin(){const o=origin();OX=VW/2-o[0]*Z;OY=VH/2-o[1]*Z;fitted=false;clampView();closePop();redraw()}
// barres de défilement : l'étendue est la feuille, ou (toile infinie) la figure et la vue, avec une marge
function extent(){
  const vr=viewRect();if(!isInf())return[0,0,W,H];
  const b=figureBox()||[...origin(),...origin()],m=300;
  return[Math.min(b[0]-m,vr[0]),Math.min(b[1]-m,vr[1]),Math.max(b[2]+m,vr[2]),Math.max(b[3]+m,vr[3])];
}
function updateBars(){
  const e=extent(),vr=viewRect();
  for(const[id,i0,i1,v0,v1]of[['sbH',0,2,vr[0],vr[2]],['sbV',1,3,vr[1],vr[3]]]){
    const bar=$(id),th=bar.firstElementChild,L=e[i1]-e[i0],a=Math.max(0,(Math.max(v0,e[i0])-e[i0])/L),b=Math.min(1,(Math.min(v1,e[i1])-e[i0])/L);
    const full=b-a>=.999;bar.hidden=full;if(full)continue;
    if(id==='sbH'){th.style.left=a*100+'%';th.style.width=Math.max(4,(b-a)*100)+'%'}else{th.style.top=a*100+'%';th.style.height=Math.max(4,(b-a)*100)+'%'}
  }
}
for(const id of['sbH','sbV']){
  const bar=$(id),th=bar.firstElementChild,hz=id==='sbH';
  th.addEventListener('pointerdown',e=>{
    e.preventDefault();e.stopPropagation();th.setPointerCapture(e.pointerId);
    const e0=extent(),L=(hz?e0[2]-e0[0]:e0[3]-e0[1]),track=hz?bar.clientWidth:bar.clientHeight;let last=hz?e.clientX:e.clientY;
    const mv=ev=>{const cur=hz?ev.clientX:ev.clientY,d=(cur-last)/track*L*Z;last=cur;hz?panBy(-d,0):panBy(0,-d)};
    const up=()=>{th.removeEventListener('pointermove',mv);th.removeEventListener('pointerup',up)};
    th.addEventListener('pointermove',mv);th.addEventListener('pointerup',up);
  });
  bar.addEventListener('pointerdown',e=>{ // clic sur le rail : on saute d'une page
    if(e.target!==bar)return;const r=th.getBoundingClientRect(),before=hz?e.clientX<r.left:e.clientY<r.top,step=(hz?VW:VH)*.9;
    hz?panBy(before?step:-step,0):panBy(0,before?step:-step);
  });
}
$('zoomOrigin').onclick=toOrigin;
function fit(){
  if(isInf()){ // toile infinie : on cadre la figure, ou l'origine à 100 % si la toile est vide
    const b=figureBox();
    if(b){Z=Math.max(ZMIN,Math.min(2,(VW-8*M)/Math.max(1,b[2]-b[0]),(VH-8*M)/Math.max(1,b[3]-b[1])));OX=VW/2-(b[0]+b[2])/2*Z;OY=VH/2-(b[1]+b[3])/2*Z}
    else{Z=1;OX=VW/2;OY=VH/2}
    fitted=true;redraw();return;
  }
  Z=fitZ();OX=(VW-W*Z)/2;OY=(VH-H*Z)/2;fitted=true;redraw()}
function figureBox(){return boxOf(objs)}
function boxOf(list){ // boîte englobant des éléments
  let b=null;const addp=(x,y)=>{b=b?[Math.min(b[0],x),Math.min(b[1],y),Math.max(b[2],x),Math.max(b[3],y)]:[x,y,x,y]};
  for(const o of list){const g=G.get(o.id);if(!g)continue;if(g.pt)addp(g.x,g.y);else if(g.ci){addp(g.c[0]-g.r,g.c[1]-g.r);addp(g.c[0]+g.r,g.c[1]+g.r)}
    else if(g.ln&&g.kind==='seg'){addp(...g.p);addp(...add(g.p,mul(g.d,g.t1)))}else if(g.paint||g.shape)for(const r of g.polys)for(const p of r)addp(...p);else if(g.co)for(const p of coteEnds(g))addp(...p)}
  return b;
}
function clampView(){if(isInf())return;const ax=(o,size,vp)=>size<=vp-2*M?(vp-size)/2:Math.min(M,Math.max(vp-M-size,o));OX=ax(OX,W*Z,VW);OY=ax(OY,H*Z,VH)}
function zoomAt(nz,sx=VW/2,sy=VH/2){nz=Math.max(Math.min(ZMIN,fitZ()),Math.min(ZMAX,nz));OX=sx-(sx-OX)*nz/Z;OY=sy-(sy-OY)*nz/Z;Z=nz;fitted=false;clampView();closePop();redraw()}
function panBy(dx,dy){OX+=dx;OY+=dy;fitted=false;clampView();closePop();redraw()}
const STEPS=[.1,.15,.25,.33,.5,.67,.75,1,1.25,1.5,2,3,4,6,8];
const stepZoom=dir=>zoomAt(dir>0?(STEPS.find(z=>z>Z+1e-3)||ZMAX):([...STEPS].reverse().find(z=>z<Z-1e-3)||ZMIN));
$('zoomIn').onclick=()=>stepZoom(1);$('zoomOut').onclick=()=>stepZoom(-1);$('zoomVal').onclick=()=>zoomAt(1);$('zoomFit').onclick=()=>fit();
cv.addEventListener('wheel',e=>{
  e.preventDefault();const b=cv.getBoundingClientRect(),sx=e.clientX-b.left,sy=e.clientY-b.top;
  if(e.ctrlKey||e.metaKey)zoomAt(Z*Math.exp(-e.deltaY*(e.deltaMode?0.02:0.0007)),sx,sy); // ≈ 7 % par cran de molette
  else panBy(-(e.shiftKey?e.deltaY:e.deltaX),-(e.shiftKey?0:e.deltaY));
},{passive:false});
function resize(){
  dpr=window.devicePixelRatio||1;[W,H]=pageSize();VW=sheet.clientWidth;VH=sheet.clientHeight;
  cv.width=Math.round(VW*dpr);cv.height=Math.round(VH*dpr);$('fmtBtn').textContent=fmtLabel();
  if(fitted&&!(isInf()&&objs.length))fit();else{clampView();redraw()}
}
const ro=new ResizeObserver(resize);ro.observe(sheet);

/* ============================================================
   Clavier, réglages, format, copie
   ============================================================ */
const KEYS={n:'medi',x:'scissors',f:'fill',q:'cote',v:'move',h:'hand',p:'point',s:'segment',d:'line',r:'ray',m:'mid',e:'perp',l:'par',b:'bis',c:'circle',k:'report',a:'arc',g:'angle',t:'angleval'};
document.addEventListener('keydown',e=>{
  if(e.target.closest('input,select,textarea,dialog'))return;
  const k=e.key.toLowerCase(),mod=e.ctrlKey||e.metaKey;
  if(mod){
    if(k==='+'||k==='='){e.preventDefault();stepZoom(1)}else if(k==='-'){e.preventDefault();stepZoom(-1)}
    else if(k==='0'){e.preventDefault();fit()}else if(k==='1'){e.preventDefault();zoomAt(1)}
    else if(k==='a'){e.preventDefault();setTool('move');sel=new Set(objs.map(o=>o.id));render()}
    else if(k==='g'){e.preventDefault();glue()}
    else if(k==='c'){if(copySel())e.preventDefault()}
    else if(k==='x'){if(copySel()){e.preventDefault();deleteSel()}}
    else if(k==='v'){e.preventDefault();pasteClip()}
    else if(k==='d'){e.preventDefault();again()}
    else if(k==='z'&&!e.shiftKey){e.preventDefault();undo()}else if(k==='z'&&e.shiftKey){e.preventDefault();redoF()}else if(k==='y'){e.preventDefault();toggleOutline()}
    return;
  }
  if(e.key===' '){e.preventDefault();if(!space){space=true;cv.dataset.space='1'}return}
  if(e.key==='Escape'){pending=[];xfCenter=null;sel.clear();closePop();render();return}
  if((e.key==='Delete'||e.key==='Backspace')&&sel.size){e.preventDefault();deleteSel();return}
  if(e.key.startsWith('Arrow')&&sel.size&&S.tool==='move'){e.preventDefault();const st=(e.shiftKey?10:1)*MM;shiftSel({ArrowLeft:[-st,0],ArrowRight:[st,0],ArrowUp:[0,-st],ArrowDown:[0,st]}[e.key]);return}
  if(e.shiftKey&&k==='e'){setTool('erase');return}
  if(e.shiftKey&&k==='r'){setTool('rotate');return}
  if(e.shiftKey&&k==='o'){setTool('reflect');return}
  if(e.shiftKey&&k==='m'){setTool('builder');return}
  if(k==='o'&&!e.shiftKey&&!e.altKey){toOrigin();return}
  if(!e.shiftKey&&!e.altKey&&KEYS[k])setTool(KEYS[k]);
});
document.addEventListener('keyup',e=>{if(e.key===' '){space=false;delete cv.dataset.space}if(e.key==='Alt'){altDown=false}});
document.addEventListener('keydown',e=>{if(e.key==='Alt'){altDown=true;e.preventDefault()}});
window.addEventListener('blur',()=>{altDown=false;space=false});

const pal=$('pal');
pal.innerHTML=COLORS.map(x=>`<button class="sw" data-c="${x}" style="background:${x}" aria-label="Couleur ${x}"></button>`).join('');
function syncProps(){
  pal.querySelectorAll('.sw').forEach(b=>b.setAttribute('aria-pressed',b.dataset.c===S.color));
  $('size').value=S.size;$('sizeVal').textContent=S.size+' px';
  syncStyles();$('magnet').checked=S.magnet;
  $('unit').querySelectorAll('button').forEach(b=>b.setAttribute('aria-pressed',b.dataset.v===S.unit));
  $('axes').checked=S.axes;$('showPoints').checked=S.showPoints!==false;$('showLen').checked=S.showLen;$('showNames').checked=S.showNames;$('bgCol').value=S.bg||BG_DEFAULT;
}
function styleSel(prop,v){ // avec l'outil Déplacer, le style s'applique à l'objet sélectionné
  if(S.tool!=='move'||!sel.size)return;commit();for(const o of objs)if(sel.has(o.id))o[prop]=v;
}
pal.onclick=e=>{const b=e.target.closest('.sw');if(!b)return;S.color=b.dataset.c;styleSel('color',S.color);syncProps();save();render()};
$('custom').onchange=e=>{S.color=e.target.value;styleSel('color',S.color);syncProps();save();render()};
$('size').oninput=e=>{S.size=+e.target.value;$('sizeVal').textContent=S.size+' px';save();render()};
$('size').onchange=()=>{styleSel('size',S.size);save();render()};
$('dash').onclick=e=>{
  const b=e.target.closest('button');if(!b||b.disabled)return;const v=b.dataset.v==='1';
  if(S.tool==='move'){styleSel('dash',v);save();render();return} // change l'objet sélectionné
  S.dashBy[S.tool]=v;syncStyles();save();
};
$('magnet').onchange=e=>{S.magnet=e.target.checked;snapNow=null;save();render();toastQuiet(S.magnet?'Aimant activé':'Aimant désactivé')};
$('unit').onclick=e=>{const b=e.target.closest('button');if(!b)return;S.unit=b.dataset.v;syncProps();save();render()};
$('axes').onchange=e=>{S.axes=e.target.checked;save();render()};
$('showPoints').onchange=e=>{S.showPoints=e.target.checked;save();render()};
$('showRulers').onchange=e=>{S.rulers=e.target.checked;applyRulers();save();resize()};
$('showLen').onchange=e=>{S.showLen=e.target.checked;save();render()};
$('showNames').onchange=e=>{S.showNames=e.target.checked;save();render()};
$('bgCol').oninput=e=>{S.bg=e.target.value;save();render()};
$('undo').onclick=undo;$('redo').onclick=redoF;$('del').onclick=deleteSel;
function toggleOutline(){S.outline=!S.outline;$('outline').setAttribute('aria-pressed',!!S.outline);save();render();toast(S.outline?'Contours seulement (Ctrl+Y pour revenir)':'Aperçu normal')}
$('outline').onclick=toggleOutline;$('outline').setAttribute('aria-pressed',!!S.outline);
$('clear').onclick=()=>{if(!objs.length)return;commit();objs=[];pending=[];sel.clear();save();render();toast('Feuille effacée — Ctrl+Z pour annuler')};

$('copy').onclick=async()=>{
  try{
    const k=2,cc=document.createElement('canvas'),inf=isInf(),vr=viewRect();
    // feuille : toute la page ; toile infinie : la partie visible à l'écran
    const[x0,y0,w,h]=inf?[vr[0],vr[1],vr[2]-vr[0],vr[3]-vr[1]]:[0,0,W,H],sc=inf?k*Z:k;
    cc.width=Math.round(w*sc);cc.height=Math.round(h*sc);
    const x=cc.getContext('2d');x.setTransform(sc,0,0,sc,-x0*sc,-y0*sc);x.fillStyle=S.bg||BG_DEFAULT;x.fillRect(x0,y0,w,h);x.lineCap='round';x.lineJoin='round';
    if(S.axes)drawAxes(x,inf?vr:[0,0,W,H]);
    drawFigure(x,false);
    const blob=await new Promise(r=>cc.toBlob(r,'image/png'));
    await navigator.clipboard.write([new ClipboardItem({'image/png':blob})]);
    toast('Figure copiée dans le presse-papiers');
  }catch(err){toast('Copie refusée par le navigateur')}
};

// format de la feuille
const dlg=$('fmtDlg');let pick={f:'A4',o:'portrait'};
function syncDlg(){
  dlg.querySelectorAll('[data-f]').forEach(b=>b.setAttribute('aria-pressed',b.dataset.f===pick.f));
  dlg.querySelectorAll('[data-o]').forEach(b=>{b.setAttribute('aria-pressed',b.dataset.o===pick.o);b.disabled=pick.f==='carre'||pick.f==='infini'});
  dlg.querySelectorAll('.fmt i').forEach(i=>{const f=FORMATS[i.closest('[data-f]').dataset.f],land=pick.o==='paysage'&&f.w!==f.h;i.style.aspectRatio=f.inf?'1/1':land?f.h+'/'+f.w:f.w+'/'+f.h;i.style.background='#fff';i.style.backgroundImage='none';i.style.borderColor='#1d2433';i.style.borderStyle=f.inf?'dashed':'solid'});
}
function openFmt(first){
  pick={f:S.page?.f||'A4',o:S.page?.o||'portrait'};$('keepRow').hidden=!objs.length;$('fmtCancel').hidden=!!first;syncDlg();
  try{dlg.showModal()}catch(e){dlg.setAttribute('open','')}
}
dlg.addEventListener('click',e=>{const f=e.target.closest('[data-f]'),o=e.target.closest('[data-o]');if(f){pick.f=f.dataset.f;syncDlg()}if(o&&!o.disabled){pick.o=o.dataset.o;syncDlg()}});
dlg.addEventListener('cancel',e=>{if(!S.page)e.preventDefault()});
$('fmtCancel').onclick=()=>dlg.close();
$('fmtOk').onclick=()=>{S.page={...pick};if(objs.length&&!$('keep').checked){commit();objs=[];sel.clear()}save();dlg.close();fitted=true;resize()};
$('fmtBtn').onclick=()=>openFmt(false);

let tt;
function toast(m){const t=$('toast');t.textContent=m;t.classList.add('on');clearTimeout(tt);tt=setTimeout(()=>t.classList.remove('on'),2400)}
function toastQuiet(m){const t=$('toast');t.textContent=m;t.classList.add('on');clearTimeout(tt);tt=setTimeout(()=>t.classList.remove('on'),900)}

// démarrage
if(!TOOLS.some(t=>t.t===S.tool))S.tool='segment';
if(S.rulers==null)S.rulers=true;if(S.showPoints==null)S.showPoints=true;applyRulers();
syncProps();syncInst();setTool(S.tool);
if(!S.page)openFmt(true);
}
