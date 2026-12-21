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
const FORMATS={A4:{w:794,h:1123,label:'A4'},A3:{w:1123,h:1587,label:'A3'},carre:{w:1000,h:1000,label:'Carré'}};
const COLORS=['#1d2433','#2f6fd6','#d6453d','#2f9e5b','#e8a21a'];
const SEL='#2f6fd6',BG_DEFAULT='#ffffff';
const INST0={ruler:{on:false,x:120,y:260,a:0},square:{on:false,x:160,y:640,a:0},prot:{on:false,x:420,y:520,a:0},compass:{on:false,nx:300,ny:820,px:430,py:820}};
const S={tool:'segment',color:COLORS[0],size:2,dash:false,showLen:true,showNames:true,bg:null,page:null,inst:structuredClone(INST0)};
let objs=[],past=[],future=[],sel=null,nid=1,W=794,H=1123,dpr=1,Z=1,OX=0,OY=0,VW=0,VH=0,fitted=true;
let pending=[],mouse=null,snapNow=null,drag=null,pan=null,space=false,hoverObj=null,arcSweep=0,arcLast=null;

// --- sauvegarde locale
try{
  const o=JSON.parse(localStorage.getItem('geometrie')||'null');
  if(o){const inst=o.S&&o.S.inst;Object.assign(S,o.S||{});S.inst={...structuredClone(INST0),...(inst||{})};objs=o.objs||[]}
}catch(e){}
nid=objs.reduce((m,o)=>Math.max(m,o.id+1),1);
const save=()=>{try{localStorage.setItem('geometrie',JSON.stringify({S,objs}))}catch(e){}};

// --- historique
function commit(){past.push(JSON.stringify(objs));if(past.length>150)past.shift();future=[]}
function undo(){if(!past.length)return;future.push(JSON.stringify(objs));objs=JSON.parse(past.pop());pending=[];sel=null;save();render()}
function redoF(){if(!future.length)return;past.push(JSON.stringify(objs));objs=JSON.parse(future.pop());pending=[];sel=null;save();render()}

// --- vecteurs
const sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],mul=(a,k)=>[a[0]*k,a[1]*k];
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1],cross=(a,b)=>a[0]*b[1]-a[1]*b[0],len=a=>Math.hypot(a[0],a[1]);
const norm=a=>{const l=len(a)||1;return[a[0]/l,a[1]/l]},perp=a=>[-a[1],a[0]];
const rot=(a,t)=>[a[0]*Math.cos(t)-a[1]*Math.sin(t),a[0]*Math.sin(t)+a[1]*Math.cos(t)];
const ang=a=>Math.atan2(a[1],a[0]);
const mod=(x,m)=>((x%m)+m)%m;
const fmtNum=(v,d=1)=>(+v.toFixed(d)).toString().replace('.',',');
const cm=px=>fmtNum(px/MM/10,1)+' cm';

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
    case'arcfix':return{ci:1,c:[o.cx,o.cy],r:o.r,arc:o.full?null:[o.a0,o.a1,o.ccw]};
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
  return 1e9;
}
const ANG_R=22;

// --- dépendances (pour la gomme)
const REFS=['a','b','v','c','p','q','l','o','o1','o2'];
function removeWithDeps(id){
  const gone=new Set([id]);let grew=true;
  while(grew){grew=false;for(const o of objs)if(!gone.has(o.id)&&REFS.some(k=>gone.has(o[k]))){gone.add(o.id);grew=true}}
  objs=objs.filter(o=>!gone.has(o.id));
  return gone.size;
}

// --- création d'objets
function addObj(o){
  o.id=nid++;o.color=S.color;o.size=S.size;o.dash=S.dash;
  if(POINTS.has(o.t))o.name=nextName();
  objs.push(o);compute();return o.id;
}
const tolPx=()=>10/Z; // tolérance de clic : 10 px à l'écran
function snapAt(q,opt={}){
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
    if(len(sub(q,g.N))<Math.max(T,3*MM))return{n:'compass',part:'needle'};
    if(len(sub(q,g.Pn))<Math.max(T,3*MM))return{n:'compass',part:'pencil'};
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
function strokeStyle(x,o,hl){
  x.strokeStyle=hl?SEL:o.color;x.lineWidth=hl?o.size+2/Z:o.size;
  x.setLineDash(o.dash?[6,5]:[]);
}
function drawObj(x,o,g,hl){
  if(g.ln){
    const B=W+H,t0=Math.max(g.t0,-B*2),t1=Math.min(g.t1,B*2),a=add(g.p,mul(g.d,t0)),b=add(g.p,mul(g.d,t1));
    strokeStyle(x,o,hl);x.beginPath();x.moveTo(...a);x.lineTo(...b);x.stroke();
  }else if(g.ci){
    strokeStyle(x,o,hl);x.beginPath();
    if(g.arc)x.arc(g.c[0],g.c[1],g.r,g.arc[0],g.arc[1],g.arc[2]);else x.arc(g.c[0],g.c[1],g.r,0,TAU);x.stroke();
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
function label(x,t,p,col,al='left'){
  x.save();x.setLineDash([]);x.font='13px Inter,sans-serif';x.textAlign=al;x.textBaseline='middle';
  x.lineWidth=3;x.strokeStyle='rgba(255,255,255,.85)';x.strokeText(t,p[0],p[1]);x.fillStyle=col;x.fillText(t,p[0],p[1]);x.restore();
}
function drawPoint(x,o,g,hl){
  const q=[g.x,g.y],k=4.5;
  x.setLineDash([]);x.strokeStyle=hl?SEL:o.color;x.lineWidth=hl?2.6:1.6;
  x.beginPath();x.moveTo(q[0]-k,q[1]-k);x.lineTo(q[0]+k,q[1]+k);x.moveTo(q[0]+k,q[1]-k);x.lineTo(q[0]-k,q[1]+k);x.stroke();
  if(S.showNames&&o.name){x.save();x.font='600 15px Inter,sans-serif';x.textBaseline='bottom';x.lineWidth=3;x.strokeStyle='rgba(255,255,255,.9)';x.strokeText(o.name,q[0]+6,q[1]-4);x.fillStyle=hl?SEL:o.color;x.fillText(o.name,q[0]+6,q[1]-4);x.restore()}
}
function drawFigure(x,overlay){
  for(const o of objs){const g=G.get(o.id);if(g&&!g.pt)drawObj(x,o,g,overlay&&(o.id===sel||o.id===hoverObj))}
  if(S.showLen)for(const o of objs){const g=G.get(o.id);if(g&&g.ln&&o.t==='seg'){const m=add(g.p,mul(g.d,g.t1/2)),n=perp(g.d);label(x,cm(g.t1),add(m,mul(n[1]>0?mul(n,-1):n,12)),o.color,'center')}}
  for(const o of objs){const g=G.get(o.id);if(g&&g.pt)drawPoint(x,o,g,overlay&&(o.id===sel||o.id===hoverObj))}
}
function render(){
  compute();
  c.setTransform(1,0,0,1,0,0);c.clearRect(0,0,cv.width,cv.height);view(c);
  // feuille
  c.save();c.shadowColor='rgba(20,30,60,.28)';c.shadowBlur=24*dpr;c.shadowOffsetY=8*dpr;c.fillStyle=S.bg||BG_DEFAULT;c.fillRect(0,0,W,H);c.restore();
  c.save();c.beginPath();c.rect(0,0,W,H);c.clip();c.lineCap='round';c.lineJoin='round';
  drawFigure(c,true);
  preview();
  c.restore();
  // instruments par-dessus la feuille
  if(S.inst.ruler.on)drawRuler(c);
  if(S.inst.square.on)drawSquare(c);
  if(S.inst.prot.on)drawProt(c);
  if(S.inst.compass.on)drawCompass(c);
  if(drag&&drag.trace)traceArc(c);
  // repère d'accroche
  if(snapNow&&snapNow.type!=='free'||snapNow&&snapNow.edge){c.setLineDash([]);c.strokeStyle=SEL;c.lineWidth=1.5/Z;c.beginPath();c.arc(snapNow.x,snapNow.y,7/Z,0,TAU);c.stroke()}
  $('undo').disabled=!past.length;$('redo').disabled=!future.length;
}
function traceArc(x){
  const t=drag.trace;x.save();x.strokeStyle=S.color;x.lineWidth=S.size;x.setLineDash(S.dash?[6,5]:[]);
  x.beginPath();if(Math.abs(t.sweep)>=TAU)x.arc(t.c[0],t.c[1],t.r,0,TAU);else x.arc(t.c[0],t.c[1],t.r,t.a0,t.a0+t.sweep,t.sweep<0);x.stroke();x.restore();
}

/* ============================================================
   Outils de construction
   ============================================================ */
const TOOLS=[
  {t:'move',n:'Déplacer',k:'V',h:'Déplacer : glissez un point libre pour modifier la figure. Cliquez un objet pour le sélectionner (Suppr pour l’effacer), double-cliquez un point pour le renommer.',i:'<path d="M4 2l10 7.5-5 .8-2.3 4.7z" fill="currentColor"/>'},
  {t:'hand',n:'Main',k:'H',h:'Main : glissez pour déplacer la vue. Astuce : maintenez Espace avec n’importe quel outil.',i:'<path d="M6 9V4a1.2 1.2 0 012.4 0v4M8.4 8V3a1.2 1.2 0 012.4 0v5M10.8 8V4a1.2 1.2 0 012.4 0v6c0 3-2 6-5 6-2 0-3-1-4.5-3L2 10a1.2 1.2 0 012-1.4L6 11"/>'},
  {t:'point',n:'Point',k:'P',h:'Point : cliquez pour placer un point. Il s’accroche aux intersections et aux objets.',i:'<path d="M5 5l8 8M13 5l-8 8"/>'},
  {t:'segment',n:'Segment',k:'S',h:'Segment : cliquez deux points.',i:'<path d="M3 14L15 4"/><path d="M1.5 12.5l3 3M2.5 15.5l1-1M13.5 2.5l3 3" stroke-width="1.3"/>'},
  {t:'line',n:'Droite',k:'D',h:'Droite : cliquez deux points.',i:'<path d="M1 16L17 2"/><path d="M5 10.5l2.5 2.5M10.5 5l2.5 2.5" stroke-width="1.3"/>'},
  {t:'ray',n:'Demi-droite',k:'R',h:'Demi-droite : cliquez l’origine, puis un point de la demi-droite.',i:'<path d="M3 14L17 2"/><path d="M1.5 12.5l3 3" stroke-width="1.3"/>'},
  {t:'mid',n:'Milieu',k:'M',h:'Milieu : cliquez un segment, ou deux points.',i:'<path d="M2 13L16 5"/><path d="M7 7l4 4M11 7l-4 4" stroke-width="1.3"/>'},
  {t:'perp',n:'Perpendiculaire (équerre)',k:'E',h:'Perpendiculaire : cliquez une droite (ou un segment), puis le point par lequel elle passe.',i:'<path d="M2 15h14M7 15V2"/><path d="M7 11h4v4" stroke-width="1.2"/>'},
  {t:'par',n:'Parallèle',k:'L',h:'Parallèle : cliquez une droite (ou un segment), puis le point par lequel elle passe.',i:'<path d="M2 12L12 2M6 16L16 6"/>'},
  {t:'medi',n:'Médiatrice',k:'Maj+M',h:'Médiatrice : cliquez un segment, ou deux points.',i:'<path d="M2 12h14"/><path d="M9 2v14" stroke-dasharray="2 2"/><path d="M5 10.5v3M13 10.5v3" stroke-width="1.2"/>'},
  {t:'bis',n:'Bissectrice',k:'B',h:'Bissectrice : cliquez un point du premier côté, le sommet, puis un point du second côté.',i:'<path d="M2 15h15M2 15L12 3"/><path d="M2 15l14-6" stroke-dasharray="2 2"/>'},
  {t:'circle',n:'Cercle (compas)',k:'C',h:'Cercle : cliquez le centre, puis un point du cercle. Le rayon s’affiche pendant le tracé.',i:'<circle cx="9" cy="9" r="6.5"/><circle cx="9" cy="9" r="1" fill="currentColor"/>'},
  {t:'report',n:'Report de longueur (compas)',k:'K',h:'Report de longueur : cliquez un segment (ou deux points) pour prendre l’écartement, puis le centre du cercle.',i:'<circle cx="11" cy="10" r="5.5"/><path d="M1.5 3h6" /><path d="M1.5 1.8v2.4M7.5 1.8v2.4" stroke-width="1.2"/>'},
  {t:'arc',n:'Arc de cercle',k:'A',h:'Arc : cliquez le centre, le point de départ, puis tournez jusqu’au point d’arrivée.',i:'<path d="M3 14A9 9 0 0 1 14 4"/><circle cx="14" cy="14" r="1" fill="currentColor"/>'},
  {t:'angle',n:'Mesurer un angle (rapporteur)',k:'G',h:'Mesurer un angle : cliquez un point du premier côté, le sommet, puis un point du second côté.',i:'<path d="M2 15h14M2 15L11 3"/><path d="M8 15A6 6 0 0 0 5.6 10.2"/>'},
  {t:'angleval',n:'Angle de mesure donnée',k:'T',h:'Angle donné : cliquez un point du premier côté, puis le sommet, et entrez la mesure.',i:'<path d="M2 15h14M2 15L11 3"/><text x="10" y="13" font-size="7" fill="currentColor" stroke="none">°</text>'},
  {t:'erase',n:'Gomme',k:'Maj+E',h:'Gomme : cliquez un objet pour l’effacer (avec ce qui en dépend).',i:'<path d="M7 15l-4-4 7-7 5 5-6 6H7zM16 15H9"/>'}
];
const INSTS=[
  {n:'ruler',t:'Règle graduée',i:'<rect x="1.5" y="6" width="15" height="6" rx="1"/><path d="M4 6v2M6.5 6v3M9 6v2M11.5 6v3M14 6v2" stroke-width="1.1"/>'},
  {n:'square',t:'Équerre',i:'<path d="M3 15V3l12 12z"/><path d="M3 12h3v3" stroke-width="1.1"/>'},
  {n:'prot',t:'Rapporteur',i:'<path d="M1.5 13a7.5 7.5 0 0115 0z"/><path d="M9 13l3.5-5" stroke-width="1.1"/>'},
  {n:'compass',t:'Compas',i:'<path d="M9 2v3M9 5L4 16M9 5l5 11"/><circle cx="9" cy="5" r="1.4" fill="currentColor"/>'}
];
const svg=d=>`<svg viewBox="0 0 18 18" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round">${d}</svg>`;
$('toolGrid').innerHTML=TOOLS.map(t=>`<button data-t="${t.t}" title="${t.n} (${t.k})" aria-label="${t.n}">${svg(t.i)}</button>`).join('');
$('instGrid').innerHTML=INSTS.map(t=>`<button class="inst" data-i="${t.n}" title="${t.t} : afficher ou ranger" aria-label="${t.t}">${svg(t.i)}</button>`).join('');
const toolBtns=[...document.querySelectorAll('#toolGrid [data-t]')];
function setTool(t){
  closePop();pending=[];S.tool=t;cv.dataset.t=t;sel=null;hoverObj=null;
  toolBtns.forEach(b=>b.setAttribute('aria-pressed',b.dataset.t===t));
  $('hint').textContent=(TOOLS.find(x=>x.t===t)||{}).h||'';save();render();
}
$('toolGrid').addEventListener('click',e=>{const b=e.target.closest('[data-t]');if(b)setTool(b.dataset.t)});
function syncInst(){document.querySelectorAll('#instGrid [data-i]').forEach(b=>b.setAttribute('aria-pressed',!!S.inst[b.dataset.i].on))}
$('instGrid').addEventListener('click',e=>{
  const b=e.target.closest('[data-i]');if(!b)return;const it=S.inst[b.dataset.i];
  it.on=!it.on;
  if(it.on){ // chaque instrument apparaît à sa place dans la partie visible de la feuille
    const x0=Math.max(0,-OX/Z),y0=Math.max(0,-OY/Z),x1=Math.min(W,(VW-OX)/Z),y1=Math.min(H,(VH-OY)/Z);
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
  if(['segment','line','ray'].includes(t)&&pp.length===1){ghostLine(pp[0],q,t==='segment'?'seg':t);if(t==='segment'){c.restore();label(c,cm(len(sub(q,pp[0]))),add(mul(add(pp[0],q),.5),[0,-14/Z]),SEL,'center');return}}
  if((t==='mid'||t==='medi')&&pp.length===1){ghostLine(pp[0],q,'seg');if(t==='medi'){const m=mul(add(pp[0],q),.5);ghostLine(m,add(m,perp(sub(q,pp[0]))),'line')}}
  if((t==='perp'||t==='par')&&pending.length===1){const l=L(pending[0]);if(l)drawObj(c,{color:SEL,size:1.2/Z,dash:true},{ln:1,p:q,d:t==='perp'?perp(l.d):l.d,t0:-Infinity,t1:Infinity},false)}
  if(t==='bis'&&pp.length>=1){ghostLine(pp.length===2?pp[1]:pp[0],pp.length===2?pp[0]:q,'ray');if(pp.length===2)ghostLine(pp[1],q,'ray')}
  if(t==='circle'&&pp.length===1){const r=len(sub(q,pp[0]));c.beginPath();c.arc(pp[0][0],pp[0][1],r,0,TAU);c.stroke();c.restore();label(c,'r = '+cm(r),add(pp[0],[0,-r-12/Z]),SEL,'center');return}
  if(t==='report'){
    const r=reportR();
    if(r!=null){c.beginPath();c.arc(q[0],q[1],r,0,TAU);c.stroke();c.restore();label(c,'r = '+cm(r),add(q,[0,-r-12/Z]),SEL,'center');return}
    if(pp.length===1)ghostLine(pp[0],q,'seg');
  }
  if(t==='arc'&&pp.length>=1){
    const ce=pp[0];
    if(pp.length===1)ghostLine(ce,q,'seg');
    else{const r=len(sub(pp[1],ce)),a0=ang(sub(pp[1],ce)),a1=ang(sub(q,ce));c.beginPath();c.arc(ce[0],ce[1],r,a0,a1,arcSweep<0);c.stroke()}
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
  const t=S.tool,s=snapAt(q);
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
    case'angleval':{
      const id=takePoint();if(pending.includes(id))break;pending.push(id);
      if(pending.length===2)askAngle();break}
    case'erase':{
      const pt=s.type==='pt'?s.id:null,h=pt?null:hitObj(q);const id=pt||(h&&h.o.id);
      if(id!=null){commit();const n=removeWithDeps(id);if(n>1)toast(n-1+' objet'+(n>2?'s':'')+' dépendant'+(n>2?'s':'')+' effacé'+(n>2?'s':'')+' aussi');save()}break}
  }
  render();
}

// --- petite fenêtre (renommer un point, mesure d'angle)
const pop=$('pop');
function closePop(){pop.hidden=true;pop.innerHTML=''}
function placePop(p){const x=p[0]*Z+OX,y=p[1]*Z+OY;pop.style.left=Math.max(4,Math.min(VW-260,x+12))+'px';pop.style.top=Math.max(4,Math.min(VH-60,y+12))+'px'}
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
   Pointeur
   ============================================================ */
const pos=e=>{const b=cv.getBoundingClientRect();return[(e.clientX-b.left-OX)/Z,(e.clientY-b.top-OY)/Z]};
const draggable=o=>o&&(o.t==='pt'||o.t==='on');
function passThrough(q){ // un clic près d'un bord d'instrument ou d'un point va à l'outil, pas à l'instrument
  if(S.tool==='move'||S.tool==='hand')return false;
  const s=snapAt(q);return s.type==='pt'||s.type==='int'||!!s.edge;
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
    const s=snapAt(q,{pointsOnly:true});
    if(s.type==='pt'){const o=objs.find(x=>x.id===s.id);sel=s.id;if(draggable(o)){drag={mode:'pt',o,done:false}}render();return}
    const h=hitObj(q);sel=h?h.o.id:null;
    if(!h){pan={x:e.clientX,y:e.clientY};cv.dataset.pan='1'}
    render();return;
  }
  if(S.tool==='angleval'&&!pop.hidden)return;
  toolClick(q,e);
});
cv.addEventListener('dblclick',e=>{
  if(S.tool!=='move')return;const s=snapAt(pos(e),{pointsOnly:true});if(s.type==='pt')askName(s.id);
});
cv.addEventListener('pointermove',e=>{
  if(pan){panBy(e.clientX-pan.x,e.clientY-pan.y);pan={x:e.clientX,y:e.clientY};return}
  const q=pos(e);mouse=q;
  if(drag){moveDrag(q,e);render();return}
  const ih=instHit(q);
  cv.dataset.over=ih?(ih.part==='body'?(passThrough(q)?'':'inst'):ih.part==='rot'||ih.part==='knob'?'rot':'tip'):'';
  const pick=['perp','par'].includes(S.tool)&&!pending.length||S.tool==='erase'||S.tool==='move'||((S.tool==='mid'||S.tool==='medi'||S.tool==='report')&&!pending.length);
  snapNow=['move','hand'].includes(S.tool)?null:(['perp','par'].includes(S.tool)&&!pending.length?null:snapAt(q));
  if(pick){const s=snapAt(q,{pointsOnly:true});const h=s.type==='pt'?null:hitObj(q,S.tool==='perp'||S.tool==='par'?(o,g)=>!!g.ln:S.tool==='erase'||S.tool==='move'?()=>true:(o,g)=>g.ln&&o.t==='seg');hoverObj=s.type==='pt'&&(S.tool==='erase'||S.tool==='move')?s.id:h?h.o.id:null;if(hoverObj!=null&&S.tool!=='erase'&&S.tool!=='move')snapNow=null}
  else if(!(['perp','par'].includes(S.tool)&&pending.length))hoverObj=null;
  if(S.tool==='arc'&&pending.length===2){const ce=P(pending[0]);if(ce){const a=ang(sub(q,ce));let d=a-arcLast;d=mod(d+Math.PI,TAU)-Math.PI;arcSweep+=d;arcLast=a}}
  render();
});
cv.addEventListener('pointerleave',()=>{if(!drag&&!pan){mouse=null;snapNow=null;render()}});
function endPointer(){
  if(pan){pan=null;delete cv.dataset.pan;return}
  if(drag){
    if(drag.trace){const t=drag.trace;if(Math.abs(t.sweep)>.02){commit();const full=Math.abs(t.sweep)>=TAU-1e-3;objs.push({id:nid++,t:'arcfix',cx:t.c[0],cy:t.c[1],r:t.r,a0:t.a0,a1:t.a0+t.sweep,ccw:t.sweep<0,full,color:S.color,size:S.size,dash:S.dash})}}
    if(drag.mode==='inst'&&drag.n==='prot'&&drag.part==='body'){ // le centre du rapporteur s'accroche à un point proche
      const p=S.inst.prot,s=snapAt([p.x,p.y],{pointsOnly:true});if(s.type!=='free'&&len(sub([s.x,s.y],[p.x,p.y]))<14/Z){p.x=s.x;p.y=s.y}
    }
    if(drag.mode==='inst'&&drag.n==='ruler'&&drag.part==='body'){const r=S.inst.ruler,s=snapAt([r.x,r.y],{pointsOnly:true});if(s.type!=='free'&&len(sub([s.x,s.y],[r.x,r.y]))<14/Z){r.x=s.x;r.y=s.y}}
    if(drag.mode==='inst'&&drag.n==='square'&&drag.part==='body'){const r=S.inst.square,s=snapAt([r.x,r.y],{pointsOnly:true});if(s.type!=='free'&&len(sub([s.x,s.y],[r.x,r.y]))<14/Z){r.x=s.x;r.y=s.y}}
    drag=null;save();render();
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
function moveDrag(q,e){
  if(drag.mode==='pt'){
    const o=drag.o;if(!drag.done){commit();drag.done=true}
    if(o.t==='pt'){o.x=Math.max(0,Math.min(W,q[0]));o.y=Math.max(0,Math.min(H,q[1]))}
    else{const b=G.get(o.o);if(b&&b.ln)o.k=Math.max(b.t0,Math.min(b.t1,dot(sub(q,b.p),b.d)));else if(b&&b.ci)o.k=ang(sub(q,b.c))}
    return;
  }
  const I=S.inst[drag.n];
  if(drag.n==='compass'){
    if(drag.part==='knob'){
      const t=drag.trace,a=ang(sub(q,t.c));let d=mod(a-t.last+Math.PI,TAU)-Math.PI;t.sweep=Math.max(-TAU,Math.min(TAU,t.sweep+d));t.last=a;
      const p=add(t.c,[t.r*Math.cos(t.a0+t.sweep),t.r*Math.sin(t.a0+t.sweep)]);I.px=p[0];I.py=p[1];return;
    }
    if(drag.part==='body'){const d=sub(q,drag.start);I.nx=drag.orig.nx+d[0];I.ny=drag.orig.ny+d[1];I.px=drag.orig.px+d[0];I.py=drag.orig.py+d[1];return}
    // pointe ou mine : s'accroche aux points ; écartement limité par les branches
    const s=snapAt(q,{pointsOnly:true});let p=s.type!=='free'?[s.x,s.y]:q;snapNow=s.type!=='free'?s:null;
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
const fmtLabel=()=>{const f=FORMATS[S.page?.f]||FORMATS.A4;return f.label+(f.w===f.h?'':' · '+(S.page?.o==='paysage'?'paysage':'portrait'))};
const ZMIN=.05,ZMAX=8,M=16;
const fitZ=()=>Math.max(ZMIN,Math.min((VW-2*M)/W,(VH-2*M)/H));
function redraw(){$('zoomVal').textContent=Math.round(Z*100)+' %';render()}
function fit(){Z=fitZ();OX=(VW-W*Z)/2;OY=(VH-H*Z)/2;fitted=true;redraw()}
function clampView(){const ax=(o,size,vp)=>size<=vp-2*M?(vp-size)/2:Math.min(M,Math.max(vp-M-size,o));OX=ax(OX,W*Z,VW);OY=ax(OY,H*Z,VH)}
function zoomAt(nz,sx=VW/2,sy=VH/2){nz=Math.max(Math.min(ZMIN,fitZ()),Math.min(ZMAX,nz));OX=sx-(sx-OX)*nz/Z;OY=sy-(sy-OY)*nz/Z;Z=nz;fitted=false;clampView();closePop();redraw()}
function panBy(dx,dy){OX+=dx;OY+=dy;fitted=false;clampView();closePop();redraw()}
const STEPS=[.1,.15,.25,.33,.5,.67,.75,1,1.25,1.5,2,3,4,6,8];
const stepZoom=dir=>zoomAt(dir>0?(STEPS.find(z=>z>Z+1e-3)||ZMAX):([...STEPS].reverse().find(z=>z<Z-1e-3)||ZMIN));
$('zoomIn').onclick=()=>stepZoom(1);$('zoomOut').onclick=()=>stepZoom(-1);$('zoomVal').onclick=()=>zoomAt(1);$('zoomFit').onclick=()=>fit();
cv.addEventListener('wheel',e=>{
  e.preventDefault();const b=cv.getBoundingClientRect(),sx=e.clientX-b.left,sy=e.clientY-b.top;
  if(e.ctrlKey||e.metaKey)zoomAt(Z*Math.exp(-e.deltaY*(e.deltaMode?0.05:0.002)),sx,sy);
  else panBy(-(e.shiftKey?e.deltaY:e.deltaX),-(e.shiftKey?0:e.deltaY));
},{passive:false});
function resize(){
  dpr=window.devicePixelRatio||1;[W,H]=pageSize();VW=sheet.clientWidth;VH=sheet.clientHeight;
  cv.width=Math.round(VW*dpr);cv.height=Math.round(VH*dpr);$('fmtBtn').textContent=fmtLabel();
  if(fitted)fit();else{clampView();redraw()}
}
const ro=new ResizeObserver(resize);ro.observe(sheet);

/* ============================================================
   Clavier, réglages, format, copie
   ============================================================ */
const KEYS={v:'move',h:'hand',p:'point',s:'segment',d:'line',r:'ray',m:'mid',e:'perp',l:'par',b:'bis',c:'circle',k:'report',a:'arc',g:'angle',t:'angleval'};
document.addEventListener('keydown',e=>{
  if(e.target.closest('input,select,textarea,dialog'))return;
  const k=e.key.toLowerCase(),mod=e.ctrlKey||e.metaKey;
  if(mod){
    if(k==='+'||k==='='){e.preventDefault();stepZoom(1)}else if(k==='-'){e.preventDefault();stepZoom(-1)}
    else if(k==='0'){e.preventDefault();fit()}else if(k==='1'){e.preventDefault();zoomAt(1)}
    else if(k==='z'&&!e.shiftKey){e.preventDefault();undo()}else if(k==='y'||(k==='z'&&e.shiftKey)){e.preventDefault();redoF()}
    return;
  }
  if(e.key===' '){e.preventDefault();if(!space){space=true;cv.dataset.space='1'}return}
  if(e.key==='Escape'){pending=[];sel=null;closePop();render();return}
  if((e.key==='Delete'||e.key==='Backspace')&&sel!=null){e.preventDefault();commit();removeWithDeps(sel);sel=null;save();render();return}
  if(e.shiftKey&&k==='e'){setTool('erase');return}
  if(e.shiftKey&&k==='m'){setTool('medi');return}
  if(!e.shiftKey&&!e.altKey&&KEYS[k])setTool(KEYS[k]);
});
document.addEventListener('keyup',e=>{if(e.key===' '){space=false;delete cv.dataset.space}});

const pal=$('pal');
pal.innerHTML=COLORS.map(x=>`<button class="sw" data-c="${x}" style="background:${x}" aria-label="Couleur ${x}"></button>`).join('');
function syncProps(){
  pal.querySelectorAll('.sw').forEach(b=>b.setAttribute('aria-pressed',b.dataset.c===S.color));
  $('size').value=S.size;$('sizeVal').textContent=S.size+' px';
  $('dash').querySelectorAll('button').forEach(b=>b.setAttribute('aria-pressed',(b.dataset.v==='1')===S.dash));
  $('showLen').checked=S.showLen;$('showNames').checked=S.showNames;$('bgCol').value=S.bg||BG_DEFAULT;
}
function styleSel(prop,v){ // avec l'outil Déplacer, le style s'applique à l'objet sélectionné
  if(S.tool!=='move'||sel==null)return;const o=objs.find(x=>x.id===sel);if(!o)return;commit();o[prop]=v;
}
pal.onclick=e=>{const b=e.target.closest('.sw');if(!b)return;S.color=b.dataset.c;styleSel('color',S.color);syncProps();save();render()};
$('custom').onchange=e=>{S.color=e.target.value;styleSel('color',S.color);syncProps();save();render()};
$('size').oninput=e=>{S.size=+e.target.value;$('sizeVal').textContent=S.size+' px';save();render()};
$('size').onchange=()=>{styleSel('size',S.size);save();render()};
$('dash').onclick=e=>{const b=e.target.closest('button');if(!b)return;S.dash=b.dataset.v==='1';styleSel('dash',S.dash);syncProps();save();render()};
$('showLen').onchange=e=>{S.showLen=e.target.checked;save();render()};
$('showNames').onchange=e=>{S.showNames=e.target.checked;save();render()};
$('bgCol').oninput=e=>{S.bg=e.target.value;save();render()};
$('undo').onclick=undo;$('redo').onclick=redoF;
$('clear').onclick=()=>{if(!objs.length)return;commit();objs=[];pending=[];sel=null;save();render();toast('Feuille effacée — Ctrl+Z pour annuler')};

$('copy').onclick=async()=>{
  try{
    const k=2,cc=document.createElement('canvas');cc.width=W*k;cc.height=H*k;
    const x=cc.getContext('2d');x.scale(k,k);x.fillStyle=S.bg||BG_DEFAULT;x.fillRect(0,0,W,H);x.lineCap='round';x.lineJoin='round';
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
  dlg.querySelectorAll('[data-o]').forEach(b=>{b.setAttribute('aria-pressed',b.dataset.o===pick.o);b.disabled=pick.f==='carre'});
  dlg.querySelectorAll('.fmt i').forEach(i=>{const f=FORMATS[i.closest('[data-f]').dataset.f],land=pick.o==='paysage'&&f.w!==f.h;i.style.aspectRatio=land?f.h+'/'+f.w:f.w+'/'+f.h;i.style.background='#fff';i.style.backgroundImage='none';i.style.borderColor='#1d2433'});
}
function openFmt(first){
  pick={f:S.page?.f||'A4',o:S.page?.o||'portrait'};$('keepRow').hidden=!objs.length;$('fmtCancel').hidden=!!first;syncDlg();
  try{dlg.showModal()}catch(e){dlg.setAttribute('open','')}
}
dlg.addEventListener('click',e=>{const f=e.target.closest('[data-f]'),o=e.target.closest('[data-o]');if(f){pick.f=f.dataset.f;syncDlg()}if(o&&!o.disabled){pick.o=o.dataset.o;syncDlg()}});
dlg.addEventListener('cancel',e=>{if(!S.page)e.preventDefault()});
$('fmtCancel').onclick=()=>dlg.close();
$('fmtOk').onclick=()=>{S.page={...pick};if(objs.length&&!$('keep').checked){commit();objs=[];sel=null}save();dlg.close();fitted=true;resize()};
$('fmtBtn').onclick=()=>openFmt(false);

let tt;
function toast(m){const t=$('toast');t.textContent=m;t.classList.add('on');clearTimeout(tt);tt=setTimeout(()=>t.classList.remove('on'),2400)}
function toastQuiet(m){const t=$('toast');t.textContent=m;t.classList.add('on');clearTimeout(tt);tt=setTimeout(()=>t.classList.remove('on'),900)}

// démarrage
if(!TOOLS.some(t=>t.t===S.tool))S.tool='segment';
syncProps();syncInst();setTool(S.tool);
if(!S.page)openFmt(true);
}
