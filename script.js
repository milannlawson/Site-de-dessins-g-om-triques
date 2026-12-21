{
const $=id=>document.getElementById(id);
const sheet=$('sheet'),gc=$('grid'),dc=$('draw'),oc=$('over');
const G=gc.getContext('2d'),d=dc.getContext('2d'),o=oc.getContext('2d');
const wrap=$('wrap');
// formats de toile en px (96 ppp) : largeur × hauteur en portrait
const FORMATS={A4:{w:794,h:1123,label:'A4',mm:'210 × 297 mm'},A3:{w:1123,h:1587,label:'A3',mm:'297 × 420 mm'},carre:{w:1000,h:1000,label:'Carré',mm:'1000 × 1000 px'}};
// vue : Z = zoom (1 = taille réelle), OX/OY = position de la toile dans la fenêtre (px écran)
let Z=1,OX=0,OY=0,VW=0,VH=0,fitted=true;
const view=(c,K=dpr)=>c.setTransform(K*Z,0,0,K*Z,K*OX,K*OY);
const clearAll=c=>{c.setTransform(1,0,0,1,0,0);c.clearRect(0,0,c.canvas.width,c.canvas.height)};
const COLORS=['#1d2433','#2f6fd6','#d6453d','#2f9e5b','#e8a21a'];
const SEL='#2f6fd6'; // couleur des repères de sélection

// bg / gridColor à null = couleurs de base (BG_DEFAULT, GRID_DEFAULT)
const S={type:'square',style:'lines',cell:24,tool:'line',snap:true,color:COLORS[0],size:3,bg:null,gridColor:null,gridAlpha:100};

/* Modèle : chaque élément est un objet
   {id, kind:'path'|'free'|'erase', pts:[[x,y]...] en unités de case, closed, color, size}
   ou une zone de peinture {id, kind:'paint', polys:[[[x,y]...]...], fill}, toujours sous les traits
   Les coordonnées sont exprimées en cases : changer la taille de la grille redimensionne tout le dessin. */
let items=[],past=[],future=[],sel=new Set(),nid=1,W=794,H=1123,dpr=1;
let drag=null,cur=null,poly=null,hover=null,clip=null;

// --- sauvegarde locale (avec reprise des dessins des versions précédentes)
try{
  const o=JSON.parse(localStorage.getItem('quadrillage')||'null');
  if(o){
    Object.assign(S,o.S||{});
    if(o.items)items=o.items;
    else if(o.strokes)items=o.strokes.map(st=>{const k=st.cell||S.cell;return{kind:st.erase?'erase':st.line?'path':'free',pts:st.pts.map(([x,y])=>[x/k,y/k]),closed:false,color:st.color,size:st.size,fill:null}});
  }
}catch(e){}
for(const it of items)it.id=nid++;
const save=()=>{try{localStorage.setItem('quadrillage',JSON.stringify({S,items}))}catch(e){}};

// --- historique (instantanés)
function commit(){past.push(JSON.stringify(items));if(past.length>150)past.shift();future=[]}
function undo(){if(!past.length)return;future.push(JSON.stringify(items));items=JSON.parse(past.pop());after()}
function redoF(){if(!future.length)return;past.push(JSON.stringify(items));items=JSON.parse(future.pop());after()}
function after(){const ids=new Set(items.map(i=>i.id));for(const i of[...sel])if(!ids.has(i))sel.delete(i);nid=Math.max(nid,...items.map(i=>i.id+1));save();render()}

// --- géométrie
const C30=Math.cos(Math.PI/6),T30=Math.tan(Math.PI/6);
const px=([x,y])=>[x*S.cell,y*S.cell];
const un=([x,y])=>[x/S.cell,y/S.cell];
function node([x,y]){ // nœud de grille le plus proche, en unités de case
  if(S.type==='square')return[Math.round(x),Math.round(y)];
  let best=null,bd=1e9;
  for(const i of[Math.floor(x/C30),Math.ceil(x/C30)]){
    const off=(((i%2)+2)%2)/2,j=Math.round(y-off),p=[i*C30,j+off],dd=(p[0]-x)**2+(p[1]-y)**2;
    if(dd<bd){bd=dd;best=p}
  }
  return best;
}
const snapU=u=>S.snap?node(u):u;
function segDist(p,a,b){
  const dx=b[0]-a[0],dy=b[1]-a[1],l=dx*dx+dy*dy;
  let t=l?((p[0]-a[0])*dx+(p[1]-a[1])*dy)/l:0;t=Math.max(0,Math.min(1,t));
  const q=[a[0]+t*dx,a[1]+t*dy];return{d:Math.hypot(p[0]-q[0],p[1]-q[1]),t,q};
}
const segs=it=>{const n=it.pts.length,r=[];for(let i=0;i<n-1;i++)r.push(i);if(it.closed&&n>2)r.push(n-1);return r};
const pt=(it,i)=>it.pts[i%it.pts.length];
const allPts=it=>it.polys?it.polys.flat():it.pts;
function mapItem(it,f){ // applique f à tous les points d'un élément (trait ou zone de peinture)
  return it.polys?{polys:it.polys.map(r=>r.map(f))}:{pts:it.pts.map(f)};
}
const shift=(it,du)=>mapItem(it,([x,y])=>[x+du[0],y+du[1]]);
function bbox(list){
  let a=[1e9,1e9],b=[-1e9,-1e9];
  for(const it of list)for(const p of allPts(it)){const q=px(p);a=[Math.min(a[0],q[0]),Math.min(a[1],q[1])];b=[Math.max(b[0],q[0]),Math.max(b[1],q[1])]}
  return[a,b];
}

// --- tracé
function path2d(it){
  if(it.polys){const P=new Path2D();for(const r of it.polys){r.forEach((q,i)=>{const[x,y]=px(q);i?P.lineTo(x,y):P.moveTo(x,y)});P.closePath()}return P}
  const p=it.pts.map(px),P=new Path2D();
  if(p.length===1){P.arc(p[0][0],p[0][1],Math.max(.5,it.size/2),0,7);return P}
  P.moveTo(...p[0]);
  if(it.kind==='free'&&p.length>2){
    for(let i=1;i<p.length-1;i++)P.quadraticCurveTo(p[i][0],p[i][1],(p[i][0]+p[i+1][0])/2,(p[i][1]+p[i+1][1])/2);
    P.lineTo(...p.at(-1));
  }else for(let i=1;i<p.length;i++)P.lineTo(...p[i]);
  if(it.closed)P.closePath();
  return P;
}
function drawItem(ctx,it){
  const P=path2d(it);ctx.save();
  if(it.kind==='paint'){ctx.fillStyle=it.fill;ctx.fill(P,'evenodd');ctx.restore();return}
  if(it.kind==='shape'){ // forme issue du Pathfinder : remplissage pair-impair (trous) et contour
    if(it.fill){ctx.fillStyle=it.fill;ctx.fill(P,'evenodd')}
    if(it.color){ctx.strokeStyle=it.color;ctx.lineWidth=it.size;ctx.lineCap='round';ctx.lineJoin='round';ctx.stroke(P)}
    ctx.restore();return}
  if(it.kind==='erase')ctx.globalCompositeOperation='destination-out';
  if(it.pts.length===1){ctx.fillStyle=it.color;ctx.fill(P)}
  else{
    if(it.closed&&it.fill){ctx.fillStyle=it.fill;ctx.fill(P)}
    ctx.strokeStyle=it.color;ctx.lineWidth=it.size;ctx.lineCap='round';ctx.lineJoin='round';ctx.stroke(P);
  }
  ctx.restore();
}
function hit(p){ // élément sous le pointeur : les traits d'abord, puis les zones de peinture
  for(let k=items.length-1;k>=0;k--){
    const it=items[k];if(it.kind==='erase'||it.kind==='paint')continue;
    const tol=Math.max(7/Z,it.size/2+4/Z);
    if(it.kind==='shape'){ // contour, ou intérieur si la forme est remplie
      for(const r of it.polys)for(let i=0;i<r.length;i++)if(segDist(p,px(r[i]),px(r[(i+1)%r.length])).d<=tol)return{it};
      if(it.fill){view(o);const K=dpr*Z;if(o.isPointInPath(path2d(it),p[0]*K+dpr*OX,p[1]*K+dpr*OY,'evenodd'))return{it}}
      continue;
    }
    if(it.pts.length===1){if(Math.hypot(...px(it.pts[0]).map((v,i)=>v-p[i]))<=tol)return{it};continue}
    let best=null;
    for(const i of segs(it)){const r=segDist(p,px(pt(it,i)),px(pt(it,i+1)));if(r.d<=tol&&(!best||r.d<best.d))best={...r,i}}
    if(best)return{it,...best,edge:true};
  }
  return paintAt(p)[0]||null;
}
function paintAt(p){ // zones de peinture qui contiennent le point, du dessus vers le dessous
  view(o);const K=dpr*Z;
  return items.filter(it=>it.kind==='paint'&&o.isPointInPath(path2d(it),p[0]*K+dpr*OX,p[1]*K+dpr*OY,'evenodd')).reverse().map(it=>({it,inside:true}));
}
function anchorAt(p,list){ // point d'ancrage proche (sélection directe)
  let best=null;
  for(const it of list)if(!it.polys)it.pts.forEach((q,idx)=>{const dd=Math.hypot(px(q)[0]-p[0],px(q)[1]-p[1]);if(dd<=10/Z&&(!best||dd<best.d))best={it,idx,d:dd}});
  return best;
}

// --- grille
const probe=document.createElement('i');probe.style.display='none';document.body.appendChild(probe);
function cssVar(n){probe.style.color=`var(${n})`;return getComputedStyle(probe).color}
const toHex=rgb=>rgb.startsWith('#')?rgb:'#'+(rgb.match(/\d+/g)||[0,0,0]).slice(0,3).map(n=>(+n).toString(16).padStart(2,'0')).join('');
const BG_DEFAULT='#fffad8',GRID_DEFAULT='#0cc0b4';
const bgColor=()=>S.bg||BG_DEFAULT;
const gridColor=()=>S.gridColor||GRID_DEFAULT;
function applySheet(){
  $('bgCol').value=toHex(bgColor());$('gridCol').value=toHex(gridColor());
  $('gridAlpha').value=S.gridAlpha;$('alphaVal').textContent=S.gridAlpha+' %';
}
function drawGrid(g=G,K){ // g : contexte cible (écran, ou image copiée avec l'échelle K)
  if(g===G){
    applySheet();clearAll(g);view(g);
    g.save();g.shadowColor='rgba(20,30,60,.28)';g.shadowBlur=24*dpr;g.shadowOffsetY=8*dpr;g.fillStyle=bgColor();g.fillRect(0,0,W,H);g.restore();
  }else{g.setTransform(K,0,0,K,0,0);g.fillStyle=bgColor();g.fillRect(0,0,W,H)}
  g.save();g.beginPath();g.rect(0,0,W,H);g.clip();
  const s=S.cell,col=gridColor(),r=Math.max(1.1,s/16);
  g.globalAlpha=S.gridAlpha/100;g.strokeStyle=col;g.fillStyle=col;g.lineWidth=g===G?1/Z:1; // 1 px à l'écran, quel que soit le zoomg.beginPath();
  if(S.type==='square'){
    if(S.style==='lines'){
      for(let x=0;x<=W;x+=s){g.moveTo(Math.round(x)+.5,0);g.lineTo(Math.round(x)+.5,H)}
      for(let y=0;y<=H;y+=s){g.moveTo(0,Math.round(y)+.5);g.lineTo(W,Math.round(y)+.5)}
      g.stroke();
    }else{for(let x=0;x<=W+s;x+=s)for(let y=0;y<=H+s;y+=s){g.moveTo(x+r,y);g.arc(x,y,r,0,7)}g.fill()}
  }else{
    const w=s*C30;
    if(S.style==='lines'){
      for(let i=0;i*w<=W;i++){const x=Math.round(i*w)+.5;g.moveTo(x,0);g.lineTo(x,H)}
      const span=W*T30;
      for(let c=-Math.ceil(span/s)*s;c<=H;c+=s){g.moveTo(0,c);g.lineTo(W,c+span)}
      for(let c=0;c<=H+span+s;c+=s){g.moveTo(0,c);g.lineTo(W,c-span)}
      g.stroke();
    }else{for(let i=0;i*w<=W+w;i++){const off=(i%2)*s/2;for(let y=off-s;y<=H+s;y+=s){g.moveTo(i*w+r,y);g.arc(i*w,y,r,0,7)}}g.fill()}
  }
  g.restore();g.globalAlpha=1;
}

// --- rendu du dessin et des repères
function render(){
  clearAll(d);view(d);
  d.save();d.beginPath();d.rect(0,0,W,H);d.clip(); // le dessin ne déborde pas de la toile
  if(S.outline){ // mode Contours (Ctrl+Y) : uniquement les tracés, en 1 px, sans remplissage
    d.strokeStyle='#1d2433';d.lineWidth=1/Z;d.lineJoin='round';
    for(const it of items)if(it.kind!=='erase'&&(it.polys||it.pts.length>1))d.stroke(path2d(it));
  }else{
    for(const it of items)if(it.kind==='paint')drawItem(d,it);
    for(const it of items)if(it.kind!=='paint')drawItem(d,it);
  }
  if(cur)drawItem(d,cur);
  if(poly)drawItem(d,{...poly,kind:'path'});
  d.restore();
  overlay();
  $('undo').disabled=!past.length;$('redo').disabled=!future.length;
  $('dup').disabled=$('del').disabled=!sel.size;

}
function overlay(){
  clearAll(o);view(o);
  const q=1/Z; // tailles des repères constantes à l'écran
  o.lineWidth=q;o.strokeStyle=SEL;o.fillStyle='#fff';
  const chosen=items.filter(i=>sel.has(i.id));
  const showAnchors=S.tool==='direct'||S.tool==='select';
  for(const it of chosen){
    o.stroke(path2d(it));
    if(it.polys)continue;
    if(showAnchors&&(S.tool==='direct'||it.pts.length<=12))for(const a of it.pts){const[x,y]=px(a);o.fillRect(x-3*q,y-3*q,6*q,6*q);o.strokeRect(x-3*q,y-3*q,6*q,6*q)}
  }
  if(chosen.length&&S.tool==='select'){
    const[a,b]=bbox(chosen);o.setLineDash([4*q,3*q]);o.strokeRect(a[0]-6*q,a[1]-6*q,b[0]-a[0]+12*q,b[1]-a[1]+12*q);o.setLineDash([]);
  }
  if(hover&&!sel.has(hover.it.id)&&['select','direct','scissors','pipette','fill','erase'].includes(S.tool)){
    o.globalAlpha=.6;o.lineWidth=2*q;o.stroke(path2d(hover.it));o.globalAlpha=1;o.lineWidth=q;
  }
  if(S.tool==='scissors'&&hover&&hover.cut){const[x,y]=px(hover.cut);o.fillStyle=SEL;o.beginPath();o.arc(x,y,5*q,0,7);o.fill();o.strokeStyle='#fff';o.stroke()}
  if(drag&&drag.mode==='marquee'){const[a,b]=[drag.a,drag.b];o.setLineDash([4*q,3*q]);o.strokeStyle=SEL;o.fillStyle='rgba(47,111,214,.08)';o.fillRect(a[0],a[1],b[0]-a[0],b[1]-a[1]);o.strokeRect(a[0],a[1],b[0]-a[0],b[1]-a[1]);o.setLineDash([])}
  if(poly){const[x,y]=px(poly.pts[0]);o.strokeStyle=SEL;o.strokeRect(x-4*q,y-4*q,8*q,8*q)}
  sbDraw();
}
function pageSize(){
  const f=FORMATS[S.page?.f]||FORMATS.A4,land=S.page?.o==='paysage'&&f.w!==f.h;
  return land?[f.h,f.w]:[f.w,f.h];
}
function resize(){ // les canevas couvrent la fenêtre ; la toile y est placée selon le zoom
  dpr=window.devicePixelRatio||1;[W,H]=pageSize();
  VW=sheet.clientWidth;VH=sheet.clientHeight;
  for(const c of[gc,dc,oc]){c.width=Math.round(VW*dpr);c.height=Math.round(VH*dpr)}
  $('fmtBtn').textContent=fmtLabel();
  if(fitted)fit(false);else{clampView();redraw()}
}
// --- zoom et déplacement de la vue (la grille garde sa taille réelle)
const ZMIN=.05,ZMAX=8,M=16;
const fitZ=()=>Math.max(ZMIN,Math.min((VW-2*M)/W,(VH-2*M)/H));
function redraw(){$('zoomVal').textContent=Math.round(Z*100)+' %';drawGrid();render()}
function fit(){Z=fitZ();OX=(VW-W*Z)/2;OY=(VH-H*Z)/2;fitted=true;redraw()}
function zoomAt(nz,sx=VW/2,sy=VH/2){
  nz=Math.max(Math.min(ZMIN,fitZ()),Math.min(ZMAX,nz));
  OX=sx-(sx-OX)*nz/Z;OY=sy-(sy-OY)*nz/Z;Z=nz;fitted=false;clampView();redraw();
}
function panBy(dx,dy){OX+=dx;OY+=dy;fitted=false;clampView();redraw()}
function clampView(){
  // sur chaque axe : si la toile tient dans la fenêtre, elle reste centrée (pas de défilement) ;
  // sinon on peut la faire défiler jusqu'à ses bords, sans aller au-delà
  const ax=(o,size,vp)=>size<=vp-2*M?(vp-size)/2:Math.min(M,Math.max(vp-M-size,o));
  OX=ax(OX,W*Z,VW);OY=ax(OY,H*Z,VH);
}
const STEPS=[.1,.15,.25,.33,.5,.67,.75,1,1.25,1.5,2,3,4,6,8];
const stepZoom=(dir,sx,sy)=>zoomAt(dir>0?(STEPS.find(z=>z>Z+1e-3)||ZMAX):([...STEPS].reverse().find(z=>z<Z-1e-3)||ZMIN),sx,sy);
$('zoomIn').onclick=()=>stepZoom(1);$('zoomOut').onclick=()=>stepZoom(-1);
$('zoomVal').onclick=()=>zoomAt(1);$('zoomFit').onclick=()=>fit();
oc.addEventListener('wheel',e=>{
  e.preventDefault();
  const b=oc.getBoundingClientRect(),sx=e.clientX-b.left,sy=e.clientY-b.top;
  if(e.ctrlKey||e.metaKey)zoomAt(Z*Math.exp(-e.deltaY*(e.deltaMode?0.05:0.002)),sx,sy); // Ctrl+molette ou pincement du pavé tactile
  else panBy(-(e.shiftKey?e.deltaY:e.deltaX),-(e.shiftKey?0:e.deltaY));
},{passive:false});
const fmtLabel=()=>{const f=FORMATS[S.page?.f]||FORMATS.A4;return f.label+(f.w===f.h?'':' · '+(S.page?.o==='paysage'?'paysage':'portrait'))};
const ro=new ResizeObserver(resize);ro.observe(wrap);

// --- découpe aux ciseaux
// intersection de deux segments [a,b] et [c,d] (px), ou null
function segInter(a,b,c,d){
  const r=[b[0]-a[0],b[1]-a[1]],s2=[d[0]-c[0],d[1]-c[1]],den=r[0]*s2[1]-r[1]*s2[0];if(Math.abs(den)<1e-12)return null;
  const w=[c[0]-a[0],c[1]-a[1]],t=(w[0]*s2[1]-w[1]*s2[0])/den,u=(w[0]*r[1]-w[1]*r[0])/den;
  return t>=-1e-9&&t<=1+1e-9&&u>=-1e-9&&u<=1+1e-9?[a[0]+r[0]*t,a[1]+r[1]*t]:null;
}
const ringSegs=it=>it.polys?it.polys.flatMap(r=>r.map((p,i)=>[px(p),px(r[(i+1)%r.length])])):segs(it).map(i=>[px(pt(it,i)),px(pt(it,i+1))]);
function cutPoint(h){ // point de coupe en unités : aimanté d'abord aux intersections, puis aux nœuds de la grille
  if(S.snap){
    const a=px(pt(h.it,h.i)),b=px(pt(h.it,h.i+1)),T=10/Z;let best=null;
    for(const it of items){if(it.kind==='erase'||it.kind==='paint')continue;
      ringSegs(it).forEach(([c,d],j)=>{
        if(it===h.it&&Math.abs(j-h.i)<=1)return; // le segment lui-même et ses voisins (même extrémité)
        const x=segInter(a,b,c,d);if(!x)return;const dd=Math.hypot(x[0]-h.q[0],x[1]-h.q[1]);if(dd<T&&(!best||dd<best.d))best={d:dd,x};
      })}
    if(best)return un(best.x);
  }
  let q=un(h.q);
  if(S.snap){const n=node(q),a=px(pt(h.it,h.i)),b=px(pt(h.it,h.i+1));if(segDist(px(n),a,b).d<1.5)q=n}
  return q;
}
function split(h){
  const it=h.it,q=cutPoint(h),i=h.i,P=it.pts,base={kind:it.kind,color:it.color,size:it.size,fill:null,closed:false};
  commit();
  const k=items.indexOf(it);
  if(it.closed){ // une forme fermée s'ouvre au point de coupe
    const open={...base,id:nid++,pts:[q,...P.slice(i+1),...P.slice(0,i+1),q]};
    items.splice(k,1,open);toast('Forme ouverte — coupez une seconde fois pour la séparer');
  }else{
    const A={...base,id:nid++,pts:[...P.slice(0,i+1),q]},B={...base,id:nid++,pts:[q,...P.slice(i+1)]};
    items.splice(k,1,A,B);toast('Trait coupé en deux');
  }
  save();render();
}

// --- pot de peinture « dynamique » : remplit la zone réellement fermée par l'ensemble des traits
function livePaint(p,remove){
  const h=hit(p);
  if(h&&h.edge&&!remove){commit();h.it.color=S.color;save();render();return}
  const old=paintAt(p).map(r=>r.it);
  if(remove){if(old.length){commit();items=items.filter(i=>!old.includes(i));save();render()}return}
  const r=floodRegion(p);
  if(r.status==='open'){toast('Cette zone n’est pas fermée');return}
  if(r.status!=='ok')return;
  commit();
  items=items.filter(i=>!old.includes(i));
  items.push({id:nid++,kind:'paint',polys:r.polys,fill:S.color}); // toujours dessinée sous les traits
  save();render();
}
function floodRegion(p){
  const k=Math.min(2,Math.sqrt(3e6/(W*H))),w=Math.ceil(W*k),h=Math.ceil(H*k),n=w*h; // précision limitée sur les grands formats
  const sx=Math.floor(p[0]*k),sy=Math.floor(p[1]*k);
  if(sx<0||sy<0||sx>=w||sy>=h)return{status:'out'};
  // 1. tous les traits deviennent des murs (les peintures sont ignorées)
  const c=document.createElement('canvas');c.width=w;c.height=h;
  const x=c.getContext('2d',{willReadFrequently:true});x.setTransform(k,0,0,k,0,0);x.lineCap='round';x.lineJoin='round';
  for(const it of items){
    if(it.kind==='paint')continue;
    x.globalCompositeOperation=it.kind==='erase'?'destination-out':'source-over';
    const P=path2d(it);
    if(it.pts&&it.pts.length===1)x.fill(P);else{x.lineWidth=Math.max(1.5,it.size||1);x.stroke(P)}
  }
  const data=x.getImageData(0,0,w,h).data,wall=new Uint8Array(n);
  for(let i=0;i<n;i++)wall[i]=data[i*4+3]>60;
  if(wall[sy*w+sx])return{status:'wall'};
  // 2. diffusion depuis le point cliqué ; si elle atteint le bord, la zone n'est pas fermée
  const m=new Uint8Array(n),st=new Int32Array(n);let top=0;st[top++]=sy*w+sx;m[sy*w+sx]=1;
  while(top){
    const i=st[--top],xx=i%w,yy=(i-xx)/w;
    if(xx===0||yy===0||xx===w-1||yy===h-1)return{status:'open'};
    for(const j of[i-1,i+1,i-w,i+w])if(!m[j]&&!wall[j]){m[j]=1;st[top++]=j}
  }
  // 3. on élargit légèrement la zone pour qu'elle passe sous les traits (pas de liseré blanc)
  const R=3,tmp=new Uint8Array(n);
  for(let y=0;y<h;y++)for(let xx=0;xx<w;xx++){const i=y*w+xx;if(m[i])for(let d=-R;d<=R;d++){const X=xx+d;if(X>=0&&X<w)tmp[i+d]=1}}
  m.fill(0);
  for(let y=0;y<h;y++)for(let xx=0;xx<w;xx++){if(tmp[y*w+xx])for(let d=-R;d<=R;d++){const Y=y+d;if(Y>=0&&Y<h)m[Y*w+xx]=1}}
  // 4. contour de la zone → polygones vectoriels (ils suivent ensuite la taille de la grille)
  const V=w+1,n1=new Int32Array(V*(h+1)).fill(-1),n2=new Int32Array(V*(h+1)).fill(-1);
  const add=(a,b)=>{if(n1[a]<0)n1[a]=b;else n2[a]=b};
  for(let y=0;y<h;y++)for(let xx=0;xx<w;xx++){
    if(!m[y*w+xx])continue;
    const tl=y*V+xx,tr=tl+1,bl=tl+V,br=bl+1;
    if(y===0||!m[(y-1)*w+xx])add(tl,tr);
    if(xx===w-1||!m[y*w+xx+1])add(tr,br);
    if(y===h-1||!m[(y+1)*w+xx])add(br,bl);
    if(xx===0||!m[y*w+xx-1])add(bl,tl);
  }
  const polys=[],u=S.cell*k;
  for(let s0=0;s0<n1.length;s0++){
    if(n1[s0]<0)continue;
    const ring=[];let v=s0,guard=0;
    do{
      ring.push([v%V,(v-v%V)/V]);
      if(n1[v]<0)break;
      const nx=n1[v];n1[v]=n2[v];n2[v]=-1;v=nx;
    }while(v!==s0&&++guard<4e6);
    if(ring.length<4)continue;
    polys.push(simplify(ring,1.2).map(([a,b])=>[a/u,b/u]));
  }
  return polys.length?{status:'ok',polys}:{status:'none'};
}
function simplify(ring,eps){ // Ramer-Douglas-Peucker sur un contour fermé
  const rdp=pts=>{
    if(pts.length<3)return pts;
    let mi=0,md=0;const a=pts[0],b=pts.at(-1);
    for(let i=1;i<pts.length-1;i++){const dd=segDist(pts[i],a,b).d;if(dd>md){md=dd;mi=i}}
    if(md<=eps)return[a,b];
    return[...rdp(pts.slice(0,mi+1)).slice(0,-1),...rdp(pts.slice(mi))];
  };
  let far=0,fd=0;ring.forEach((q,i)=>{const dd=Math.hypot(q[0]-ring[0][0],q[1]-ring[0][1]);if(dd>fd){fd=dd;far=i}});
  const A=rdp(ring.slice(0,far+1)),B=rdp([...ring.slice(far),ring[0]]);
  return[...A.slice(0,-1),...B.slice(0,-1)];
}

// --- déplacement de la sélection
function moveSel(du){for(const it of items)if(sel.has(it.id))Object.assign(it,shift(it,du))}
function stepVec(dir){ // un cran de grille dans une direction
  const iso=S.type==='iso',h=iso?2*C30:1;
  return{ArrowLeft:[-h,0],ArrowRight:[h,0],ArrowUp:[0,-1],ArrowDown:[0,1]}[dir];
}
function duplicate(){
  if(!sel.size)return;commit();
  const off=S.type==='iso'?[2*C30,0]:[1,1],copies=items.filter(i=>sel.has(i.id)).map(i=>({...i,id:nid++,...shift(i,off)}));
  items.push(...copies);sel=new Set(copies.map(c=>c.id));save();render();
}
function removeSel(){if(!sel.size)return;commit();items=items.filter(i=>!sel.has(i.id));sel.clear();save();render()}

// --- pointeur
const pos=e=>{const b=oc.getBoundingClientRect();return[(e.clientX-b.left-OX)/Z,(e.clientY-b.top-OY)/Z]};
let space=false,pan=null; // déplacement de la vue : outil Main, barre d'espace maintenue ou bouton du milieu
const newItem=(kind,pts,closed=false)=>({id:nid++,kind,pts,closed,color:S.color,size:S.size,fill:null});
function rectPts(a,b){return[a,[b[0],a[1]],b,[a[0],b[1]]]}
function ellipsePts(a,b){const cx=(a[0]+b[0])/2,cy=(a[1]+b[1])/2,rx=Math.abs(b[0]-a[0])/2,ry=Math.abs(b[1]-a[1])/2,n=48;return Array.from({length:n},(_,k)=>[cx+rx*Math.cos(k/n*2*Math.PI),cy+ry*Math.sin(k/n*2*Math.PI)])}

oc.addEventListener('pointerdown',e=>{
  if(e.button===1||(e.button===0&&(space||S.tool==='hand'))){e.preventDefault();oc.setPointerCapture(e.pointerId);pan={x:e.clientX,y:e.clientY};oc.dataset.pan='1';return}
  if(e.button>0)return;
  oc.setPointerCapture(e.pointerId);
  const p=pos(e),u=un(p),t=S.tool;
  if(t==='builder'){sbRefresh();SB.mode=Pathfinder.modeOf(e);const i=sbAt(u);SB.chosen=new Set(i>=0?[i]:[]);drag={mode:'build',last:u};render();return}
  if(t==='select'||t==='direct'){
    if(t==='direct'){
      const a=anchorAt(p,[...items.filter(i=>sel.has(i.id)),...items].filter(i=>i.kind!=='erase'));
      if(a){if(!sel.has(a.it.id))sel=new Set([a.it.id]);drag={mode:'point',it:a.it,idx:a.idx,done:false};render();return}
    }
    const h=hit(p);
    if(h){
      if(e.shiftKey){sel.has(h.it.id)?sel.delete(h.it.id):sel.add(h.it.id)}
      else if(!sel.has(h.it.id))sel=new Set([h.it.id]);
      const first=items.find(i=>sel.has(i.id));
      drag={mode:'move',start:u,anchor:first?allPts(first)[0]:u,orig:new Map(items.filter(i=>sel.has(i.id)).map(i=>[i.id,JSON.parse(JSON.stringify(i))])),done:false};
    }else{if(!e.shiftKey)sel.clear();drag={mode:'marquee',a:p,b:p,base:new Set(sel)}}
    render();return;
  }
  if(t==='pen'){cur=newItem('free',[u]);render();return}
  if(t==='line'){const q=snapU(u);cur=newItem('path',[q,q]);render();return}
  if(t==='rect'||t==='ellipse'){const q=snapU(u);drag={mode:t,a:q};cur=newItem('path',[q],true);render();return}
  if(t==='poly'){
    const q=snapU(u);
    if(!poly){poly=newItem('path',[q,q]);}
    else{
      const f=poly.pts[0];
      if(poly.pts.length>2&&Math.hypot(...px(f).map((v,i)=>v-px(q)[i]))<8){poly.pts.pop();finishPoly(true);return}
      poly.pts[poly.pts.length-1]=q;poly.pts.push(q);
    }
    render();return;
  }
  if(t==='scissors'){const h=hit(p);if(h&&h.edge)split(h);return}
  if(t==='erase'){drag={mode:'erase',done:false};eraseAt(p);return}
  if(t==='pipette'){const h=hit(p);if(h){S.color=h.it.kind==='paint'?h.it.fill:(h.it.color||h.it.fill);if(h.it.size)S.size=h.it.size;syncProps();save();toast('Couleur et épaisseur reprises')}return}
  if(t==='fill'){livePaint(p,e.altKey);return}
});
oc.addEventListener('pointermove',e=>{
  if(pan){panBy(e.clientX-pan.x,e.clientY-pan.y);pan={x:e.clientX,y:e.clientY};return}
  const p=pos(e),u=un(p);
  if(S.tool==='builder'){const b=oc.getBoundingClientRect();SB.mouse=[e.clientX-b.left,e.clientY-b.top];SB.mode=Pathfinder.modeOf(e)}
  if(drag&&drag.mode==='build'){ // on ramasse toutes les zones traversées (avec des pas intermédiaires)
    const a=drag.last,n=Math.max(1,Math.ceil(Math.hypot(u[0]-a[0],u[1]-a[1])*S.cell*Z/4));
    for(let k=1;k<=n;k++){const i=sbAt([a[0]+(u[0]-a[0])*k/n,a[1]+(u[1]-a[1])*k/n]);if(i>=0)SB.chosen.add(i)}
    drag.last=u;overlay();return;
  }
  if(drag){
    if(drag.mode==='move'){
      let du=[u[0]-drag.start[0],u[1]-drag.start[1]];
      if(S.snap){const tgt=node([drag.anchor[0]+du[0],drag.anchor[1]+du[1]]);du=[tgt[0]-drag.anchor[0],tgt[1]-drag.anchor[1]]}
      if(!drag.done&&(du[0]||du[1])){commit();drag.done=true}
      for(const it of items)if(drag.orig.has(it.id))Object.assign(it,shift(drag.orig.get(it.id),du));
    }else if(drag.mode==='point'){
      if(!drag.done){commit();drag.done=true}
      drag.it.pts[drag.idx]=snapU(u);
    }else if(drag.mode==='marquee'){
      drag.b=p;const x0=Math.min(drag.a[0],p[0]),x1=Math.max(drag.a[0],p[0]),y0=Math.min(drag.a[1],p[1]),y1=Math.max(drag.a[1],p[1]);
      sel=new Set(drag.base);
      for(const it of items){if(it.kind==='erase')continue;const[a,b]=bbox([it]);if(a[0]<=x1&&b[0]>=x0&&a[1]<=y1&&b[1]>=y0)sel.add(it.id)}
    }else if(drag.mode==='rect'||drag.mode==='ellipse'){
      const q=snapU(u);cur.pts=drag.mode==='rect'?rectPts(drag.a,q):ellipsePts(drag.a,q);
    }else if(drag.mode==='erase')eraseAt(p);
    render();return;
  }
  if(cur&&S.tool==='pen'){const l=px(cur.pts.at(-1));if(Math.hypot(l[0]-p[0],l[1]-p[1])<2)return;cur.pts.push(u);render();return}
  if(cur&&S.tool==='line'){cur.pts[1]=snapU(u);render();return}
  if(poly){poly.pts[poly.pts.length-1]=snapU(u);render();return}
  if(S.tool==='builder'){sbRefresh();SB.hover=sbAt(u);overlay();return}
  // survol
  const h=['select','direct','scissors','pipette','fill','erase'].includes(S.tool)?hit(p):null;
  if(h&&S.tool==='scissors'&&h.edge)h.cut=cutPoint(h);
  hover=h;overlay();
});
function endPointer(){
  if(pan){pan=null;delete oc.dataset.pan;return}
  if(drag&&drag.mode==='build'){drag=null;sbApply();return}
  if(drag&&(drag.mode==='rect'||drag.mode==='ellipse')){
    const[a,b]=bbox([cur]);
    if(b[0]-a[0]>2&&b[1]-a[1]>2){commit();items.push(cur);save()}
    cur=null;
  }
  if(cur){
    const ok=cur.kind==='free'||Math.hypot(...px(cur.pts[0]).map((v,i)=>v-px(cur.pts[1])[i]))>1;
    if(ok){commit();items.push(cur);save()}
    cur=null;
  }
  if(drag&&drag.done)save();
  drag=null;render();
}
oc.addEventListener('pointerup',endPointer);oc.addEventListener('pointercancel',endPointer);
oc.addEventListener('pointerleave',()=>{if(!drag){hover=null;SB.mouse=null;SB.hover=-1;overlay()}});
oc.addEventListener('contextmenu',e=>{if(S.tool==='builder')e.preventDefault()}); // Ctrl+clic sur Mac
// le badge suit les touches même sans bouger la souris
for(const ev of['keydown','keyup'])document.addEventListener(ev,e=>{if(S.tool==='builder'&&['Control','Alt','Meta','Shift'].includes(e.key)){SB.mode=Pathfinder.modeOf(e);if(e.key==='Alt')e.preventDefault();overlay()}});
oc.addEventListener('dblclick',()=>{if(poly){poly.pts.pop();finishPoly(false)}});
function finishPoly(closed){
  if(!poly)return;
  // retire les points en double laissés par le double-clic
  const pts=poly.pts.filter((q,i,a)=>!i||q[0]!==a[i-1][0]||q[1]!==a[i-1][1]);
  if(pts.length>=2){poly.pts=pts;poly.closed=closed&&pts.length>2;commit();items.push(poly);save()}
  poly=null;render();
}
function eraseAt(p){
  const h=hit(p);if(!h)return;
  if(!drag.done){commit();drag.done=true}
  items=items.filter(i=>i!==h.it);sel.delete(h.it.id);save();render();
}

// --- Pathfinder : réunion, soustraction, intersection, exclusion, diviser
// formes acceptées : tracés fermés (rectangle, ellipse, plume fermée), zones peintes, résultats du Pathfinder
const ringsOf=it=>it.polys?it.polys:it.kind==='path'&&it.closed&&it.pts.length>=3?[it.pts]:null;
const pfShapes=()=>items.filter(it=>sel.has(it.id)&&ringsOf(it));
// --- Concepteur de forme (Maj+M) : cliquer / glisser sur les zones délimitées par les formes
// sans touche ou Maj : « + » réunit les zones ; Ctrl ou Alt : « − » les retire
const SB={key:'',pieces:[],hover:-1,chosen:null,mode:'plus',list:[]};
function sbList(){ // formes concernées : la sélection, ou toutes les formes fermées si moins de 2 sont sélectionnées
  let l=items.filter(it=>sel.has(it.id)&&ringsOf(it));if(l.length<2)l=items.filter(it=>ringsOf(it));return l;
}
function sbRefresh(){
  const l=sbList(),key=JSON.stringify(l.map(it=>[it.id,ringsOf(it)]));
  if(key===SB.key)return;SB.key=key;SB.list=l;SB.hover=-1;
  try{SB.pieces=l.length?Pathfinder.run('divide',l.map(ringsOf)):[]}catch(e){SB.pieces=[]}
}
const sbAt=u=>SB.pieces.findIndex(pc=>Pathfinder.inside(pc.rings,u));
function sbApply(){
  const idx=[...SB.chosen];SB.chosen=null;if(!idx.length)return;
  const list=SB.list,first=SB.pieces[idx[0]];
  let res;try{res=Pathfinder.build(list.map(ringsOf),idx.map(i=>SB.pieces[i].rings),SB.mode,first.src)}catch(e){toast('Calcul impossible sur ces formes');return}
  commit();
  const at=items.indexOf(list[0]),style=it=>it.kind==='paint'?{color:null,size:S.size,fill:it.fill}:{color:it.color,size:it.size,fill:it.fill||null};
  const made=res.map(r=>({id:nid++,kind:'shape',polys:r.rings,...style(list[r.src])}));
  items=items.filter(it=>!list.includes(it));items.splice(Math.min(at,items.length),0,...made);
  sel=new Set(made.map(m=>m.id));SB.key='';save();render();
  toast(SB.mode==='plus'?(idx.length>1?idx.length+' zones réunies':'Zone séparée'):(idx.length>1?idx.length+' zones retirées':'Zone retirée'));
}
function sbDraw(){ // zones survolées / choisies, et badge + ou − près du curseur
  if(S.tool!=='builder')return;sbRefresh();
  const q=1/Z;
  SB.pieces.forEach((pc,i)=>{
    const on=SB.chosen&&SB.chosen.has(i),hov=i===SB.hover&&!SB.chosen;if(!on&&!hov)return;
    const P=new Path2D();for(const r of pc.rings){r.forEach((a,k)=>{const[x,y]=px(a);k?P.lineTo(x,y):P.moveTo(x,y)});P.closePath()}
    o.save();o.fillStyle=SB.mode==='minus'?'rgba(214,69,61,.28)':'rgba(47,111,214,.25)';o.fill(P,'evenodd');
    o.setLineDash([4*q,3*q]);o.strokeStyle=SB.mode==='minus'?'#d6453d':SEL;o.lineWidth=1.5*q;o.stroke(P);o.restore();
  });
  if(SB.mouse)Pathfinder.badge(o,SB.mouse[0],SB.mouse[1],SB.mode);
}


// --- boîte à outils
const HINTS={
  select:'Sélection : cliquez un élément, Maj+clic pour en ajouter, glissez dans le vide pour encadrer. Flèches pour déplacer, Suppr pour effacer.',
  direct:'Sélection directe : glissez un point d’ancrage pour le déplacer.',
  line:'Trait : glissez d’un nœud à l’autre.',
  poly:'Plume : cliquez pour poser des points. Double-clic ou Entrée pour finir, clic sur le premier point pour fermer.',
  rect:'Rectangle : glissez d’un coin à l’autre.',
  ellipse:'Ellipse : glissez pour définir le cadre de l’ellipse.',
  pen:'Crayon : dessinez à main levée.',
  hand:'Main : glissez pour déplacer la vue. Astuce : maintenez Espace avec n’importe quel outil.',
  scissors:'Ciseaux : cliquez sur un trait à l’endroit où le couper. Le point bleu montre la coupe.',
  erase:'Gomme : cliquez ou passez sur les éléments à supprimer.',
  pipette:'Pipette : cliquez un élément pour reprendre sa couleur et son épaisseur.',
  builder:'Concepteur de forme : cliquez ou glissez sur les zones. Sans touche (ou Maj) : « + » réunit les zones ; avec Ctrl ou Alt : « − » les retire. Agit sur la sélection, ou sur toutes les formes fermées.',
  fill:'Pot de peinture : cliquez dans une zone fermée par des traits, même formée par plusieurs formes. Alt+clic retire la peinture. Sur un trait, change sa couleur.'
};
const toolBtns=[...document.querySelectorAll('#tools [data-t]')];
function setTool(t){
  if(poly)finishPoly(false);
  S.tool=t;oc.dataset.t=t;hover=null;
  if(t!=='select'&&t!=='direct'&&t!=='builder')sel.clear(); // la sélection sert aussi au concepteur de forme
  SB.key='';SB.chosen=null;
  toolBtns.forEach(b=>b.setAttribute('aria-pressed',b.dataset.t===t));
  $('hint').textContent=HINTS[t]||'';save();render();
}
$('tools').addEventListener('click',e=>{const b=e.target.closest('[data-t]');if(b)setTool(b.dataset.t)});
$('dup').onclick=duplicate;$('del').onclick=removeSel;

// --- clavier
const KEYS={h:'hand',v:'select',a:'direct','\\':'line',p:'poly',m:'rect',l:'ellipse',b:'pen',c:'scissors',i:'pipette',k:'fill'};
document.addEventListener('keydown',e=>{
  if(e.target.closest('input,select,textarea'))return;
  const k=e.key.toLowerCase(),mod=e.ctrlKey||e.metaKey;
  if(mod){
    if(k==='+'||k==='='){e.preventDefault();stepZoom(1);return}
    if(k==='-'){e.preventDefault();stepZoom(-1);return}
    if(k==='0'){e.preventDefault();fit();return}
    if(k==='1'){e.preventDefault();zoomAt(1);return}
    if(k==='z'&&!e.shiftKey){e.preventDefault();undo()}
    else if(k==='z'&&e.shiftKey){e.preventDefault();redoF()}
    else if(k==='y'){e.preventDefault();toggleOutline()}
    else if(k==='a'){e.preventDefault();sel=new Set(items.filter(i=>i.kind!=='erase').map(i=>i.id));render()}
    else if(k==='d'){e.preventDefault();duplicate()}
    else if(k==='c'&&sel.size){clip=JSON.stringify(items.filter(i=>sel.has(i.id)));toast('Sélection copiée')}
    else if(k==='x'&&sel.size){clip=JSON.stringify(items.filter(i=>sel.has(i.id)));removeSel()}
    else if(k==='v'&&clip){e.preventDefault();commit();const off=S.type==='iso'?[2*C30,0]:[1,1],c=JSON.parse(clip).map(i=>({...i,id:nid++,...shift(i,off)}));items.push(...c);sel=new Set(c.map(i=>i.id));clip=JSON.stringify(c);save();render()}
    return;
  }
  if(e.key===' '){e.preventDefault();if(!space){space=true;oc.dataset.space='1'}return}
  if(e.key==='Escape'){if(poly){poly=null}else sel.clear();render();return}
  if(e.key==='Enter'&&poly){poly.pts.pop();finishPoly(false);return}
  if((e.key==='Delete'||e.key==='Backspace')&&sel.size){e.preventDefault();removeSel();return}
  if(e.key.startsWith('Arrow')&&sel.size){e.preventDefault();commit();moveSel(stepVec(e.key));save();render();return}
  if(e.shiftKey&&k==='e'){setTool('erase');return}
  if(e.shiftKey&&k==='m'){setTool('builder');return}
  if(!e.shiftKey&&!e.altKey&&KEYS[k])setTool(KEYS[k]);
});

document.addEventListener('keyup',e=>{if(e.key===' '){space=false;delete oc.dataset.space}});

// --- réglages de la feuille et des traits
function seg(id,key,fn){
  const el=$(id);
  const sync=()=>el.querySelectorAll('button').forEach(b=>b.setAttribute('aria-pressed',b.dataset.v===S[key]));
  el.addEventListener('click',e=>{const b=e.target.closest('button');if(!b)return;S[key]=b.dataset.v;sync();save();fn&&fn()});
  sync();
}
seg('gType','type',()=>{drawGrid();render()});seg('gStyle','style',drawGrid);

const showNum=()=>{$('cellVal').textContent=S.cell+' px';$('sizeVal').textContent=S.size+' px'};
$('cell').oninput=e=>{S.cell=+e.target.value;showNum();drawGrid();render();save()};
$('snap').onchange=e=>{S.snap=e.target.checked;save()};

// couleur et épaisseur : s'appliquent aussi à la sélection
let sizeGesture=false;
const selecting=()=>S.tool==='select'||S.tool==='direct';
function applyToSel(prop,v){
  if(!selecting())return;
  const list=items.filter(i=>sel.has(i.id));if(!list.length)return;
  for(const it of list){if(it.kind==='paint'){if(prop==='color')it.fill=v}else it[prop]=v}save();render();
}
$('size').oninput=e=>{
  S.size=+e.target.value;showNum();
  if(sel.size&&selecting()&&!sizeGesture){commit();sizeGesture=true}
  applyToSel('size',S.size);save();
};
$('size').onchange=()=>{sizeGesture=false};
const pal=$('pal');
pal.innerHTML=COLORS.map(c=>`<button class="sw" data-c="${c}" style="background:${c}" aria-label="Couleur ${c}"></button>`).join('');
function syncProps(){
  pal.querySelectorAll('.sw').forEach(b=>b.setAttribute('aria-pressed',b.dataset.c===S.color));
  $('size').value=S.size;showNum();
}
function setColor(c){S.color=c;if(sel.size&&selecting()){commit();applyToSel('color',c)}syncProps();save()}
pal.onclick=e=>{const b=e.target.closest('.sw');if(b)setColor(b.dataset.c)};
let colorGesture=false;
$('custom').oninput=e=>{S.color=e.target.value;if(sel.size&&selecting()&&!colorGesture){commit();colorGesture=true}applyToSel('color',S.color);syncProps();save()};
$('custom').onchange=()=>{colorGesture=false};

$('bgCol').oninput=e=>{S.bg=e.target.value;drawGrid();save()};
$('gridCol').oninput=e=>{S.gridColor=e.target.value;drawGrid();save()};
$('gridAlpha').oninput=e=>{S.gridAlpha=+e.target.value;drawGrid();save()};
$('sheetReset').onclick=()=>{S.bg=null;S.gridColor=null;S.gridAlpha=100;drawGrid();save();toast('Couleurs de base rétablies')};

$('undo').onclick=undo;$('redo').onclick=redoF;
function toggleOutline(){S.outline=!S.outline;$('outline').setAttribute('aria-pressed',!!S.outline);save();render();toast(S.outline?'Contours seulement (Ctrl+Y pour revenir)':'Aperçu normal')}
$('outline').onclick=toggleOutline;$('outline').setAttribute('aria-pressed',!!S.outline);
$('clear').onclick=()=>{if(!items.length)return;commit();items=[];sel.clear();save();render();toast('Feuille effacée — Ctrl+Z pour annuler')};

// --- copie de l'image (fond + grille + dessin, sans les repères)
$('copy').onclick=async()=>{
  try{
    const k=2,c=document.createElement('canvas');c.width=W*k;c.height=H*k; // image au format réel, en haute définition
    const x=c.getContext('2d');x.fillStyle=bgColor();x.fillRect(0,0,c.width,c.height);
    drawGrid(x,k);x.globalAlpha=1;x.setTransform(k,0,0,k,0,0);
    for(const it of items)if(it.kind==='paint')drawItem(x,it);
    for(const it of items)if(it.kind!=='paint')drawItem(x,it);
    const blob=await new Promise(r=>c.toBlob(r,'image/png'));
    await navigator.clipboard.write([new ClipboardItem({'image/png':blob})]);
    toast('Image copiée dans le presse-papiers');
  }catch(err){toast('Copie refusée par le navigateur')}
};

let tt;function toast(m){const t=$('toast');t.textContent=m;t.classList.add('on');clearTimeout(tt);tt=setTimeout(()=>t.classList.remove('on'),2400)}

// --- format de la toile
const dlg=$('fmtDlg');let pick={f:'A4',o:'portrait'};
function syncDlg(){
  dlg.querySelectorAll('[data-f]').forEach(b=>b.setAttribute('aria-pressed',b.dataset.f===pick.f));
  dlg.querySelectorAll('[data-o]').forEach(b=>{b.setAttribute('aria-pressed',b.dataset.o===pick.o);b.disabled=pick.f==='carre'});
  dlg.querySelectorAll('.fmt i').forEach(i=>{const f=FORMATS[i.closest('[data-f]').dataset.f],land=pick.o==='paysage'&&f.w!==f.h;i.style.aspectRatio=land?f.h+'/'+f.w:f.w+'/'+f.h});
}
function openFmt(first){
  pick={f:S.page?.f||'A4',o:S.page?.o||'portrait'};
  $('keepRow').hidden=!items.length;$('fmtCancel').hidden=!!first;
  syncDlg();
  try{dlg.showModal()}catch(e){dlg.setAttribute('open','')}
}
dlg.addEventListener('click',e=>{
  const f=e.target.closest('[data-f]'),or=e.target.closest('[data-o]');
  if(f){pick.f=f.dataset.f;syncDlg()}
  if(or&&!or.disabled){pick.o=or.dataset.o;syncDlg()}
});
dlg.addEventListener('cancel',e=>{if(!S.page)e.preventDefault()});
$('fmtCancel').onclick=()=>dlg.close();
$('fmtOk').onclick=()=>{
  S.page={...pick};
  if(items.length&&!$('keep').checked){commit();items=[];sel.clear()}
  save();dlg.close();fitted=true;resize();
};
$('fmtBtn').onclick=()=>openFmt(false);

// --- démarrage
$('cell').value=S.cell;$('snap').checked=S.snap;
if(!HINTS[S.tool])S.tool='line';
syncProps();setTool(S.tool);
if(!S.page)openFmt(true); // au premier lancement, on choisit d'abord le format
}
