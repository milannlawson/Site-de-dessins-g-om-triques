{
const $=id=>document.getElementById(id);
const sheet=$('sheet'),gc=$('grid'),dc=$('draw'),g=gc.getContext('2d'),d=dc.getContext('2d');
const COLORS=['#1d2433','#2f6fd6','#d6453d','#2f9e5b','#e8a21a'];
// bg / gridColor à null = couleurs de base (BG_DEFAULT, GRID_DEFAULT)
const S={type:'square',style:'lines',cell:24,tool:'line',snap:true,color:COLORS[0],size:3,bg:null,gridColor:null,gridAlpha:100};
let strokes=[],redo=[],cur=null,W=0,H=0,dpr=1;

// --- sauvegarde locale
try{const o=JSON.parse(localStorage.getItem('quadrillage')||'null');if(o){Object.assign(S,o.S||{});strokes=o.strokes||[]}}catch(e){}
const save=()=>{try{localStorage.setItem('quadrillage',JSON.stringify({S,strokes}))}catch(e){}};

// --- géométrie des grilles
const C30=Math.cos(Math.PI/6),T30=Math.tan(Math.PI/6);
function nearest(x,y){
  const s=S.cell;
  if(S.type==='square')return[Math.round(x/s)*s,Math.round(y/s)*s];
  const w=s*C30;let best=null,bd=1e9;
  for(const i of[Math.floor(x/w),Math.ceil(x/w)]){
    const off=(((i%2)+2)%2)*s/2,j=Math.round((y-off)/s),px=i*w,py=j*s+off,dd=(px-x)**2+(py-y)**2;
    if(dd<bd){bd=dd;best=[px,py]}
  }
  return best;
}
// résout une variable CSS (y compris light-dark()) en vraie couleur pour le canvas
const probe=document.createElement('i');probe.style.display='none';document.body.appendChild(probe);
function cssVar(n){probe.style.color=`var(${n})`;return getComputedStyle(probe).color}
const toHex=rgb=>rgb.startsWith('#')?rgb:'#'+(rgb.match(/\d+/g)||[0,0,0]).slice(0,3).map(n=>(+n).toString(16).padStart(2,'0')).join('');
// couleurs de base de la feuille
const BG_DEFAULT='#fffad8',GRID_DEFAULT='#0cc0b4';
const bgColor=()=>S.bg||BG_DEFAULT;
const gridColor=()=>S.gridColor||GRID_DEFAULT;
function applySheet(){
  sheet.style.background=bgColor();
  $('bgCol').value=toHex(bgColor());$('gridCol').value=toHex(gridColor());
  $('gridAlpha').value=S.gridAlpha;$('alphaVal').textContent=S.gridAlpha+' %';
}
function drawGrid(){
  g.setTransform(dpr,0,0,dpr,0,0);g.clearRect(0,0,W,H);
  applySheet();
  const s=S.cell,col=gridColor();
  g.globalAlpha=S.gridAlpha/100;
  g.strokeStyle=col;g.fillStyle=col;g.lineWidth=1;
  const r=Math.max(1.1,s/16);
  if(S.type==='square'){
    if(S.style==='lines'){
      g.beginPath();
      for(let x=0;x<=W;x+=s){g.moveTo(Math.round(x)+.5,0);g.lineTo(Math.round(x)+.5,H)}
      for(let y=0;y<=H;y+=s){g.moveTo(0,Math.round(y)+.5);g.lineTo(W,Math.round(y)+.5)}
      g.stroke();
    }else{
      g.beginPath();
      for(let x=0;x<=W+s;x+=s)for(let y=0;y<=H+s;y+=s){g.moveTo(x+r,y);g.arc(x,y,r,0,7)}
      g.fill();
    }
  }else{
    const w=s*C30;
    if(S.style==='lines'){
      g.beginPath();
      for(let i=0;i*w<=W;i++){const x=Math.round(i*w)+.5;g.moveTo(x,0);g.lineTo(x,H)}
      const span=W*T30;
      for(let c=-Math.ceil(span/s)*s;c<=H;c+=s){g.moveTo(0,c);g.lineTo(W,c+span)}
      for(let c=0;c<=H+span+s;c+=s){g.moveTo(0,c);g.lineTo(W,c-span)}
      g.stroke();
    }else{
      g.beginPath();
      for(let i=0;i*w<=W+w;i++){const off=(i%2)*s/2;for(let y=off-s;y<=H+s;y+=s){g.moveTo(i*w+r,y);g.arc(i*w,y,r,0,7)}}
      g.fill();
    }
  }
}

// --- dessin
function paint(st,ctx){
  const p=st.pts;if(!p.length)return;
  ctx.save();
  ctx.globalCompositeOperation=st.erase?'destination-out':'source-over';
  ctx.strokeStyle=st.color;ctx.fillStyle=st.color;ctx.lineWidth=st.size;ctx.lineCap='round';ctx.lineJoin='round';
  if(p.length===1){ctx.beginPath();ctx.arc(p[0][0],p[0][1],st.size/2,0,7);ctx.fill()}
  else{
    ctx.beginPath();ctx.moveTo(p[0][0],p[0][1]);
    if(p.length<3)ctx.lineTo(p[1][0],p[1][1]);
    else{for(let i=1;i<p.length-1;i++){const mx=(p[i][0]+p[i+1][0])/2,my=(p[i][1]+p[i+1][1])/2;ctx.quadraticCurveTo(p[i][0],p[i][1],mx,my)}ctx.lineTo(p.at(-1)[0],p.at(-1)[1])}
    ctx.stroke();
  }
  ctx.restore();
}
function render(){
  d.setTransform(dpr,0,0,dpr,0,0);d.clearRect(0,0,W,H);
  for(const st of strokes)paint(st,d);
  if(cur)paint(cur,d);
  $('undo').disabled=!strokes.length;$('redo').disabled=!redo.length;
}
function resize(){
  dpr=window.devicePixelRatio||1;W=sheet.clientWidth;H=sheet.clientHeight;
  for(const c of[gc,dc]){c.width=Math.round(W*dpr);c.height=Math.round(H*dpr)}
  drawGrid();render();
}
const ro=new ResizeObserver(resize);ro.observe(sheet);
matchMedia('(prefers-color-scheme: dark)').addEventListener('change',drawGrid);
new MutationObserver(drawGrid).observe(document.documentElement,{attributes:true,attributeFilter:['data-theme']});

function pos(e){const b=dc.getBoundingClientRect();return[e.clientX-b.left,e.clientY-b.top]}
dc.addEventListener('pointerdown',e=>{
  if(e.button>0)return;
  dc.setPointerCapture(e.pointerId);
  let p=pos(e);
  const isLine=S.tool==='line';
  if(isLine&&S.snap)p=nearest(...p);
  cur={pts:[p],color:S.color,size:S.tool==='erase'?S.size*4:S.size,erase:S.tool==='erase',line:isLine};
  render();
});
dc.addEventListener('pointermove',e=>{
  if(!cur)return;
  let p=pos(e);
  if(cur.line){if(S.snap)p=nearest(...p);cur.pts=[cur.pts[0],p]}
  else{const l=cur.pts.at(-1);if((l[0]-p[0])**2+(l[1]-p[1])**2<2)return;cur.pts.push(p)}
  render();
});
const end=()=>{if(!cur)return;
  const p=cur.pts;
  if(!(cur.line&&p.length===2&&p[0][0]===p[1][0]&&p[0][1]===p[1][1])){
    cur.pts=p.map(([x,y])=>[Math.round(x*10)/10,Math.round(y*10)/10]);strokes.push(cur);redo=[];save();
  }
  cur=null;render();
};
dc.addEventListener('pointerup',end);dc.addEventListener('pointercancel',end);

// --- commandes
function undo(){if(strokes.length){redo.push(strokes.pop());save();render()}}
function redoF(){if(redo.length){strokes.push(redo.pop());save();render()}}
$('undo').onclick=undo;$('redo').onclick=redoF;
let armed=0;
$('clear').onclick=()=>{
  if(!strokes.length)return;
  if(Date.now()-armed>2500){armed=Date.now();toast('Cliquez encore pour tout effacer');return}
  redo=[...strokes].reverse();strokes=[];save();render();toast('Feuille effacée — Annuler n\'est plus possible, Rétablir oui');armed=0;
};
document.addEventListener('keydown',e=>{
  if(!(e.ctrlKey||e.metaKey))return;
  const k=e.key.toLowerCase();
  if(k==='z'&&!e.shiftKey){e.preventDefault();undo()}
  else if(k==='y'||(k==='z'&&e.shiftKey)){e.preventDefault();redoF()}
});

function seg(id,key,after){
  const el=$(id);
  const sync=()=>el.querySelectorAll('button').forEach(b=>b.setAttribute('aria-pressed',b.dataset.v===S[key]));
  el.addEventListener('click',e=>{const b=e.target.closest('button');if(!b)return;S[key]=b.dataset.v;sync();save();after&&after()});
  sync();
}
seg('gType','type',drawGrid);seg('gStyle','style',drawGrid);seg('tool','tool');

const showNum=()=>{$('cellVal').textContent=S.cell+' px';$('sizeVal').textContent=S.size+' px'};
$('cell').value=S.cell;$('cell').oninput=e=>{S.cell=+e.target.value;showNum();drawGrid();save()};
$('size').value=S.size;$('size').oninput=e=>{S.size=+e.target.value;showNum();save()};
showNum();
$('snap').checked=S.snap;$('snap').onchange=e=>{S.snap=e.target.checked;save()};

const pal=$('pal');
pal.innerHTML=COLORS.map(c=>`<button class="sw" data-c="${c}" style="background:${c}" aria-label="Couleur ${c}"></button>`).join('');
function syncPal(){pal.querySelectorAll('.sw').forEach(b=>b.setAttribute('aria-pressed',b.dataset.c===S.color))}
pal.onclick=e=>{const b=e.target.closest('.sw');if(!b)return;S.color=b.dataset.c;if(S.tool==='erase'){S.tool='pen';$('tool').querySelector('[data-v=pen]').click()}syncPal();save()};
$('custom').oninput=e=>{S.color=e.target.value;syncPal();save()};
syncPal();

// --- couleurs de la feuille
$('bgCol').oninput=e=>{S.bg=e.target.value;drawGrid();save()};
$('gridCol').oninput=e=>{S.gridColor=e.target.value;drawGrid();save()};
$('gridAlpha').oninput=e=>{S.gridAlpha=+e.target.value;drawGrid();save()};
$('sheetReset').onclick=()=>{S.bg=null;S.gridColor=null;S.gridAlpha=100;drawGrid();save();toast('Couleurs de base rétablies')};

// --- copie de l'image (grille + dessin)
$('copy').onclick=async()=>{
  try{
    const c=document.createElement('canvas');c.width=gc.width;c.height=gc.height;
    const x=c.getContext('2d');x.fillStyle=bgColor();x.fillRect(0,0,c.width,c.height);x.drawImage(gc,0,0);x.drawImage(dc,0,0);
    const blob=await new Promise(r=>c.toBlob(r,'image/png'));
    await navigator.clipboard.write([new ClipboardItem({'image/png':blob})]);
    toast('Image copiée dans le presse-papiers');
  }catch(err){toast('Copie refusée par le navigateur')}
};

let tt;function toast(m){const t=$('toast');t.textContent=m;t.classList.add('on');clearTimeout(tt);tt=setTimeout(()=>t.classList.remove('on'),2200)}
}
