/* ============================================================
   Pathfinder — commun aux deux pages
   Opérations booléennes sur des formes fermées, comme dans Illustrator.
   Les calculs utilisent polygon-clipping (polygon-clipping.min.js, licence MIT).
   Une forme = liste d'anneaux [[x,y]…] lue en « pair-impair » (les trous sont des anneaux intérieurs).
   ============================================================ */
window.Pathfinder=(()=>{
  const PC=window.polygonClipping;
  const close=r=>{const a=r[0],b=r[r.length-1];return a[0]===b[0]&&a[1]===b[1]?r:[...r,a]};
  const open=r=>{const a=r[0],b=r[r.length-1];return r.length>1&&a[0]===b[0]&&a[1]===b[1]?r.slice(0,-1):r};
  // anneaux → MultiPolygon (les anneaux se combinent en pair-impair : un anneau dans un autre fait un trou)
  function toGeom(rings){
    const polys=rings.filter(r=>r.length>=3).map(r=>[close(r.map(p=>[p[0],p[1]]))]);
    if(!polys.length)return[];
    return polys.length===1?PC.union(polys[0]):PC.xor(polys[0],...polys.slice(1));
  }
  const area=g=>g.reduce((s,poly)=>s+poly.reduce((t,r,i)=>{let a=0;for(let k=0;k<r.length-1;k++)a+=r[k][0]*r[k+1][1]-r[k+1][0]*r[k][1];return t+(i?-1:1)*Math.abs(a/2)},0),0);
  // chaque polygone (contour + trous) devient une forme séparée
  const split=g=>g.map(poly=>poly.map(open)).filter(p=>p[0]&&p[0].length>=3);
  /* shapes : formes de l'arrière vers l'avant ; renvoie [{rings, src}] où src = indice de la forme dont on garde le style */
  function run(op,shapes){
    const G=shapes.map(s=>toGeom(s));
    const last=G.length-1,out=(g,src)=>split(g).map(rings=>({rings,src}));
    let res=[];
    if(op==='unite')res=out(PC.union(...G),last);
    else if(op==='minus')res=out(PC.difference(G[0],...G.slice(1)),0);
    else if(op==='intersect')res=out(PC.intersection(...G),last);
    else if(op==='exclude')res=out(PC.xor(...G),last);
    else if(op==='divide'){
      // on ajoute les formes une à une : chaque morceau garde le style de la forme la plus en avant qui le couvre
      let pieces=[{g:G[0],src:0}];
      for(let j=1;j<G.length;j++){
        const next=[];
        for(const p of pieces){next.push({g:PC.intersection(p.g,G[j]),src:j},{g:PC.difference(p.g,G[j]),src:p.src})}
        next.push({g:PC.difference(G[j],...pieces.map(p=>p.g)),src:j});
        pieces=next.filter(p=>p.g.length&&area(p.g)>1e-9);
      }
      for(const p of pieces)res.push(...out(p.g,p.src));
    }
    // on écarte les miettes dues aux arrondis
    return res.filter(r=>area([r.rings.map(close)])>1e-6);
  }
  // un polygone régulier qui suit un cercle
  const circle=(c,r,n=96)=>Array.from({length:n},(_,k)=>[c[0]+r*Math.cos(k/n*Math.PI*2),c[1]+r*Math.sin(k/n*Math.PI*2)]);

  /* --- panneau --- */
  const OPS=[
    ['unite','Réunion','Fusionne les formes en une seule','<path d="M2 2h9v5h5v9H7v-5H2z" fill="currentColor"/>'],
    ['minus','Soustraire','Retire de la forme du dessous celles qui sont devant','<path d="M2 2h9v5H7v4H2z" fill="currentColor"/><path d="M7 7h9v9H7z"/>'],
    ['intersect','Intersection','Ne garde que la partie commune','<path d="M2 2h9v9H2zM7 7h9v9H7z" stroke-opacity=".5"/><path d="M7 7h4v4H7z" fill="currentColor"/>'],
    ['exclude','Exclusion','Garde tout sauf la partie commune','<path d="M2 2h9v5H7v4H2zM11 7h5v9H7v-5h4z" fill="currentColor"/><path d="M7 7h4v4H7z"/>'],
    ['divide','Diviser','Découpe en morceaux à chaque croisement','<path d="M2 2h9v5H7v4H2z" fill="currentColor" fill-opacity=".45"/><path d="M7 7h4v4H7z" fill="currentColor"/><path d="M11 7h5v9H7v-5h4z" fill="currentColor" fill-opacity=".75"/><path d="M2 2h9v9H2zM7 7h9v9H7z" stroke="#fff" stroke-width=".8"/>']
  ];
  function mount(wrap,{onRun,onOpen}){
    const el=document.createElement('div');el.className='pf';el.hidden=true;el.setAttribute('role','dialog');el.setAttribute('aria-label','Pathfinder');
    el.innerHTML=`<div class="pfHead"><b>Pathfinder</b><button class="pfX" aria-label="Fermer" title="Fermer">×</button></div>
      <div class="pfOps">${OPS.map(([k,n,t,i])=>`<button data-op="${k}" title="${n} : ${t}"><svg viewBox="0 0 18 18" fill="none" stroke="currentColor" stroke-width="1.2" stroke-linejoin="round">${i}</svg><span>${n}</span></button>`).join('')}</div>
      <p class="pfInfo"></p>`;
    wrap.appendChild(el);
    const info=el.querySelector('.pfInfo');
    el.querySelector('.pfX').onclick=()=>{el.hidden=true};
    el.querySelector('.pfOps').onclick=e=>{const b=e.target.closest('[data-op]');if(b&&!b.disabled)onRun(b.dataset.op)};
    return{
      toggle(){el.hidden=!el.hidden;if(!el.hidden&&onOpen)onOpen()},
      get open(){return!el.hidden},
      update(n){ // n = nombre de formes fermées sélectionnées
        if(el.hidden)return;
        el.querySelectorAll('[data-op]').forEach(b=>b.disabled=n<2);
        info.textContent=n<2?'Sélectionnez au moins 2 formes fermées'+(n===1?' (1 pour l’instant)':'')+'.':n+' formes sélectionnées';
      }
    };
  }
  /* Concepteur de forme : zones = morceaux de la découpe (comme Diviser).
     mode 'plus'  : les zones choisies deviennent une seule forme (style de la 1re zone touchée) ;
     mode 'minus' : les zones choisies sont retirées.
     Les formes de départ gardent tout le reste. */
  function build(shapes,chosen,mode,srcFirst){
    if(!chosen.length)return null;
    const G=shapes.map(toGeom),C=PC.union(...chosen.map(toGeom)),res=[],out=(g,src)=>split(g).map(rings=>({rings,src}));
    for(let i=0;i<G.length;i++)res.push(...out(PC.difference(G[i],C),i));
    if(mode==='plus')res.push(...out(C,srcFirst));
    return res.filter(r=>area([r.rings.map(close)])>1e-6);
  }
  // test « le point est-il dans la zone ? » (pair-impair, sans canevas)
  function inside(rings,q){let c=false;for(const r of rings)for(let i=0,j=r.length-1;i<r.length;j=i++){const a=r[i],b=r[j];if((a[1]>q[1])!==(b[1]>q[1])&&q[0]<(b[0]-a[0])*(q[1]-a[1])/(b[1]-a[1])+a[0])c=!c}return c}
  // petit badge « + » ou « − » à côté du curseur (coordonnées écran)
  function badge(x,sx,sy,mode){
    x.save();x.setTransform(1,0,0,1,0,0);const k=window.devicePixelRatio||1,X=(sx+14)*k,Y=(sy+14)*k,R=8*k;
    x.fillStyle=mode==='minus'?'#d6453d':'#1d2433';x.beginPath();x.arc(X,Y,R,0,Math.PI*2);x.fill();
    x.strokeStyle='#fff';x.lineWidth=2*k;x.beginPath();x.moveTo(X-4*k,Y);x.lineTo(X+4*k,Y);if(mode!=='minus'){x.moveTo(X,Y-4*k);x.lineTo(X,Y+4*k)}x.stroke();x.restore();
  }
  const modeOf=e=>e&&(e.ctrlKey||e.metaKey||e.altKey)?'minus':'plus';
  return{run,toGeom,circle,mount,build,inside,badge,modeOf};
})();
