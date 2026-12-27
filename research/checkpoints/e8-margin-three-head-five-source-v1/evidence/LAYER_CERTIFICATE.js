function buildHeadFiveCertificate(previous) {
  const layers=[];
  for(let u=8;u<=15;u++){
    const all=new Map();
    for(const r of previous.results){
      const l=r.layers.find(x=>x.u===u);
      if(l) for(const row of l.incoming) all.set(row.join(","),row);
    }
    layers.push([...all.values()].sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2]||a[3]-b[3]));
  }
  function high(p,t){const h3=Math.floor((p[3]+t)/10),h2=Math.floor((p[2]+h3)/10),h1=Math.floor((p[1]+h2)/10),h0=Math.floor((p[0]+h1)/10);return[h0,h1,h2,h3];}
  function next(u,p,t){const l0=u%2,l1=Math.floor((p[0]+l0)/10),l2=Math.floor((p[1]+l1)/10),l3=Math.floor((p[2]+l2)/10),L=[l0,l1,l2,l3],H=high(p,t);
    return p.map((a,i)=>u%2===0?(a+L[i])%10+((i===0?0:p[i-1])+H[i])%10:(a+L[i])%10+(a+(i===3?t:H[i+1]))%10);}
  function good(u,p,t){const H=high(p,t),a=p[0],h=H[1];
    if(u===9)return(a<=3&&h===0)||(a>=4&&a<=7&&h===1);
    if(u===11)return[[1,0],[3,0],[5,1],[7,1]].some(v=>v[0]===a&&v[1]===h);
    if(u===13)return(a===3&&h===0)||(a===7&&h===1);
    if(u===15)return a===7&&h===1&&((p[1]===12&&H[2]===1)||(p[1]===17&&H[2]===0));
    return true;}
  const checks=[];
  for(let i=0;i<7;i++)for(const p of layers[i])for(const t of [0,1]){
    const pass=!good(8+i,p,t)||layers[i+1].some(q=>q.every((v,j)=>v===next(8+i,p,t)[j]));
    checks.push({i,p,t,good:good(8+i,p,t),next:next(8+i,p,t),pass});
  }
  const terminal=[];
  for(const p of layers[7])for(const t of [0,1])
    terminal.push({p,t,good:good(15,p,t),pass:!good(15,p,t)||(p[0]===7&&p[1]===12&&p[2]===9)});
  return{schema:"e8-head-five-four-cell-layer-certificate-v1",source_result:"2b10ee99804a5e0df6a72d6d9b74475c8947d6c2",layers,checks,terminal,
    passed:checks.every(x=>x.pass)&&terminal.every(x=>x.pass),
    status:"EXACT_FINITE_CERTIFICATE_DATA_FOR_UNCOMPILED_LEAN_ACTUAL_PREFIX_ADAPTER"};
}
