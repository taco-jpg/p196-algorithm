function buildUnion(E,P,C) {
  const key = x => JSON.stringify(x);
  const heads = [[1,8,2],[1,15],[1,6,2],[7,4,10],[6,4,10]];
  const cut = p => heads.some(c=>c.every((v,i)=>p[i]===v));
  const dedup = xs => {
    const seen=new Set(), out=[];
    for(let i=xs.length-1;i>=0;i--) if(!seen.has(key(xs[i]))) {
      seen.add(key(xs[i])); out.push(xs[i]);
    }
    return out.reverse();
  };
  const layers=[];
  for(let d=0;d<=30;d++) {
    let parts;
    if(d<12) parts=E.results.map(r=>{
      if(d<r.layers.length)return r.layers[d];
      if(r.status!=="EMPTY")throw Error("incomplete original");
      return [];
    });
    else if(d===12)parts=P.results.map(r=>r.kept);
    else parts=C.results.map(r=>{
      const x=r.new_layers.find(x=>x.depth===d);
      if(!x)throw Error("missing continuation");
      return x.kept;
    });
    layers.push(dedup(parts.flat()));
  }
  const checks=[];
  function need(b,n){checks.push({name:n,pass:!!b});if(!b)throw Error(n)}
  need(E.results.length===14&&E.results.every(r=>r.a===0),"fourteen a-zero original families");
  need(P.results.length===3&&C.results.length===3,"three continuing families");
  need(C.results.every(r=>r.status==="EMPTY"&&r.new_layers.at(-1).depth===30),"all selected families EMPTY30");
  need(layers.length===31&&layers.at(-1).length===0,"31 layers and final empty");
  need(layers[0].length===220,"220 exact original inputs");
  need(layers.every(xs=>xs.every(p=>p.length===6&&p.every(v=>Number.isInteger(v)&&v>=0&&v<=18))),"six bounded coefficients");
  need(layers.every(xs=>new Set(xs.map(key)).size===xs.length),"last-occurrence dedup");
  for(const p of P.results) {
    const e=E.results.find(r=>key([r.h,r.b,r.c,r.r])===key(p.key));
    const selected=new Set([...p.kept,...p.removed.map(x=>x.p)].map(key));
    need(!!e&&e.layers[12].length===selected.size&&e.layers[12].every(q=>selected.has(key(q))),"depth12 exact partition "+key(p.key));
    need(p.removed.every(x=>cut(x.p)),"depth12 safe removals "+key(p.key));
    const c=C.results.find(r=>key(r.key)===key(p.key));
    need(!!c&&key(c.initial_kept)===key(p.kept),"exact depth12 continuation "+key(p.key));
  }
  for(const c of C.results)for(const l of c.new_layers) {
    const selected=new Set([...l.kept,...l.removed.map(x=>x.prefix)].map(key));
    need(l.raw.length===selected.size&&l.raw.every(p=>selected.has(key(p))),"stored raw partition "+key(c.key)+"/"+l.depth);
    need(l.kept.every(p=>!cut(p))&&l.removed.every(q=>cut(q.prefix)),"safe cut boundary "+key(c.key)+"/"+l.depth);
    need(l.kept.every(p=>layers[l.depth].some(q=>key(p)===key(q))),"kept union "+key(c.key)+"/"+l.depth);
  }
  return {
    schema:"p196.010011.saved-layer-union.v1",
    status:"EXACT_SAVED_ARRAY_UNION_SOURCE_CERTIFICATE_PENDING",
    original:"db316ce568067f81ac00943816f218c7903124d7",
    depth12:"d0e3cb3e2b3bea63fd394612cc8a47d1e1335743",
    continuation:"e3b3c2ddfcd4d3afe320acfcd0f3317cd3d7d6ad",
    cuts:heads,inverse_engine_reexecuted:false,dedup:"last occurrence",
    counts:layers.map(x=>x.length),layers,checks,
    qualification:"Literal unions of existing complete stored arrays. No inverse layer or accepted proof recomputation. New Lean cover certificates and target remain uncompiled."
  };
}
