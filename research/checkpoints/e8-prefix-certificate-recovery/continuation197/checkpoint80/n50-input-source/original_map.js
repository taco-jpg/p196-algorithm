function compactMap(C0, ports) {
  let C=C0.slice(), carryFailures=0, delayFailures=0, firstFailure=80;
  for(let t=0;t<80;t++){
    const [lo,hi,delay]=ports[t];
    const D=new Array(C.length);
    let carry=lo;
    for(let i=0;i<C.length;i++){const v=C[i]+carry;D[i]=v%10;carry=Math.floor(v/10);}
    let ok=true;
    if(carry!==hi){carryFailures++;ok=false;}
    if(t%4===0&&D[0]!==delay){delayFailures++;ok=false;}
    if(!ok&&firstFailure===80)firstFailure=t;
    if(t%4===0)D.shift();else if(t%2===0)D.push(delay);
    C=new Array(D.length);
    for(let i=0;i<D.length;i++)C[i]=D[i]+D[D.length-1-i];
  }
  return {C,carryFailures,delayFailures,firstFailure,ok:carryFailures===0&&delayFailures===0};
}

function fixedPointBatch(config, portsByU, map) {
  const seedState0=config.seed>>>0; let rng=seedState0;
  const next=()=>{rng=(1664525*rng+1013904223)>>>0;return rng;};
  const records=[],witnesses=[];let maps=0;
  for(const n of config.widths)for(let u=0;u<20;u++)for(let trial=0;trial<config.restarts;trial++){
    const h=Array.from({length:Math.ceil(n/2)},()=>trial<5?[0,6,9,12,18][trial]:next()%19);
    let C=h.concat(h.slice(0,Math.floor(n/2)).reverse());
    const seen=new Map(),history=[],valid=[];
    let minPenalty=101, best=null, disposition="ITERATION_LIMIT";
    for(let it=0;it<config.maxIterations;it++){
      const key=C.join(","); const before=seen.get(key);
      if(before!==undefined){
        const cycleLength=it-before,allCompatible=valid.slice(before,it).every(Boolean);
        disposition=cycleLength===1?"FIXED_POINT":"CYCLE";
        if(allCompatible)witnesses.push({u,n,trial,cycleLength,start:history[before],cycle:history.slice(before),valid:true});
        records.push({n,u,trial,iterations:it,disposition,cycleLength,allCompatible,minPenalty,best});break;
      }
      seen.set(key,it);history.push(C);
      const r=map(C,portsByU[u]);maps++;valid.push(r.ok);
      const penalty=r.carryFailures+r.delayFailures;
      if(penalty<minPenalty){minPenalty=penalty;best={C:C.slice(),carryFailures:r.carryFailures,delayFailures:r.delayFailures,firstFailure:r.firstFailure};}
      if(r.ok&&r.C.length===C.length&&r.C.every((x,i)=>x===C[i])){
        witnesses.push({u,n,trial,cycleLength:1,start:C.slice(),cycle:[C.slice()],valid:true});
        disposition="POSITIVE_FIXED_POINT";
        records.push({n,u,trial,iterations:it+1,disposition,cycleLength:1,allCompatible:true,minPenalty,best});break;
      }
      C=r.C;
      if(it+1===config.maxIterations)records.push({n,u,trial,iterations:it+1,disposition,minPenalty,best});
    }
  }
  return {config,seedState0,seedStateFinal:rng,maps,records,witnesses};
}
