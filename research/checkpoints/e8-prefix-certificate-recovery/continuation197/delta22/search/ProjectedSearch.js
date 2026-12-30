function projectPort(C, t, port) {
  const [lo,hi,delay]=port,n=C.length;
  if(n<4)throw Error("Projected search requires width at least4");
  let interiorCarry=lo;
  for(let i=2;i<n-2;i++)interiorCarry=Math.floor((C[i]+interiorCarry)/10);
  let best=null;
  for(let a=0;a<=18;a++){
    if(t%4===0&&(a+lo)%10!==delay)continue;
    for(const b of [C[1],8,10]){
      const out=a<9?0:a>9?1:b<9?0:b>9?1:interiorCarry;
      if(out!==hi)continue;
      const cost=2*Math.abs(a-C[0])+2*Math.abs(b-C[1]);
      if(!best||cost<best.cost)best={a,b,cost};
    }
  }
  if(!best)throw Error("No legal boundary projection");
  const Q=C.slice();Q[0]=Q[n-1]=best.a;Q[1]=Q[n-2]=best.b;
  return {C:Q,cost:best.cost};
}
function projectedCompactMap(C0,ports) {
  let C=C0.slice(),projectionCost=0,changedSteps=0;
  for(let t=0;t<80;t++){
    const p=projectPort(C,t,ports[t]);C=p.C;projectionCost+=p.cost;if(p.cost)changedSteps++;
    const [lo,hi,delay]=ports[t],D=new Array(C.length);let carry=lo;
    for(let i=0;i<C.length;i++){const v=C[i]+carry;D[i]=v%10;carry=Math.floor(v/10);}
    if(carry!==hi||(t%4===0&&D[0]!==delay))throw Error("Boundary projection did not satisfy original port");
    if(t%4===0)D.shift();else if(t%2===0)D.push(delay);
    C=Array.from({length:D.length},(_,i)=>D[i]+D[D.length-1-i]);
  }
  return {C,projectionCost,changedSteps,ok:projectionCost===0,carryFailures:projectionCost,delayFailures:0,firstFailure:changedSteps===0?80:-1};
}

function projectedBatch(config,portsByU,map,originalMap) {
  let rng=config.seed>>>0;const next=()=>{rng=(1664525*rng+1013904223)>>>0;return rng;};
  const records=[],witnesses=[];let maps=0;
  for(const n of config.widths)for(let u=0;u<20;u++)for(let trial=0;trial<config.restarts;trial++){
    const h=Array.from({length:Math.ceil(n/2)},()=>trial<5?[0,6,9,12,18][trial]:next()%19);
    let C=h.concat(h.slice(0,Math.floor(n/2)).reverse()),minCost=Infinity,best=null;
    const seen=new Map(),history=[],valid=[];
    for(let it=0;it<config.maxIterations;it++){
      const key=C.join(","),prev=seen.get(key);
      if(prev!==undefined){const cycle=history.slice(prev),allCompatible=valid.slice(prev).every(Boolean);
        if(allCompatible){const verification=cycle.map((q,j)=>{const z=originalMap(q,portsByU[u]);return z.ok&&z.C.every((x,i)=>x===cycle[(j+1)%cycle.length][i]);});if(!verification.every(Boolean))throw Error("Original cycle validation failed");witnesses.push({u,n,trial,cycleLength:cycle.length,cycle});}
        records.push({u,n,trial,iterations:it,disposition:"CYCLE",cycleLength:it-prev,allCompatible,minCost,best});break;}
      seen.set(key,it);history.push(C);
      const r=map(C,portsByU[u]);maps++;valid.push(r.ok);
      if(r.projectionCost<minCost){minCost=r.projectionCost;best={C:C.slice(),projectionCost:r.projectionCost,changedSteps:r.changedSteps};}
      C=r.C;
      if(it+1===config.maxIterations)records.push({u,n,trial,iterations:it+1,disposition:"ITERATION_LIMIT",minCost,best});
    }
  }
  return {config,seedStateFinal:rng,maps,records,witnesses};
}
