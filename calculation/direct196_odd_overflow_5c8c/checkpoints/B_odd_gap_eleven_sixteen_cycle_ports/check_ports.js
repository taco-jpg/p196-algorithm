function checkSixteenthCyclePorts(pump,exploration,packet,expand){
 const roots=expand(pump,exploration,packet),checks=[],C=(id,ok)=>checks.push({id,pass:!!ok});
 C("scope128",packet.complete&&packet.coaccessible===128&&roots.length===128&&new Set(roots.map(r=>r.vertex)).size===128);
 C("edges132",packet.edges.length===132);
 C("maxBridge32",Math.max(...roots.map(r=>r.prelude.length))===32);
 C("sourceCycleClosed",pump.cycle.every((e,i)=>e.to===pump.cycle[(i+1)%32].from&&JSON.stringify(e.after)===JSON.stringify(pump.cycle[(i+1)%32].before)));
 for(let i=0;i<packet.edges.length;i++){const e=packet.edges[i],lo=Math.floor((e.state16-64)/2),hi=(e.state16-64)%2,b=(e.nextState16-64)%2,x=e.input,y=pump.cycle[e.phase].inputs[14],a=Math.floor((x+lo)/10);
  C("edge-arithmetic:"+i,0<=x&&x<=18&&Math.floor((x+b)/10)===hi&&e.nextState16===64+2*a+b&&(x+lo)%10+(x+b)%10===y&&e.to===4*((e.phase+1)%32)+e.nextState16-64);
 }
 for(let i=0;i<roots.length;i++){const r=roots[i],old=packet.ports[i].originalRoot;let at=r.vertex,codes=pump.cycle[r.phase].before.concat([r.state16]);
  for(const e of r.prelude){C("route:"+i+":"+at,e.from===at&&JSON.stringify(e.before)===JSON.stringify(codes));at=e.to;codes=e.after;}
  C("entry:"+i,at===old.vertex&&JSON.stringify(codes)===JSON.stringify(pump.cycle[old.rotation].before.concat([r.loop.states[old.rotation]])));
  C("exit-length:"+i,r.exitColumns===r.prelude.length+(r.rotation===0?0:32-r.rotation)+12);
  C("closed-loop:"+i,r.loop.states[0]===r.cycleStartCode&&r.loop.states[32]===r.cycleStartCode&&r.suffix.states[0]===r.cycleStartCode&&[64,67].includes(r.cycleStartCode));
 }
 return {status:"PURE_SMALL_GRAPH_CHECKS_NOT_LEAN",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}
