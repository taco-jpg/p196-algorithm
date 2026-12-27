function expandSixteenthCycleRoots(pump,exploration,packet){
 const row=exploration.results.find(r=>r.growth===0);
 return packet.ports.map(port=>{
  const origin=port.originalRoot,loop=row.cycles.find(x=>x.from===origin.cycleStartCode).paths.find(x=>x.code===origin.cycleStartCode),suffix=row.terminals.find(x=>x.from===origin.cycleStartCode).paths[0];
  const prelude=port.route.map(index=>{const e=packet.edges[index],a=pump.cycle[e.phase];
   return{from:4*a.from+e.state16-64,to:4*a.to+e.nextState16-64,baseEdge:a.baseEdge,extraChoice:a.extraChoice,fourteenChoice:a.fourteenChoice,fifteenChoice:a.fifteenChoice,sixteenChoice:e.rowChoice,inputs:a.inputs.concat([e.input]),before:a.before.concat([e.state16]),after:a.after.concat([e.nextState16])};
  });
  return{vertex:port.vertex,vertex15:port.vertex15,state16:port.state16,phase:port.phase,cycleStartCode:origin.cycleStartCode,rotation:origin.rotation,prelude,loop,suffix,originalRootIndex:port.originalRootIndex,exitColumns:port.exitColumns};
 });
}
