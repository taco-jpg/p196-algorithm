function refineSavedTenHistory(saved, forceLongRoute) {
  let active=new Set(saved.stages[0].edges.map(e=>e.from));
  const stages=[];
  for(const old of saved.stages){
    const i=old.width-1;
    const edges=old.edges.filter(e=>active.has(e.from) &&
      (i!==3 || e.coefficients[1]===2 || e.coefficients[1]===11) &&
      (!forceLongRoute || (i!==4&&i!==5) || e.coefficients[5]===14));
    active=new Set(edges.map(e=>e.to));
    stages.push({width:old.width,states:[...active].map(s=>JSON.parse(s)),edges,complete:old.complete});
    if(!active.size || !old.complete)break;
  }
  return {status:"COMPUTATIONAL_REFINEMENT_ONLY_PENDING_LEAN",m:saved.m,b:saved.b,
    constraints:{P_index3:[2,11],I_index4_and5:forceLongRoute?14:null},
    fixed:saved.fixed,growth:saved.growth,stages,
    exhausted:stages.at(-1).complete && active.size===0,
    original_transition_search_repeated:false,
    provenance:"Filter only retained original ten-layer DAG edges. P3 restriction is in accepted EarlierAHistory; I4/I5=14 uses pending ThirdHold when m>=6."};
}