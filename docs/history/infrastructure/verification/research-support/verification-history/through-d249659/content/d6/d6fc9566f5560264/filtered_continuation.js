"use strict";
return function continueFiltered(prior,projection,cuts,engine,depth,cap,rawCap){
 const kit=new Function(engine+"\nreturn residualInverseToolkit;")()();
 const prefix=(p,q)=>q.length<=p.length&&q.every((x,i)=>p[i]===x);
 function reason(p){if(p[0]===6&&p[1]===4&&p[2]===10)return{kind:"accepted6410",width:4};const x=cuts.find(x=>prefix(p,x.prefix));return x?{kind:"existingCheckedTail",prefix:x.prefix,definition:x.definition,source:x.source}:null;}
 const results=[];
 for(const row of projection.results){
  const key=row.key;let ps=row.kept,added=[],counts=[ps.length],status="DEPTH_LIMIT",capEncounter=null;
  for(let n=13;n<=depth;n++){
   const raw=kit.layer(ps,rawCap);
   if(raw.status!=="COMPLETE"){status="RAW_STATE_CAP";capEncounter={attempted_depth:n,...raw};break;}
   const removed=[],kept=[];
   for(const p of raw.values){const why=reason(p);if(why)removed.push({prefix:p,reason:why});else kept.push(p);}
   if(kept.length>cap){status="FILTERED_STATE_CAP";capEncounter={attempted_depth:n,raw_count:raw.values.length,complete_kept_count:kept.length,complete_kept_layer:kept,qualification:"Full over-cap layer preserved but not expanded."};break;}
   added.push({depth:n,raw:raw.values,removed,kept});ps=kept;counts.push(ps.length);
   if(!ps.length){status="EMPTY";break;}
  }
  results.push({key,resumed_after_depth:12,initial_kept:row.kept,status,completed_depth:12+added.length,counts,new_layers:added,capEncounter});
 }
 return{schema:"p196.010011.sixth.filtered-continuation.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN",prior_record:"db316ce568067f81ac00943816f218c7903124d7",resumed_after_depth:12,depth_limit:depth,state_cap:cap,raw_state_cap:rawCap,filter_guard:"Every catalog-tail cut is valid at its own time>=41; accepted6410 additionally needs own width>=4. With original X time>=102 and Z atX-2, all ancestors through depth40 have own time>=60, satisfying these known guards and the numeric width lower bound. No Fwd filter.",results,qualification:"New bounded continuation only; the first12 unfiltered layers are reused. The full imported cut/API trace is abac1d9405032a922d6040a6df5163b49608eab0. No Lean/native acceptance, occurrence, table closure regeneration or accepted proof replay."};
};