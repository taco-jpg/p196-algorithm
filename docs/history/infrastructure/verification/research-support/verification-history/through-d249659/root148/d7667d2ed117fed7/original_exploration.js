"use strict";
return function exploreFamilies(F,engine,depth,cap){
 const kit=new Function(engine+"\nreturn residualInverseToolkit;")()(),results=[];
 for(const f of F.families.filter(f=>f.a===0)){
  let layer=f.prefixes.map(p=>p.slice()),layers=[layer],counts=[layer.length],status="DEPTH_LIMIT",capEncounter=null;
  for(let n=1;n<=depth;n++){
   const step=kit.layer(layer,cap);
   if(step.status!=="COMPLETE"){status="STATE_CAP";capEncounter={attempted_depth:n,...step};break;}
   layer=step.values;layers.push(layer);counts.push(layer.length);
   if(!layer.length){status="EMPTY";break;}
  }
  results.push({h:f.h,a:f.a,b:f.b,c:f.c,r:f.r,sixths:f.sixths,initial_prefixes:f.prefixes,status,counts,layers,completed_depth:layers.length-1,capEncounter});
 }
 return {schema:"p196.010011.sixth-families.bounded-inverse.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN",engine:"fdb65c2a5ad598613a3df4acf6b95024835c7b15",initial_family_record:"3decbcf13d67e4ed86f73bdc5583b2c70806c793",depth_limit:depth,state_cap:cap,results,qualification:"New exact terminal-aware inverse layers for the newly derived010/011 six-column families only. Late102 may select a0 because the SAME Z clock is at least100. No Fwd filter or catalog cut is applied inside these layers. An EMPTY computation is not a Lean-accepted theorem; bounded nonempty/capped arrays imply no occurrence. No prior1093139 or RootS/100 layers are rerun."};
};