export function verifyLoopExit(witness,seedCases,cachedEntries) {
 const cache=new Map(cachedEntries),seed=seedCases.find(x=>x.m===witness.m&&x.b===witness.b),loop=witness.cycle;
 const require=(b,m)=>{if(!b)throw Error(m);};
 const entry=seed.states[loop.seed_index];let state=entry.state,mask=entry.mask;
 function walk(edges) {
  for(const r of edges){
   require(r.from_state===state&&r.from_mask===mask,"same path source");
   const e=cache.get(state)?.[r.cached_edge_index];
   require(e&&e.to===r.to_state&&JSON.stringify(e.coefficients)===JSON.stringify(r.coefficients),"exact saved edge");
   mask|=(e.coefficients[3]>=10?1:0)|(e.coefficients[5]>=10?2:0)|(e.coefficients[7]>=10?4:0);
   state=e.to;require(mask===r.to_mask,"same accumulated mask");
  }
 }
 walk(loop.path_from_seed);const start=state,startMask=mask;
 walk(loop.cycle);require(state===start&&mask===startMask,"exact repeatable loop");
 walk(witness.exit_path);require(mask===7&&state===witness.exit_state&&!cache.has(state),"open mask7 exit");
 return {status:"EXACT_SAVED_LOOP_AND_EXIT_VERIFIED",entry_depth:seed.depth+loop.path_from_seed.length,period:loop.cycle.length,
   first_open_mask7_depth:seed.depth+loop.path_from_seed.length+witness.exit_path.length,
   arbitrary_repetition_preserves_same_state_and_mask:true,physical_centre_claim:false,ordinary_history_claim:false,new_outgoing_queries:0};
}
