function buildFifteenAPI(H,ext,sm,inherited,boundary,subjects,own){
 const records=[...inherited.called,...inherited.own,...boundary.called,...boundary.own];
 const extra=[
 ["P196.W20ScalarT240.Terminal73IncomingTrap","W20ScalarT240.Terminal73IncomingTrap"],
 ["P196.W20ScalarT240.PrefixNextBaseTransport","W20ScalarT240.PrefixNextBaseTransport"],
 ["P196.W20ScalarT240.Terminal76BoundaryAlgebra","W20ScalarT240.Terminal76Boundary"],
 ["P196.W20ScalarT240.Terminal0PairPullback","W20ScalarT240.Terminal76Boundary"],
 ["P196.W20ScalarT240.PrefixWindowCaps","W20ScalarT240.PrefixWindow45"]];
 for(const [mod,ns]of extra){
  const s=sm[mod],rr=ext(s.text,mod,ns,s.pin,s.path,H);
  records.push(...(mod.endsWith(".PrefixWindowCaps")?rr.filter(r=>["caps_edge","shifted_checker","actual_prefix","caps_window_partial_edge"].includes(r.name)):rr));
 }
 const seen=new Map(),dups=[];
 for(const old of records){
  const r=JSON.parse(JSON.stringify(old)),s=sm[r.module];
  if(!s)throw Error("NO_WHOLE:"+r.module);
  r.source_file=s.path;
  if(!r.span&&r.start_byte!==undefined)r.span={start_byte:r.start_byte,end_byte:r.end_byte};
  const key=r.module+"|"+(r.qualified_name||r.full_pin.git_blob);
  if(seen.has(key)){
   const prev=seen.get(key);if(prev.full!==r.full)throw Error("CONFLICT:"+key);
   dups.push({key,pin:r.full_pin});continue;
  }
  seen.set(key,r);
 }
 const whole=[...subjects.map(({text,...s})=>s),...Object.values(sm).map(({text,...s})=>s)];
 const prints=subjects.flatMap(s=>[...s.text.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>({module:s.module,name:m[1]})));
 return {
  schema:"p196-terminal73-fifteen-seventeen-complete-source-api-v1",
  status:"SOURCE_ONLY_NATIVE_PENDING_INDEPENDENT_PEER_PENDING",
  subjects:subjects.map(({text,...s})=>s),own,called:[...seen.values()],whole_sources:whole,prints,
  direct_entry_contract:"SAME capsB width rows=true, b=0 or80 or160, width>=5, Q73[2]=15 and Q73[3]=17 imply False. Third15 consequently permits only fourth12 or13.",
  semantic_chain:[
   "Incoming canonical state5 retains Q73 cut4; no-trap forces H73(4)=0.",
   "Outgoing canonical state4 retains that identical cut and forces Q76.take4=[1,2,0,0].",
   "Actual76 moving crop gives Q77.take3=[3,2,0].",
   "Actual77 gives Q78.take3=[7,4,c77] with actual c77<=1.",
   "Actual78 gives Q79.take3=[8,11,4+c77].",
   "Actual79 gives SAME next-base pair[17,2], including239-to-0.",
   "Shared phase0 pair pullback requires next-base second3 or12; contradiction."
  ],
  reused_packets:[
   {role:"middle_third_author",handoff:"2bc5e23782b5f1b7a0520858db7904650b6827d0",index:"6848afeb5cbf1a42bd892b466a391fd9602bef0a",api:"ed23ba84bb61181741c0863603633652f5e8161b"},
   {role:"boundary_source_peer",review:"c5df4b5dbcdebd4982a4ce88a01db092d559c33c",api:"2b48b945f28b10d608bac003fae8f7325d4a2c0f"},
   {role:"semantic_phase0_source",source:"edc00b328eff8ec66b43398ed91afe13348f96ae",status:"SOURCE_ONLY_NATIVE_PENDING"}
  ],
  duplicate_exact_records:dups,
  qualifications:[
   "All new sources and uncompiled source-only dependencies retain native-pending status.",
   "Accepted LatePrefixTransport and official Forward reuse qualifications and mandatory raw-before-install gates are inherited unchanged.",
   "No cross-base unknown row identity is assumed; the final target is always rows[(b+80)%240].",
   "Root interrupted synchronized query remains INVOKED_OUTCOME_UNAVAILABLE and is not used by these proofs."
  ],
  counts:{own:own.length,called:seen.size,whole_sources:whole.length,prints:prints.length},
  invocations:{graph:0,predicate:0,native:0,original_endpoint:0}
 };
}
