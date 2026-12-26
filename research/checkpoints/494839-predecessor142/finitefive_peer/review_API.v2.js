function reviewFiveCarryAPIs(input,H,extract) {
 const checks=[],apis=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(ok,id)=>{checks.push({id,pass:!!ok});if(!ok)throw Error(id);};
 const wanted=[
 ["spec","Spec","W20ScalarT240",["leftRows","leftRow","clock","advance","cut","norm","leftLow"]],
 ["exceptional_prefix","ExceptionalPrefix","W20ScalarT240.ExceptionalPrefix",["partialRaw","partialEdgeB"]],
 ["prefix_tree","PrefixTreeMembership","W20ScalarT240.PrefixTreeMembership",["PrefixTree","key","members","contains","contains_mem"]],
 ["transport","CarryTaggedPrefixTransport","W20ScalarT240.CarryTaggedPrefixTransport",["selectRows","selectTree","taggedStepClaim","caps_tagged_tree_forward_mem"]],
 ["clock","ClockOneBoundaryCompatibility","W20ScalarT240.ClockOneBoundaryCompatibility",["boundaryCompatible"]],
 ["guard_dependency","Terminal22N12OneCoefficientRestrictionGuards","W20ScalarT240.Terminal22N12OneCoefficientRestriction",["restrictionGuard"]],
 ["head_domains","HeadDomains","W20ScalarT240",["headDomain"]],
 ["terminal53_finite","Terminal53Finite","W20ScalarT240.PrefixWindow45.Terminal53",["terminalDomain"]]
 ];
 for(const[key,short,namespace,names]of wanted){
  const module="P196.W20ScalarT240."+short,r=input.sources[key];
  check(!!r,"source_present:"+module);check(eq(H.pin(r.text),r.pin),"source_exact:"+module);
  check(r.text.includes("namespace "+namespace+"\n"),"declaration_namespace:"+module);
  const ds=extract(r.text);
  for(const name of names){
   const d=ds.find(x=>x.name===name);check(!!d,"full_API_present:"+module+":"+name);
   apis.push({module,namespace,source:r.pin,...d});
   const prior=input.priorAPI.complete_called_APIs.find(x=>(x.module??x.source_module)===module&&x.name===name);
   if(prior){
    check(eq(prior.source,r.pin),"prior_API_source:"+module+":"+name);
    check(prior.full===d.full&&prior.type===d.type&&prior.body===d.body,"whole_prior_API_identity:"+module+":"+name);
    check(eq(prior.full_pin,d.full_pin)&&eq(prior.type_pin,d.type_pin)&&eq(prior.body_pin,d.body_pin),"prior_API_fingerprints:"+module+":"+name);
   }
  }
  const origin=input.imports.original_records.find(x=>x.module===module);
  if(origin){
   check((origin.record.source_sha256??origin.record.source?.sha256)===r.pin.sha256,"original_source_identity:"+module);
   if(origin.record.source)check(eq(origin.record.source,r.pin),"qualified_original_full_source_pin:"+module);
  }
 }
 check(apis.length===22,"22_complete_dependency_APIs");
 const api=n=>apis.find(x=>x.name===n);
 check(api("clock").body==="if t % 2 = 0 then 1 else 0","clock_gate");
 check(api("advance").body==="if t % 4 = 0 then 1 else 0","advance_gate");
 check(api("selectRows").body==="if carry=0 then zero else one","source_families");
 check(api("selectTree").body==="if carry=0 then zero else one","target_trees");
 check(api("taggedStepClaim").body.includes("∀ c d : Fin 2")&&api("taggedStepClaim").body.includes("boundaryCompatible s q c.val d.val=true")&&api("taggedStepClaim").body.includes("(selectTree d.val dst0 dst1)=true"),"both_finite_carry_witnesses");
 check(api("partialRaw").body.includes("(norm src.reverse inward).1.reverse"),"partial_raw_same_inward");
 check(api("partialEdgeB").body.includes("(norm src.reverse inward).2 = leftHigh t (cut t)"),"same_exterior_exit");
 const g=api("restrictionGuard").body;
 for(const text of ["(q.take 7 = [14,13,6,4,6,5,2])","(q.getD 4 0 = 13)","(q.take 4 ∈ Terminal53.terminalDomain 45)","(q.take 4 ≠ [4,5,10,9])"])check(g.includes(text),"target_guard:"+text);
 check(input.genericPeer.status==="PASS_FULL_SOURCE_MATH_API_PACKET_REVIEW_NOT_INVOKED","independent_generic_peer_status");
 for(const k of ["clock","transport"])check(input.genericPeer.subjects.some(s=>eq(s.source,input.sources[k].pin)&&s.source_status==="NOT_INVOKED"),"generic_peer_exact_subject:"+k);
 const topo=input.imports.topological_order.slice(),known=new Set(topo);
 check(known.size===topo.length,"base_closure_unique");
 const guardModule="P196.W20ScalarT240.Terminal22N12OneCoefficientRestrictionGuards";
 const newRecords=[{module:guardModule,source:input.sources.guard_dependency.pin,text:input.sources.guard_dependency.text},...input.files.map(f=>({module:f.module,source:f.pin,text:f.text}))];
 for(const r of newRecords){
  check(!known.has(r.module),"new_module_disjoint:"+r.module);
  const imports=[...r.text.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);
  check(imports.every(x=>known.has(x)),"all_prior_imports_available:"+r.module);
  known.add(r.module);topo.push(r.module);r.imports=imports;delete r.text;
 }
 check(topo.length===input.imports.topological_order.length+49,"49_added_modules");
 check(input.files.length===48&&input.files.reduce((n,f)=>n+f.pin.bytes,0)===879465,"current_source_scope");
 const c=input.sourceComparisons;
 check(c.length===48&&c.every(x=>x.status==="PASS_TEXT_ONLY_NOT_INVOKED"),"all_48_source_comparisons");
 for(const[field,n]of [["declarations",1511],["partitions",694],["trees",46],["prints",25]])check(c.reduce((a,r)=>a+r[field].length,0)===n,"total_"+field);
 return{schema:"p196-five-carry-full-api-and-import-review-v1",status:"PASS_SOURCE_API_METADATA_NOT_INVOKED",checks,check_count:checks.length,complete_APIs:apis,counts:{complete_APIs:apis.length,original_records:input.imports.original_records.length,base_graph:input.imports.topological_order.length,current_sources:48,added_guard:1,full_graph:topo.length},imports:{base:input.imports_pin,topological_order:topo,preserved_original_records:input.imports.original_records,prior_new_sources:input.imports.new_sources,new_sources:newRecords.map(r=>({...r,status:"NOT_INVOKED"}))},independent_generic_peer:input.genericPeerPin,subject_invocations:0,original_payload_reads:0};
}