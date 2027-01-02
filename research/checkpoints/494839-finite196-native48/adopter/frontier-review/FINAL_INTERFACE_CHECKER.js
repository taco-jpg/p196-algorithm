function joinNative48AdopterInterface(J,H){
 const checks=[],eq=(a,b,name)=>checks.push({name,pass:H.equal(a,b)}),ok=(a,name)=>checks.push({name,pass:!!a}),W=J.documents,read=k=>JSON.parse(W[k].raw);
 for(const[k,w]of Object.entries(W))eq(H.textPin(w.raw),w.pin,"complete final boundary identity "+k);
 const I=read("interface"),B=read("bindings"),M=read("inputmap"),R=read("static_checks"),D=read("descriptor"),A=read("author_map"),AP=read("author_append");
 eq([I.source,I.bindings,I.input_map,I.inverse,I.binding_inverse],[W.source.pin,W.bindings.pin,W.inputmap.pin,W.inverse.pin,W.binding_inverse.pin],"final interface five exact subject pins");
 eq(I.required_distinct_peer,{status:"CLOSED_DATA_ONLY_ADOPTER_STATIC_REVIEW",subject:{source:W.source.pin,bindings:W.bindings.pin,input_map:W.inputmap.pin,inverse:W.inverse.pin},findings:[],actual_entry_owner:"Root",no_automatic_retry:true},"complete required distinct-peer contract");
 eq(I.entry,"buildFinite196Native48Adoption(input)","Root one-entry name");
 eq(I.original_authority,B.original_authority,"same actual233 original authority");
 eq([I.original_provider_count,I.prior_exclusion_count,I.prior_object_bytes],[233,1189,134077296],"same exact original counts");
 eq(I.actual_origin,B.origin,"same actual native48 origin");
 eq(I.actual_physical_checkpoint,B.actual_physical_checkpoint,"same actual original CP843");
 eq(I.observer_companion.checkpoint,B.actual_companion_checkpoint,"same completed observer CP844");
 eq([I.original_member_readback,I.original_physical_readback,I.observer_companion.readback],[B.document_pins.member_readback,B.document_pins.physical_stage_readback,B.document_pins.observer_companion_readback],"all whole-body and physical custody readbacks");
 eq(I.observer_companion.role_paths,B.companion_role_paths,"all exact bound/actual observer physical paths");
 eq([I.observer_companion.bound_namespace,I.observer_companion.actual_namespace],[B.observer_namespace,B.observer_actual_namespace],"both observer namespaces retained");
 eq(I.observer_preentry_physical_checkpoint,null,"no invented pre-entry checkpoint");
 eq(I.observer_preentry_qualification,B.observer_preentry_qualification,"truthful pre-entry physical scope");
 eq(I.actual_observer,{source:B.observer,plan:B.plan,input:B.document_pins.observer_input,interface:B.observer_interface,peer:B.observer_peer,entry:B.document_pins.observer_entry,result:B.document_pins.observation,receipt:B.document_pins.observer_receipt,root_postcheck:B.document_pins.observer_postcheck,actual_invocations:1,comparisons:888,findings:[],all_current_members_read:true,current_members:68,reentry_authorized:false},"entire actual observer completion interface");
 eq(I.actual_partition,{...B.actual_summary,candidate_indexes:[0,3,4],source_rejected_indexes:[1,6],explicit_uninvoked_indexes:[2,5,7,8],consumed_indexes:[0,1,3,4,6],selected_source_count:9,selected_public_types:18,selected_ordered_audits:16,types_and_audits_independent:true},"complete actual partition keeps support types distinct");
 eq(I.prospective_only,{provider_count:236,excluded_source_count:1194,total_object_bytes:135957416,new_source_and_type_admissions:3,new_public_types:7,new_ordered_audits:7,new_consumed_sources:5,current_authority_unchanged_until_actual_output_and_root_ratification:true},"explicitly prospective union only");
 eq([I.retained_verifier.source,I.retained_verifier.bindings,I.retained_verifier.input_map,I.retained_verifier.entry,I.retained_verifier.whole_prefix_literal,I.retained_verifier.historical_builder_invocations,I.retained_verifier.separate_validator_invocations],[B.historical_native47_source,B.historical_native47_bindings,B.historical_native47_input_map,"validateFinite196Native47Adoption",true,0,0],"retained verifier exact whole interface");
 eq([I.static_preparation.checker,I.static_preparation.input_map,I.static_preparation.checks,I.static_preparation.entry],[W.static_checker.pin,W.static_inputmap.pin,W.static_checks.pin,"checkNative48BoundAdopterPreparation(I,H)"],"final static exact executable metadata checker contract");
 eq([I.static_preparation.comparisons,I.static_preparation.preparation_comparisons,I.static_preparation.metadata_comparisons,I.static_preparation.findings,I.static_preparation.whole_documents,I.static_preparation.whole_document_bytes],[1852,529,1323,[],51,15992713],"all exact reproduced static dimensions");
 eq([R.comparisons,R.preparation_comparisons,R.metadata_comparisons,R.findings,R.whole_documents,R.whole_document_bytes],[1852,529,1323,[],51,15992713],"whole saved static dimensions");
 eq([I.static_preparation.current_or_retained_validator_entries,I.static_preparation.current_or_retained_builder_entries],[0,0],"metadata checker invokes no validator/builder");
 eq([I.current_metadata_shapes.current_document_roles,I.current_metadata_shapes.current_document_bytes],[37,9527507],"only current metadata static hydration");
 eq([I.current_metadata_shapes.candidate_validator_unchanged,I.current_metadata_shapes.output_builder_unchanged],[true,true],"full generic source functions literal");
 eq([I.hydration.exact_descriptor,I.hydration.read_only_helper],[W.descriptor.pin,W.hydrator.pin],"exact read-only recipe/whole helper");
 eq([I.hydration.maximum_concurrent_callback_reads,I.hydration.automatic_retries,I.hydration.whole_hydration_by_author],[4,0,0],"bounded future immutable reads and no actual author hydration");
 eq([I.hydration.entry,I.hydration.descriptor_only_entry],["hydrateNative48AdoptionInput(readWhole, H, descriptorWrapper)","describeNative48AdoptionInputHydration(descriptorWrapper,H)"],"exact helper result/description interface");
 const maps=[0,1,2,3].map(i=>read("map"+i));
 eq(D.source_input_maps,[0,1,2,3].map(i=>W["map"+i].pin),"all four full original input maps");
 eq(W.map0.pin,W.inputmap.pin,"first descriptor map is current48");
 for(let i=0;i<3;i++){
  const k=["retained_native47","retained_native46","retained_native45"][i],r=maps[i][k],n=maps[i+1];
  eq([r.input_map,r.input_schema,r.source,r.bindings],[W["map"+(i+1)].pin,n.input_schema,n.source,n.bindings],"exact recursive retained map interface "+k);
 }
 let expected={schema:maps[3].input_schema,documents:maps[3].documents,retained_native43:maps[3].retained_native43};
 for(let i=2;i>=0;i--)expected={schema:maps[i].input_schema,documents:maps[i].documents,[["retained_native47","retained_native46","retained_native45"][i]]:expected};
 eq(D.input,expected,"whole descriptor equals exact four-map expansion without reading payloads");
 const roles=[],unique=new Map();
 function walk(n,path){
  for(const[k,v]of Object.entries(n)){
   if(k==="schema")continue;
   if(k==="documents"||k.endsWith("_documents"))for(const[r,p]of Object.entries(v)){roles.push({path:path+"."+k+"."+r,pin:p});const old=unique.get(p.git_blob);if(old&&!H.equal(old,p))throw Error("conflicting descriptor pin");unique.set(p.git_blob,p);}
   else if(/^retained_native[0-9]+$/.test(k))walk(v,path+"."+k);
   else throw Error("unexpected descriptor key "+path+"."+k);
  }
 }
 walk(D.input,"input");
 const pins=[...unique.values()],counts={role_occurrences:roles.length,unique_documents:pins.length,unique_bytes:pins.reduce((n,p)=>n+p.bytes,0),largest_document_bytes:Math.max(...pins.map(p=>p.bytes)),current_documents:Object.keys(D.input.documents).length,map_documents:D.source_input_maps.length};
 eq(counts,{role_occurrences:352,unique_documents:349,unique_bytes:74959209,largest_document_bytes:4086092,current_documents:37,map_documents:4},"independently derive complete descriptor dimensions");
 eq([D.counts,I.hydration.counts],[counts,counts],"final recipe counts and interface literal");
 eq(I.hydration.raw_terminal_field,D.retained_raw_document_map,"exact terminal historical raw-map field");
 ok(W.hydrator.raw.includes('await Promise.all(Array.from({length:4},()=>worker()));'),"helper uses four immutable-read workers");
 ok(W.hydrator.raw.includes('H.equal(H.textPin(w.raw),pin)')&&W.hydrator.raw.includes('H.equal(w.pin,pin)'),"helper independently checks all whole immutable identities");
 ok(W.hydrator.raw.includes('input:assemble(view.descriptor.input)')&&W.hydrator.raw.includes('callbackReads!==view.counts.unique_documents'),"helper returns exact input with complete deduplicated-read count");
 ok(!/\b(?:eval|Function|observeFinite196Native48|validateFinite196Native48Adoption|buildFinite196Native48Adoption)\s*\(/.test(W.hydrator.raw),"read-only helper contains no adopter/observer/validator/eval call");
 eq(I.hydration.descriptor_projection_checks,W.hydration_checks.pin,"exact author descriptor-only check");
 eq(I.execution_by_author,{current_metadata_inspector_only:true,observer:0,adopter:0,validator:0,retained_validator:0,native:0,source:0,type:0,provider:0,original_endpoints:0,refs:0,output_records_built:0},"complete no-subject-entry interface");
 eq(I.global_status,{original196:"OPEN",unrestricted_all_N_DFA:"OPEN"},"global status remains open");
 eq([A.source,A.bindings,A.input_map,A.interface,A.static_checks,A.comparisons,A.findings,A.actual_adopter_invocations],[W.source.pin,W.bindings.pin,W.inputmap.pin,W.interface.pin,W.static_checks.pin,1852,[],0],"exact final delivery release");
 const paths=[...A.entries,...AP.entries];
 eq([A.entries.length,AP.entries.length,new Set(paths.map(x=>x.path)).size],[19,3,22],"all22 unique author delivery paths");
 for(let k=0;k<paths.length;k++)eq(W["delivery"+k].pin,paths[k].pin,"whole author placement identity "+paths[k].path);
 const findings=checks.filter(r=>!r.pass);
 return{schema:"P196_FRONTIER_NATIVE48_ADOPTER_FINAL_INTERFACE_JOIN_V1",subject:{source:W.source.pin,bindings:W.bindings.pin,input_map:W.inputmap.pin,inverse:W.inverse.pin,interface:W.interface.pin},comparisons:checks.length,checks,findings,counts,execution:{actual_hydration:0,current_or_retained_validator:0,current_or_retained_builder:0,observer:0,native:0,original_endpoint:0,ref_mutation:0}};
}
