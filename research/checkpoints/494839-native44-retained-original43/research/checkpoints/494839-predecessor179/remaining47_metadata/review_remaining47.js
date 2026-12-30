function reviewRemaining47(I,H){
 const C=x=>Array.isArray(x)?x.map(C):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,C(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(C(a))===JSON.stringify(C(b));
 const clone=x=>JSON.parse(JSON.stringify(x));
 const three=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const checks=[],details={subjects:[],originals:[],inverse:[],graph:[],unchanged_fields:[],input_pins:[]};
 const ck=(id,ok,detail)=>checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});
 const B=I.baseline.value,R=I.current.value,K=I.contract.value,X=I.inverse.value;
 const O=I.result.value,A=I.authentication.value,L=I.locators.value,M=I.custody.value,P=I.publication.value;
 const S=I.inventory.value,D=I.diagnosed_index.value,E=I.overlay_index.value,F=I.originals_projection.value;
 for(const [name,r] of Object.entries(I.inputs)){ck("input_pin."+name,eq(H.pin(r.text),r.pin));details.input_pins.push({name,pin:r.pin});}
 ck("current_pin",eq(I.current.pin,X.current));ck("baseline_pin",eq(I.baseline.pin,X.baseline));
 ck("current_serialization",JSON.stringify(R,null,2)+"\n"===I.current.text);
 ck("baseline_serialization",JSON.stringify(B,null,2)+"\n"===I.baseline.text);
 ck("nineteen_operations",X.operations.length===19);
 const fields=["schema","status","source_checkpoint","source_checkpoint_note","source_checkpoint_provenance","baseline_restoration","source_packet","scope","subjects","original_objects","source_reviews","stage_needs","method","qualification","history","execution","prior_native65_verification","native65_metadata_bindings","selected_native65_modules"];
 ck("exact_changed_fields",eq(X.operations.map(o=>o.field),fields));
 const forward=clone(B),backward=clone(R);
 for(const op of X.operations){
  ck("inverse_old_presence."+op.field,Object.hasOwn(B,op.field)===op.old_present);
  ck("inverse_new_presence."+op.field,Object.hasOwn(R,op.field)===op.new_present);
  ck("inverse_old_value."+op.field,eq(op.old_present?B[op.field]:null,op.old));
  ck("inverse_new_value."+op.field,eq(op.new_present?R[op.field]:null,op.new));
  if(op.new_present)forward[op.field]=clone(op.new);else delete forward[op.field];
  if(op.old_present)backward[op.field]=clone(op.old);else delete backward[op.field];
  details.inverse.push({field:op.field,old_present:op.old_present,new_present:op.new_present,old:op.old,new:op.new});
 }
 ck("whole_forward_bytes",JSON.stringify(forward,null,2)+"\n"===I.current.text);
 ck("whole_inverse_bytes",JSON.stringify(backward,null,2)+"\n"===I.baseline.text);
 for(const field of Object.keys(B).filter(k=>!fields.includes(k))){
  ck("unchanged."+field,eq(R[field],B[field]));
  details.unchanged_fields.push({field,before:B[field],after:R[field]});
 }
 ck("scope_contract",eq(R.scope,K.scope));
 ck("scope_exact",eq(Object.values(R.scope).slice(0,6),[47,73,50,23,120,313]));
 ck("ready_false",R.ready===false);ck("schema_status",R.schema===K.restoration_schema&&R.status===K.restoration_status);
 ck("fixture35",R.required_synthetic_cases===35&&R.required_synthetic_cases===K.required_synthetic_cases);
 ck("no_historical_selected",eq(R.selected_official_modules,[]));
 ck("checkpoint_base_only",R.source_checkpoint===K.source_checkpoint&&R.source_checkpoint_provenance.role==="BASE_ONLY");
 ck("checkpoint_history",eq(R.source_checkpoint_provenance.original_checkpoint_history,B.source_checkpoint_provenance));
 ck("baseline_descriptor",eq(R.baseline_restoration,I.baseline.pin));
 ck("source_packet_prior",eq(R.source_packet.complete_prior_packet,B.source_packet));
 ck("source_packet_diagnosed",eq(R.source_packet.diagnosed33_source_index,I.diagnosed_index.pin)&&eq(R.source_packet.diagnosed33_peer,I.diagnosed_peer.pin));
 ck("source_packet_inferred",eq(R.source_packet.source_inferred_overlay_index,I.overlay_index.pin)&&eq(R.source_packet.source_inferred_overlay_peer,I.overlay_peer.pin));
 ck("source_packet_contract",eq(R.source_packet.consumer_contract,I.contract.pin));
 ck("old_other_five",eq(R.original_objects.slice(0,5),B.original_objects)&&B.original_objects.length===5);
 ck("fifty_foundations",R.foundation_bundle.selected.length===50);
 const bs=new Map(B.subjects.map(x=>[x.module,x])),os=new Map(O.subjects.map(x=>[x.module,x]));
 const ks=new Map(K.subject_source_constants.map(x=>[x.module,x]));
 const ds=new Map(D.files.map(x=>[x.module,x])),es=new Map(E.files.map(x=>[x.module,x]));
 const statuses=O.subjects.reduce((a,x)=>(a[x.status]=(a[x.status]||0)+1,a),{});
 ck("original65_partition",eq(statuses,{OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS:18,OFFICIAL_COMPILE_FAILED:33,BLOCKED_BY_FAILED_SUBJECT:14}));
 ck("original51_invocations",O.native_invocations===51);
 ck("all_original_plan65",B.subjects.length===65&&O.subjects.length===65&&os.size===65&&bs.size===65);
 const expectedSubjects=B.subjects.filter(x=>os.get(x.module).status!=="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS").map(x=>x.module);
 ck("current_filtered_order",eq(R.subjects.map(x=>x.module),expectedSubjects));
 ck("inventory_whole_subjects",eq(S.subjects,R.subjects));ck("inventory_imports",eq(S.imports,R.imports));
 ck("inventory_order",eq(S.build_order,expectedSubjects));ck("inventory_scope",eq(S.scope,R.scope));ck("inventory_external",eq(S.external,R.external));
 let diagnosed=0,inferred=0,unchanged=0,printed=0;
 for(const s of R.subjects){
  const old=bs.get(s.module),o=os.get(s.module),k=ks.get(s.module),t=I.sources[s.module].text;
  ck("subject_source_pin."+s.module,eq(H.pin(t),s.source));
  ck("subject_contract."+s.module,eq(s.source,k.source)&&eq(s.previous_source,k.previous_source)&&s.prior_status===k.prior_status&&s.source_changed===k.source_changed&&s.segment===k.segment);
  ck("subject_old_full_source."+s.module,eq(s.previous_source,old.source));
  ck("subject_original_whole_record."+s.module,eq(s.prior_native65_original_record,o));
  ck("subject_original_result."+s.module,eq(s.prior_native65_result,I.result.pin));
  ck("subject_uninvoked."+s.module,s.current_verification_status==="NOT_INVOKED");
  ck("subject_imports_preserved."+s.module,eq(s.imports,old.imports)&&eq(s.imports,R.imports[s.module]));
  ck("subject_printers_preserved."+s.module,eq(s.axiom_commands,old.axiom_commands)&&eq(s.source_print_commands,old.source_print_commands)&&eq(s.planned_fully_qualified_print_commands,old.planned_fully_qualified_print_commands));
  const imports=[...t.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
  const prints=[...t.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
  const namespace=t.match(/^namespace\s+(\S+)/m)?.[1];
  const fullPrints=prints.map(p=>p.startsWith("W20ScalarT240.")?p:namespace+"."+p);
  ck("subject_headers."+s.module,eq(imports,s.imports));
  ck("subject_source_prints."+s.module,eq(prints.map(p=>"#print axioms "+p),s.source_print_commands));
  ck("subject_print_qualification."+s.module,eq(fullPrints,s.axiom_commands)&&eq(fullPrints.map(p=>"#print axioms "+p),s.planned_fully_qualified_print_commands));
  ck("subject_physical_path."+s.module,s.stored_source==="source/"+s.module.replaceAll(".","/")+".lean.txt");
  printed+=prints.length;
  if(o.status==="OFFICIAL_COMPILE_FAILED"){
   diagnosed++;const d=ds.get(s.module);
   ck("diagnosed33_source."+s.module,!!d&&eq(d.source,s.source)&&eq(d.previous_source,old.source));
   ck("diagnosed33_status."+s.module,s.status==="DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED"&&s.source_changed===true);
   ck("diagnosed33_peer."+s.module,eq(s.source_peer,I.diagnosed_peer.pin)&&eq(s.source_comparison,I.diagnosed_peer.value.comparison));
   ck("diagnosed33_whole_history."+s.module,eq(s.source_repair_history.diagnostic_record,d)&&eq(d.original_execution,o.execution));
   ck("diagnosed33_no_success_reclassification."+s.module,o.execution.returncode!==0&&s.source_repair_history.kind==="OBSERVED_ORIGINAL_COMPILE_FAILURE_PROOF_ONLY_REPAIR");
  }else if(s.source_changed){
   inferred++;const e=es.get(s.module);
   ck("inferred_five_names."+s.module,/LateCutStep(56|57|58|59|60)$/.test(s.module));
   ck("inferred_source."+s.module,!!e&&eq(three(e),s.source)&&eq(e.previous_source,old.source));
   ck("inferred_status."+s.module,s.status==="SOURCE_INFERRED_NOT_ORIGINALLY_INVOKED"&&o.status==="BLOCKED_BY_FAILED_SUBJECT"&&o.execution===undefined);
   ck("inferred_peer."+s.module,eq(s.source_peer,I.overlay_peer.pin)&&eq(s.source_comparison,I.overlay_peer.value.comparison));
   ck("inferred_whole_history."+s.module,eq(s.source_repair_history.overlay_record,e)&&s.source_repair_history.original_diagnostic==="NONE; original module was blocked");
  }else{
   unchanged++;ck("unchanged_blocked."+s.module,eq(s.source,old.source)&&s.status==="UNCHANGED_PREVIOUSLY_BLOCKED_CURRENT_NOT_INVOKED"&&o.status==="BLOCKED_BY_FAILED_SUBJECT");
   ck("unchanged_prior_peer."+s.module,eq(s.source_peer,old.source_peer));
  }
  details.subjects.push({module:s.module,source_text:t,baseline_record:old,current_record:s,original_result:o,contract_record:k,source_header:{imports,namespace,prints,fully_qualified_prints:fullPrints}});
 }
 ck("current_partition",diagnosed===33&&inferred===5&&unchanged===9&&R.subjects.length===47&&printed===313);
 const successes=B.subjects.filter(x=>os.get(x.module).status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS");
 ck("selected18_sorted",eq(R.selected_native65_modules,successes.map(x=>x.module).sort())&&eq(R.selected_native65_modules,K.selected_native65_modules));
 ck("projected_original18",eq(F.originals,R.original_objects.slice(5))&&eq(F.selected_native65_modules,R.selected_native65_modules)&&eq(F.consumer_contract,I.contract.pin));
 const am=new Map(A.successful_originals.map(x=>[x.module,x])),lm=new Map(L.objects.map(x=>[x.module,x])),mm=new Map(M.files.map(x=>[x.path,x]));
 ck("auth_locator18",am.size===18&&lm.size===18&&R.original_objects.length===23);
 for(let j=0;j<successes.length;j++){
  const planned=successes[j],o=os.get(planned.module),a=am.get(planned.module),l=lm.get(planned.module),v=R.original_objects[5+j];
  ck("append_order."+v.module,v.module===planned.module);
  ck("append_original_pass."+v.module,o.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"&&o.execution.returncode===0&&a.original_status===o.status&&l.original_status===o.status&&v.qualification===o.status);
  ck("append_source."+v.module,eq(v.source,planned.source)&&eq(v.source,o.source)&&eq(v.source,a.source)&&eq(v.source,l.source));
  ck("append_raw."+v.module,eq(v.object,o.object)&&eq(v.raw_object,o.object)&&eq(a.raw_object,o.object)&&eq(l.raw_object,o.object));
  ck("append_costs."+v.module,eq(v.execution,o.execution)&&eq(a.execution,o.execution)&&eq(l.execution,o.execution));
  ck("append_full_auth."+v.module,eq(v.native65_authentication_record,a));
  ck("append_full_locator."+v.module,eq(v.native65_original_locator,l));
  ck("append_axioms."+v.module,eq(v.axioms,a.axioms)&&eq(l.axioms,a.axioms)&&eq(a.expected_commands,planned.axiom_commands));
  ck("append_gzip."+v.module,v.transport.kind==="gzip"&&eq(v.transport.pin,a.compressed)&&eq(v.transport.pin,three(l.transport)));
  ck("append_custody."+v.module,v.transport.retained_commit===P.commit&&v.transport.retained_path===L.owned_prefix+"/"+l.transport.path);
  ck("append_custody_descriptors."+v.module,eq(v.transport.custody_manifest,I.custody.pin)&&eq(v.transport.object_locators,I.locators.pin)&&eq(v.transport.root_publication,I.publication.pin));
  ck("append_raw_install_gate."+v.module,v.raw_installation_requirement===K.raw_installation_gate&&v.canonical_acceptance===false&&v.ledger_adoption===false);
  for(const [path,pin]of [[l.transport.path,v.transport.pin],[l.source_path,planned.source],[l.process_path,l.process_pin],[l.stdout_path,l.stdout],[l.stderr_path,l.stderr],[l.envelope_path,l.envelope]]){
   const leaf=mm.get(path);ck("custody_member."+v.module+"."+path,!!leaf&&eq(three(leaf),pin));
  }
  details.originals.push({module:v.module,original_plan:planned,original_result:o,authentication:a,locator:l,current_append_record:v});
 }
 const originals=[...R.foundation_bundle.selected.map(x=>x.module),...R.original_objects.map(x=>x.module)];
 const all=[...originals,...R.subjects.map(x=>x.module)],universe=new Set(all);
 ck("73_originals",originals.length===73&&new Set(originals).size===73);
 ck("120_disjoint_nodes",all.length===120&&universe.size===120&&Object.keys(R.imports).length===120);
 ck("original_module_inventory",eq(new Set(S.original_modules).size,73)&&eq([...S.original_modules].sort(),[...originals].sort()));
 const ready=new Set(originals);
 for(const s of R.subjects){ck("compile_topological."+s.module,s.imports.every(x=>ready.has(x)||R.external.includes(x)));ready.add(s.module);}
 for(const [module,imports] of Object.entries(R.imports)){ck("graph_edges."+module,universe.has(module)&&imports.every(x=>universe.has(x)||R.external.includes(x)));details.graph.push({module,imports,classification:originals.includes(module)?"RETAINED_ORIGINAL":"CURRENT_UNINVOKED_SUBJECT"});}
 const visited=new Set(),visit=m=>{if(visited.has(m)||R.external.includes(m))return;visited.add(m);for(const n of R.imports[m]||[])visit(n);};
 R.subjects.forEach(s=>visit(s.module));ck("full_reachable120",visited.size===120&&all.every(m=>visited.has(m)));
 ck("prior65_whole_results",eq(R.prior_native65_verification.complete_original_subject_results,O.subjects));
 ck("prior65_whole_authentication",eq(R.prior_native65_verification.complete_original_authentication,A));
 ck("prior65_whole_plan",eq(R.prior_native65_verification.complete_original_subject_plan,B.subjects));
 for(const [key,value]of Object.entries(K.prior_descriptor_required_bindings))ck("prior65_contract."+key,eq(R.prior_native65_verification[key],value));
 ck("prior65_counts",eq(R.prior_native65_verification.original_counts,K.original_result_counts));
 ck("prior65_custody_peer",eq(R.prior_native65_verification.custody_peer,I.custody_peer.pin));
 ck("prior65_qualifications",eq(R.prior_native65_verification.source_scope_qualification,K.qualifications));
 ck("metadata_bindings",eq(R.native65_metadata_bindings,K.metadata_bindings)&&eq(F.metadata_bindings,K.metadata_bindings));
 for(const b of K.metadata_bindings){ck("staged_metadata."+b.name,eq(b.pin,I.bound_metadata[b.name].pin));ck("staged_safe_path."+b.name,b.path.startsWith("gate/")&&!b.path.includes(".."));}
 const history=I.acquisition.value;
 ck("one_original_acquisition",history.original_GitHub_artifact_acquisitions===1&&P.original_GitHub_artifact_acquisitions===1);
 ck("two_same_reference_materializations",history.file_reference_materialization_requests===2&&P.file_reference_materialization_requests===2&&history.continuation.source.includes("same reusable file reference"));
 ck("first_log_unknown",history.first_log_outcome==="UNKNOWN_TRANSPORT_CLOSED_NO_CONTENT"&&P.first_log_outcome===history.first_log_outcome);
 ck("ENOSPC_history",history.first_materialization.status==="ENOSPC_PARTIAL_PRESERVED"&&history.first_materialization.actual_preserved_partial_bytes===history.continuation.range_start);
 ck("prior103_unchanged",eq(R.prior_native103_unknown,B.prior_native103_unknown)&&R.prior_native103_unknown.original_outcome==="UNKNOWN"&&R.prior_native103_unknown.original_outcome_reclassified===false);
 ck("custody_reference_exact",P.commit===K.prior_descriptor_required_bindings.custody.commit&&P.tree===K.prior_descriptor_required_bindings.custody.tree&&P.sole_parent===M.sole_parent&&P.owned_prefix===L.owned_prefix);
 ck("custody_peer_reference",I.custody_peer.value.commit===P.commit&&I.custody_peer.value.status==="PASS_WITH_EXPLICIT_DELEGATED_BINARY_SCOPE");
 ck("custody_gzip_delegation_preserved",I.custody_peer.value.delegated_scope.owner==="runtime_setup"&&I.custody_peer.value.delegated_scope.new_binary_or_transport_decodes===0);
 ck("review_pin_flat",R.source_reviews.every(p=>Object.keys(p).sort().join(",")==="bytes,git_blob,sha256"));
 ck("reviews_exact",eq(R.source_reviews,[...B.source_reviews,I.diagnosed_peer.pin,I.overlay_peer.pin]));
 ck("stage_current_sources",eq(R.stage_needs.current_sources,R.subjects.map(s=>({module:s.module,source:s.source,path:s.stored_source}))));
 ck("stage_compile_order",eq(R.stage_needs.compile_order,expectedSubjects));
 ck("stage_counts",R.stage_needs.current_source_count===47&&R.stage_needs.new_source_axiom_commands===313&&R.stage_needs.required_synthetic_cases===35);
 ck("stage_selectors",eq(R.stage_needs.selected_native65_modules,R.selected_native65_modules)&&eq(R.stage_needs.selected_official_modules,[]));
 ck("inert_stage_slots",R.stage_needs.branch===null&&R.stage_needs.workflow===null&&R.stage_needs.owned_prefix===null&&R.stage_needs.candidate_readiness_and_root_activation==="PENDING");
 ck("complete_old_history",eq(R.history.complete_previous_history,B.history));
 ck("old_configuration_history",eq(R.history.complete_previous_configuration,{source_checkpoint:B.source_checkpoint,source_packet:B.source_packet,scope:B.scope,stage_needs:B.stage_needs,method:B.method,qualification:B.qualification,execution:B.execution}));
 ck("execution_zero",R.execution.metadata_projection_only===true&&Object.entries(R.execution).filter(([k])=>k!=="metadata_projection_only").every(([,v])=>v===0));
 return{schema:"p196-independent-native47-full-metadata-comparison-v1",status:checks.every(x=>x.pass)?"PASS_METADATA_ONLY":"BLOCKED",counts:{checks:checks.length,subjects:47,originals:73,old_originals_preserved:55,new_originals:18,graph_nodes:120,prints:313,whole_inverse_fields:19},checks,details,actions:{payload_reads:0,binary_decodes:0,original_endpoint_calls:0,native_invocations:0,fixtures:0,ref_mutations:0},qualification:"This review checks exact retained metadata and current source headers. Original binary verification remains Runtime's qualified custody scope; bounded gzip/raw installation remains mandatory. CP174 is bound only as the exact BASE_ONLY contract; no new source-commit membership is claimed."};
}
