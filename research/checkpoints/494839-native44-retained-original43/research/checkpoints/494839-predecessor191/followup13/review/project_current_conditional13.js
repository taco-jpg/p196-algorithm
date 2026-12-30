function projectCurrentConditional13(I,H){
 const clone=x=>JSON.parse(JSON.stringify(x));
 function canonical(x){if(Array.isArray(x))return x.map(canonical);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]));return x;}
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b)),checks=[];
 function ck(label,pass){checks.push({label,pass:!!pass});}
 const b=I.baseline.value,rr=I.rows.value,result=I.result.value,auth=I.auth.value,loc=I.locators.value,custody=I.custody.value,bindings=I.bindings.value;
 for(const [k,d] of Object.entries(I))if(d&&d.pin&&typeof d.text==="string")ck("input-three-pin:"+k,eq(H.pin(d.text),d.pin));
 const priorModules=b.prerequisite_native33_subjects.map(x=>x.module);
 ck("nine-unique-prerequisites",priorModules.length===9&&new Set(priorModules).size===9);
 ck("fourteen-available-rows",rr.rows.length===14&&rr.selected_count===14);
 const selected=priorModules.map(m=>rr.rows.find(x=>x.module===m));
 ck("exact-nine-rows-present",selected.every(Boolean));
 if(!selected.every(Boolean))return{status:"BLOCKED",checks};
 for(let i=0;i<selected.length;i++){
  const row=selected[i],m=row.module,old=b.prerequisite_native33_subjects[i],r=result.subjects.find(x=>x.module===m),a=auth.successes.find(x=>x.module===m),l=loc.objects.find(x=>x.module===m);
  ck("all-three-original-records:"+m,!!r&&!!a&&!!l);if(!r||!a||!l)continue;
  ck("exact-source:"+m,eq(row.source,old.source)&&eq(row.source,r.source)&&eq(row.source,a.source)&&eq(row.source,l.source)&&r.source_git_blob===row.source.git_blob);
  ck("original-process-pass:"+m,r.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"&&row.original_status===r.status&&a.original_status===r.status&&l.original_status===r.status);
  ck("exact-raw-identity:"+m,eq(row.object,r.object)&&eq(row.object,a.raw_object)&&eq(row.object,l.raw_object));
  ck("whole-execution-preserved:"+m,eq(row.original_execution,r.execution)&&eq(row.original_execution,a.original_execution)&&eq(row.original_execution,l.original_execution));
  ck("whole-axioms-preserved:"+m,eq(row.printed_axioms,r.axioms)&&eq(row.printed_axioms,a.printed_axioms)&&eq(row.printed_axioms,l.printed_axioms));
  ck("exact-print-ownership:"+m,eq(row.printed_axioms.map(x=>x.declaration),old.printed_declarations));
  ck("exact-original-imports:"+m,eq(rr.original_import_lists[m],old.imports)&&eq(rr.original_import_lists[m],b.imports[m]));
  ck("gzip-identity:"+m,eq(row.transport.pin,a.compressed)&&eq(row.transport.pin,l.compressed)&&eq(row.transport.pin,l.transport.pin));
  ck("committed-path:"+m,row.transport.retained_commit===custody.commit&&row.transport.retained_commit===l.transport.retained_commit&&row.transport.retained_path===l.transport.retained_path&&row.transport.retained_path.startsWith(custody.prefix+"/objects/"));
  ck("delegated-gzip-readback:"+m,row.committed_gzip_readback_completed===true&&l.transport.committed_full_binary_readback===true);
  ck("current-result-authentication:"+m,eq(row.original_result,I.result.pin)&&eq(row.transport.authentication,I.auth.pin)&&eq(row.transport.custody_manifest,custody.manifest));
  ck("all-current-run-identity:"+m,row.original_run_id===auth.run_id&&row.original_run_attempt===auth.run_attempt&&row.original_job_id===auth.job_id&&row.original_head_sha===auth.head);
  ck("whole-toolchain-record:"+m,eq(row.original_toolchain,result.toolchain));
  ck("qualified-forward-preserved:"+m,eq(row.historical_qualified_forward_preserved,result.qualified_forward_original));
  ck("prior-subject-history:"+m,row.prior_subject_history.module===m&&eq(row.prior_subject_history.current_source,old.source)&&row.prior_subject_history.prior_status===old.prior_status&&row.prior_subject_history.verification_kind===old.verification_kind&&eq(row.prior_subject_history.original_native195_record,old.original_native195_record));
  ck("new-original-kind:"+m,row.original_verification_kind===r.verification_kind);
  ck("raw-install-remains-pending:"+m,row.bounded_gzip_and_raw_verification_required===true&&row.raw_decode_status==="PENDING_REQUIRED_BEFORE_THIS_INSTALLATION"&&row.raw_verification_completed===false&&a.installed===false&&l.installed===false);
  ck("no-source-replay-or-promotion:"+m,row.source_changed===r.source_changed&&row.source_changed===a.source_changed&&row.source_changed===l.source_changed&&row.new_compile_requested===false&&row.proof_replay_requested===false&&row.canonical_acceptance===false&&row.ledger_adoption===false);
 }
 const out=clone(b),amended=new Map(I.amendmentIndex.value.sources.map(x=>[x.module,x]));
 out.schema="p196-through45-conditional13-current-source-original-projection-v1";
 out.status="CONDITIONAL_SOURCE_PROJECTION_NINE_ORIGINALS_AUTHENTICATED_RAW_INSTALL_PENDING";
 out.ready=false;
 out.baseline_inventory=I.baseline.pin;
 out.baseline_source_index=b.source_index;
 out.source_index=I.bindings.pin;
 out.mathematical_source_peer=b.closed_source_peer;
 out.closed_source_peer=I.amendmentPeer.pin;
 out.source_amendment_index=I.amendmentIndex.pin;
 out.scope={new_followup_sources:13,new_followup_prints:78,authenticated_native33_prerequisites:9,native33_raw_install_pending:9,previous_original_imports:153,existing_original_imports:162,accepted191_originals:104,prior_other_originals:49,native33_other_originals:9,other_originals:58,total_transitive_modules:175,excluded_new_Conclusion:1,omitted_native33_subjects:24};
 out.subjects=b.subjects.map(s=>{
  const x=clone(s),a=amended.get(s.module),current=bindings.subjects.find(t=>t.module===s.module);
  ck("current-subject-binding:"+s.module,!!current&&eq(current.source,a?a.after:s.source));
  if(a){ck("amendment-original-binding:"+s.module,eq(a.before,s.source));x.source=clone(a.after);x.prior_source=clone(s.source);x.status="SOURCE_INFERRED_NOT_INVOKED";x.source_peer=I.amendmentPeer.pin;x.source_amendment={kind:"PREVENTIVE_EXPLICIT_UNFOLD",original_source:s.source,insertions:a.explicit_unfold_insertions,observed_failure:false,native_invocations:0};}
  ck("subject-imports-preserved:"+s.module,eq(x.imports,s.imports));
  ck("subject-prints-preserved:"+s.module,eq(x.source_print_commands,s.source_print_commands)&&eq(x.axiom_commands,s.axiom_commands));
  return x;
 });
 out.prerequisite_native33_subjects=b.prerequisite_native33_subjects.map((s,i)=>({...clone(s),inventory_snapshot_status:s.status,status:"AUTHENTICATED_ORIGINAL_RAW_REUSE_PENDING",current_verification_status:"ORIGINAL_PROCESS_AXIOM_GLOBAL_RECORDS_AUTHENTICATED",original_native33_status:selected[i].original_status,original_native33_result:I.result.pin,raw_verification_status:"PENDING_REQUIRED_BEFORE_INSTALL"}));
 out.prerequisite_status="All nine exact-source Native33 process/axiom/global records and committed gzip custody metadata are authenticated. Bounded raw identity verification remains mandatory before installation. Custody peer/reference publication is not promoted by this projection.";
 out.prerequisite_future_bindings=selected.map(row=>({module:row.module,source:clone(row.source),object:clone(row.object),native33_order:b.prerequisite_native33_subjects.find(x=>x.module===row.module).order,status:"BOUND_EXACT_NATIVE33_ORIGINAL_RAW_PENDING",original_receipt:{result:I.result.pin,authentication:I.auth.pin,custody_handoff:I.custody.pin,object_locators:I.locators.pin,reusable_rows:I.rows.pin,row_selector:{field:"rows",module:row.module}},raw_verification_status:row.raw_decode_status}));
 out.conditional_after_receipts={activation_ready:false,condition:"All nine successful originals are now bound. Future controls must retain original qualification and perform bounded gzip/raw identity verification before installation; independent custody/control publication remains separately owned.",subjects:13,original_imports:162,accepted191_originals:104,other_originals:58,total_modules:175,new_prints:78,objects_materialized_by_this_projection:0};
 out.native33_original_records=clone(selected);
 out.native33_original_import_lists=Object.fromEntries(priorModules.map(m=>[m,clone(rr.original_import_lists[m])]));
 out.native33_receipt_basis={result:I.result.pin,authentication:I.auth.pin,custody_handoff:I.custody.pin,object_locators:I.locators.pin,reusable14_rows:I.rows.pin};
 out.native33_custody_status={commit:custody.commit,tree:custody.tree,sole_parent:custody.sole_parent,prefix:custody.prefix,status:custody.status,reference_publication:loc.reference_publication,raw_reuse:clone(custody.raw_reuse),delegated_payload_scope:"Runtime verified committed gzip bytes. This metadata projection acquires/decodes no payload and does not independently reopen that scope."};
 out.native33_status_snapshot=b.native33_status_snapshot.map(s=>{const r=result.subjects.find(x=>x.module===s.module);return{...clone(s),inventory_snapshot_status:s.status,status:r.status,current_verification_status:r.status,original_result:I.result.pin};});
 out.source_amendment_qualification={changed_subjects:9,unchanged_subjects:4,status:"SOURCE_INFERRED_NOT_INVOKED",observed_Through45_failures:0,Through45_invocations:0};
 out.metadata_only=true;
 ck("old-foundation104-exact",JSON.stringify(out.foundation_original_records)===JSON.stringify(b.foundation_original_records)&&out.foundation_original_records.length===104);
 ck("old-other49-exact",JSON.stringify(out.other_original_records)===JSON.stringify(b.other_original_records)&&out.other_original_records.length===49);
 ck("old-qualification-exact",eq(out.inherited_original_qualification,b.inherited_original_qualification));
 ck("original-controls-unmodified",eq(out.controls,b.controls));
 ck("exact-nine-added-records",eq(out.native33_original_records,selected)&&out.native33_original_records.length===9);
 ck("unchanged-import-map",eq(out.imports,b.imports));
 ck("unchanged-orders",eq(out.new_source_build_order,b.new_source_build_order)&&eq(out.transitive_import_topological_order,b.transitive_import_topological_order));
 ck("unchanged-reachability",eq(out.reachability_witnesses,b.reachability_witnesses));
 ck("unchanged-endpoint-premises",eq(out.conditional_proof_scope,b.conditional_proof_scope)&&out.endpoint===b.endpoint&&out.root_module===b.root_module);
 ck("excluded-cones-unchanged",eq(out.excluded,b.excluded));
 ck("thirteen-subjects78prints",out.subjects.length===13&&out.subjects.reduce((n,s)=>n+s.source_print_commands.length,0)===78);
 const originals=[...out.foundation_original_records,...out.other_original_records,...out.native33_original_records],nodes=out.subjects.map(x=>x.module).concat(originals.map(x=>x.module)),positions=new Map(out.transitive_import_topological_order.map((m,i)=>[m,i]));
 ck("162-unique-originals",originals.length===162&&new Set(originals.map(x=>x.module)).size===162);
 ck("175-disjoint-graph-nodes",nodes.length===175&&new Set(nodes).size===175&&Object.keys(out.imports).length===175);
 for(const m of nodes){ck("topological-node:"+m,positions.has(m));for(const dep of out.imports[m])ck("topological-edge:"+m+"<-"+dep,out.external.includes(dep)||(positions.has(dep)&&positions.get(dep)<positions.get(m)));}
 const seen=new Set(),visit=m=>{if(seen.has(m)||out.external.includes(m))return;seen.add(m);for(const dep of out.imports[m])visit(dep);};visit(out.root_module);
 ck("minimal-root-closure175",seen.size===175&&nodes.every(m=>seen.has(m)));
 const ops=[];
 for(const key of new Set([...Object.keys(b),...Object.keys(out)]))if(!eq(b[key],out[key]))ops.push({key,before_exists:Object.prototype.hasOwnProperty.call(b,key),before:b[key]===undefined?null:b[key],after_exists:Object.prototype.hasOwnProperty.call(out,key),after:out[key]===undefined?null:out[key]});
 const reverse=clone(out);for(const op of ops.slice().reverse()){if(op.before_exists)reverse[op.key]=clone(op.before);else delete reverse[op.key];}
 ck("exact-whole-inverse",JSON.stringify(reverse)===JSON.stringify(b));
 const forward=clone(b);for(const op of ops){if(op.after_exists)forward[op.key]=clone(op.after);else delete forward[op.key];}
 ck("exact-whole-forward",JSON.stringify(forward)===JSON.stringify(out));
 return{status:checks.every(x=>x.pass)?"PASS":"BLOCKED",projection:out,inverse:{schema:"p196-conditional13-current-whole-inverse-v1",baseline:I.baseline.pin,operations:ops},comparison:{schema:"p196-conditional13-current-metadata-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"BLOCKED",counts:{checks:checks.length,subjects:13,prior_originals:153,added_originals:9,total_originals:162,graph:175,prints:78,whole_inverse_operations:ops.length},checks,selected_modules:priorModules,excluded_other_successes:rr.rows.filter(x=>!priorModules.includes(x.module)).map(x=>x.module),qualification:{payload_reads:0,raw_decompressions:0,raw_installs:0,new_source_or_native_invocations:0,canonical_acceptance:false,controller_or_restoration_freeze:false}}};
}