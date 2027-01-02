function joinNative42RootHistory(d,H){
 const checks=[],findings=[],ok=(name,value)=>{const pass=!!value;checks.push({name,pass});if(!pass)findings.push({check:name});},eq=(a,b)=>H.equal(a,b),J=x=>JSON.parse(x.raw);
 for(const[k,v]of Object.entries(d))ok("Whole immutable wrapper "+k,eq(H.textPin(v.raw),v.pin));
 const p=J(d.plan),i=J(d.interface),m=J(d.manifest),z=J(d.zero_custody),t=J(d.transport_receipt),tr=J(d.transport_result),te=J(d.transport_envelope),peer=J(d.control_peer),rel=J(d.release),g=J(d.prior_gate_receipt),f=J(d.original_failure),original=J(d.original_result),inv=J(d.original_inventory);
 ok("Exact unbound source retained",d.source.pin.git_blob==="20acade9ab334f8b2b80c4988267f5f2600889fd");
 ok("Exact unbound plan retained",d.plan.pin.git_blob==="1e576b9510ee1569b95b1bacb735123295f2e6e0");
 ok("Unbound interface subjects",eq(i.source,d.source.pin)&&eq(i.plan,d.plan.pin));
 ok("Observer exact plan literal",d.source.raw.includes("const EXPECTED_PLAN="+JSON.stringify(d.plan.pin)+";"));
 for(const path of p.unbound_fields){let v=p;for(const k of path.split("."))v=v[k];ok("No current binding applied "+path,v===null);}
 ok("Native41 Root closed no-entry status",z.schema==="P196_ROOT_NATIVE41_PRE_SOURCE_FAILURE_CUSTODY_V1"&&z.status==="CLOSED_ORIGINAL_NO_SOURCE_OR_TYPE_ENTRY");
 ok("Native41 Root origin",z.origin.run===53289161123&&z.origin.job===165029389202&&z.origin.head==="760eb845c3f6718937ae1630773763734cc45d65"&&z.origin.attempt===1&&z.origin.run_number===1);
 ok("Native41 complete original result",eq(z.original_result,d.original_result.pin)&&eq(original.inventory,d.original_inventory.pin));
 ok("Native41 complete original inventory",eq(z.original_inventory,d.original_inventory.pin)&&eq(z.all_original_files,inv.files)&&z.original_file_count===1&&z.original_bytes===1143);
 ok("Native41 exact failure",eq(z.original_failure,d.original_failure.pin)&&f.message===z.failure&&f.message==="Prepared stage file"&&eq(f.consumed_markers,[]));
 ok("No invented original normal result",z.observer_invocations===0&&z.adopter_invocations===0);
 for(const name of ["source_compiler_invocations","imported_type_compiler_invocations","validate_inputs_invocations_in_native_run","provider_restores","runtime_installs","observer_invocations","adopter_invocations"])ok("Closed original41 zero "+name,z[name]===0);
 ok("Exact six retained source/driver pairs",z.source_selection.length===m.build_order.length&&m.build_order.length===6);
 for(let k=0;k<6;k++){const a=z.source_selection[k],b=m.build_order[k];ok("Retained source/driver"+k,a.index===b.index&&a.module===b.module&&eq(a.source,b.source)&&eq(a.driver,b.public_type_audit.source));ok("Explicit original41 unentered "+k,a.status==="UNENTERED_BEFORE_VALIDATE_INPUTS"&&a.source_compiler_invocations===0&&a.imported_type_compiler_invocations===0);}
 ok("Original41 frozen controller/manifest",eq(z.controller,original.controller)&&eq(z.manifest,d.manifest.pin));
 ok("Actual211/current1158 unchanged",z.unchanged_authority.providers_count===211&&z.unchanged_authority.current_exclusions===1158&&eq(z.unchanged_authority.providers,p.native41_zero_entry_history.retained_authority.providers)&&eq(z.unchanged_authority.current,p.native41_zero_entry_history.retained_authority.current));
 ok("Original Root log remains sole closed pointer",eq(z.original_log.git_blob,p.native41_zero_entry_history.root_original_log_git_blob)&&p.native41_zero_entry_history.original_log_requests===1&&z.no_replay_of_original41===true&&z.automatic_retry===false);
 ok("Transport Root closed status",t.schema==="P196_ROOT_NATIVE42_TRANSPORT_RECEIPT_V1"&&t.status==="ACTUAL_EXACT_TRANSPORT_PASS");
 ok("Exact transport result and envelope",eq(t.result,d.transport_result.pin)&&eq(t.envelope,d.transport_envelope.pin)&&eq(te.result,d.transport_result.pin));
 ok("Exact transport checker/input",eq(t.checker,p.transport_preflight.checker)&&eq(t.input,p.transport_preflight.input)&&eq(te.checker,t.checker)&&eq(te.input,t.input));
 ok("Actual transport203/0",t.actual_comparisons===203&&tr.comparisons===203&&tr.findings.length===0&&t.findings.length===0&&tr.status==="PASS_EXACT_BOUNDED_CONTENTS_AND_GIT_BLOB_TRANSPORT");
 ok("Root transport14/0",t.root_comparisons===14&&t.checks.length===14&&t.checks.every(x=>x.pass===true));
 ok("Actual transport original identity",eq(t.origin,te.origin)&&t.origin.run_id===53290627039&&t.job===165034007914);
 ok("Complete five transport evidence pins",eq(t.evidence,te.original_transport_evidence)&&eq(t.evidence,tr.evidence)&&t.evidence.length===5);
 ok("Exact transport execution counters",eq(t.execution,tr.execution)&&t.execution.checker_invocations===1&&t.execution.actual_transport_GET_calls===3&&t.execution.automatic_retries===0);
 for(const k of ["controller_module_execution","controller_main","activation_guard","validate_inputs","provider_restore","runtime_install","Lean_source","Lean_type","observer","adopter","git_ref_changes"])ok("Transport zero "+k,t.execution[k]===0);
 ok("Eleven negative controls retained",tr.details.negative_identity_controls===11);
 ok("Separate complete raw and AST validation identities",eq(t.raw_validation_slice,p.complete_validation_preflight.complete_raw_function)&&eq(t.AST_validation_source,p.complete_validation_preflight.canonical_AST_function)&&t.raw_validation_slice.bytes===t.AST_validation_source.bytes+2);
 ok("Retained actual full data gate Root receipt",g.schema==="P196_ROOT_NATIVE41_COMPLETE_DATA_GATE_RECEIPT_V1"&&g.status==="ACTUAL_COMPLETE_PINNED_DATA_VALIDATION_PASS"&&eq(t.retained_data_gate,d.prior_gate_receipt.pin));
 ok("Retained actual data result/envelope bindings",eq(g.result,p.complete_validation_preflight.result)&&eq(g.original.envelope,p.complete_validation_preflight.envelope));
 ok("Actual full data coverage retained without rerun",g.require_sites===1307&&g.visited_require_sites===1307&&g.require_evaluations===4381&&g.findings.length===0);
 ok("Actual data original controller/manifest",eq(g.controller,z.controller)&&eq(g.manifest,d.manifest.pin));
 ok("Closed Root current control peer",peer.status==="CLOSED_COMPACT_FINITE196_NATIVE42_CONTROL"&&peer.findings.length===0&&peer.exact_author_result===true&&peer.comparisons===143);
 for(const k of ["controller","manifest","workflow"]){ok("Exact current control peer "+k,eq(peer.subject[k],p.frozen[k]));ok("Exact flat Root release "+k,eq(rel[k],p.frozen[k]));}
 ok("Exact publisher identity",eq(peer.subject.publisher,d.publisher.pin)&&eq(rel.publisher,d.publisher.pin));
 ok("Flat Root release status and peer",rel.status==="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"&&eq(rel.peer,d.control_peer.pin));
 ok("Root current release exact actual transport",eq(rel.actual_transport,d.transport_receipt.pin)&&eq(peer.actual_transport,d.transport_receipt.pin));
 ok("Root current release exact original41 no-entry",eq(rel.original41_noentry,d.zero_custody.pin)&&eq(peer.original41_noentry,d.zero_custody.pin));
 ok("Root current release retained full data receipt",eq(rel.retained_actual_data_gate,d.prior_gate_receipt.pin)&&eq(peer.retained_complete_actual_data_gate,d.prior_gate_receipt.pin));
 ok("Same exact six19 control counts",eq(rel.counts,m.counts)&&eq(peer.counts,m.counts)&&m.counts.new_sources===6&&m.counts.public_types===19&&m.counts.ordered_audits===19);
 ok("Fresh exact publisher entry",rel.publisher_entry==="activateFinite196Native42()"&&peer.publisher_entry===rel.publisher_entry);
 ok("No accepted-provider compilation authorized",rel.prior_provider_compiler_invocations_authorized===0&&rel.automatic_retry_allowed===false);
 return{schema:"P196_NATIVE42_UNBOUND_ADDITIVE_ROOT_HISTORY_JOIN_V1",status:findings.length?"FINDINGS":"CLOSED_ADDITIVE_HISTORY_JOIN_UNBOUND_SOURCE_AND_PLAN_UNCHANGED",subject:{source:d.source.pin,plan:d.plan.pin,interface:d.interface.pin},records:{original41_zero_entry_custody:d.zero_custody.pin,actual_transport_Root_receipt:d.transport_receipt.pin,retained_actual_complete_data_gate_Root_receipt:d.prior_gate_receipt.pin,current_control_Root_peer:d.control_peer.pin,current_flat_Root_release:d.release.pin},comparisons:checks.length,checks,findings,plan_updates_applied:false,source_updates_applied:false,current_original_evidence_bound:false,current_original_outcomes_assumed:false,qualification:"Additive exact Root records only. The observer20ac and plan1e576 remain genuinely unbound. Root supplies current original evidence and independently reviews any later bound derivative. No prior predicate gate, native, source, type, observer, adopter, log or ref action occurs here.",author_actual_calls:0};
}