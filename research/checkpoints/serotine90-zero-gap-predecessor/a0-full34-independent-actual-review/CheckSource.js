/* Source-only construction review. This function never calls the prepared actual checker or any supplier verifier. */
function checkIndependentFull34Preparation(I,U){
 const checks=[];
 const require=(v,m)=>{if(!v)throw Error("Full34 prepared source: "+m);checks.push(m);};
 const same=(a,b,m)=>require(U.equalLosslessValues(a,b),m);
 const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 const identify=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const verify=(w,label)=>{require(w&&typeof w.body==="string",label+" complete body");U.assertIdentity(identify(w.body),pin(w.record),label);checks.push(label+" exact bytes");return w.body;};
 require(I.schema==="p196-a0-full34-independent-review-source-input-v1","Exact prepared input schema");
 verify(I.utility,"Byte utility");
 require(pin(I.utility.record).computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa","Literal utility");
 const selected={};for(const[k,w]of Object.entries(I.selected))selected[k]=verify(w,"Selected "+k);
 same(Object.keys(selected).sort(),["checker","contract","interface","template"].sort(),"Exactly four new selected files");
 const IF=JSON.parse(selected.interface),T=JSON.parse(selected.template),C=JSON.parse(selected.contract),J=JSON.parse(verify(I.inverse,"Complete inverse"));
 require(IF.schema==="p196-a0-full34-independent-actual-review-interface-v1"&&IF.status==="SOURCE_ONLY_NO_CURRENT_ORIGINALS_NO_ACTUAL_INVOCATION","Source-only review interface");
 require(T.schema==="p196-a0-full34-independent-actual-input-v1"&&T.status==="SOURCE_ONLY_WAITING_FOR_GENUINE_CURRENT_ORIGINALS","NULL actual template");
 same(T.originals,{native_input:null,native_result:null,host_input:null,host_result:null},"Four original wrappers remainNULL");
 require(T.expected_execution===null&&T.expected_original_log===null&&T.expected_wrapper_records===null,"All three external actual authorities remainNULL");
 require(Object.values(T.operations).every(x=>x===0)&&C.no_current_actual_or_synthetic_invocations===true,"No actual invocation or synthetic fixture");
 require(C.current_fields&&Object.keys(C.current_fields).length===7&&Object.values(C.current_fields).every(x=>x===null),"All seven contract current slotsNULL");
 U.assertIdentity(pin(T.prepared_interface.record),pin(I.selected.interface.record),"Template interface");
 require(T.prepared_interface.body===selected.interface,"Whole template interface literal");
 for(const[k,r]of Object.entries({checker_record:I.selected.checker.record,interface_record:I.selected.interface.record,template_record:I.selected.template.record}))U.assertIdentity(pin(C[k]),pin(r),"Contract "+k);
 require(C.entry==="reviewA0Full34IndependentOriginals(input, U)"&&IF.entry===C.entry,"Single prepared actual entry");
 const f=Function(selected.checker+";return reviewA0Full34IndependentOriginals;")();
 require(typeof f==="function"&&f.length===2,"Actual function syntax constructed without invocation");
 require(!/\btools\.|\bfetch\s*\(|\bXMLHttpRequest\b|\bWebSocket\b|(?:^|[;=\n])\s*import\s*\(|\bprocess\.|\bchild_process\b/.test(selected.checker),"Pure checker source has no I/O capability calls");
 require(!/\bverifyA0Full34Actual\s*\(|\bverifyFull34PostAuditActualHostBoundary\s*\(|\bdecodeFull34PostAuditBindingOriginals\s*\(/.test(selected.checker),"Prepared checker never invokes author verifier or LOG decoder");
 require((selected.checker.match(/function reviewA0Full34IndependentOriginals\(/g)||[]).length===1,"One actual checker declaration");
 const A=T.source_authority;
 require(Object.keys(A).length===19,"Complete19-body source authority");
 for(const[k,w]of Object.entries(A))verify(w,"Held supplier "+k);
 const fixed={
  native_scope:"59c84b3332703973dd03c252a837763a04d724b5",
  native_controller:"ca84f90bdde5de381222acac8453315bcfb59194",
  native_engine:"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a",
  parent_helper:"23dae717b3a191fb3300581373dd86eb1bbe8087",
  native_actual_verifier:"1e7866cc90777211e2b192cf1bb18a13e2f89d92",
  native_output_contract:"e2784ed546d969684e9a03f9df41c20d7f0bc8cc",
  host_actual_verifier:"0a06e264d0c769b39c0d0b9c37f97188dece119e",
  host_control_index:"f832b318b7b66e03eca30cb8ac77ee671f041912",
  host_source:"e6ba04880bc55518bbc2355fae5b8d9a1977a492",
  host_spec:"d5ba308d58939c82181c8f953b77e2a52179533f",
  host_selector:"bcea0fbdf3240ea9eec8af1d7d44ac4aaf63e9dc",
  host_workflow:"9235667cdf321f797558b417beb310f14a71c6b2",
  native_binding_template:"b6f83064ce2be3a83d30e62a45926e4b3bd17ad2",
  accepted_parent_root:"3d16ce659a013504553e4b594dd2531a136f3ecd",
  accepted_parent_peer:"af055d51611849b9d1dc484f0ca585973eaf4b85",
  residue_source:"f300419aeda62c07dac7aaec598aebd7897e952c",
  residue_audit:"c1a39fff0bbc0445ca7d69decc592a274164fc7c",
  palindromic_source:"dee81bee919345cb92bc17c129df1615dbae535a",
  palindromic_audit:"74b1a4f33d2ebc0e70a9b82c5b8750a26f9278fa"
 };
 same(Object.keys(A).sort(),Object.keys(fixed).sort(),"Exact source authority key set");
 for(const[k,g]of Object.entries(fixed))require(pin(A[k].record).computed_git_blob===g&&selected.checker.includes(k+':"'+g+'"'),"Fixed checker supplier "+k);
 const S=JSON.parse(A.native_scope.body),H=JSON.parse(A.host_spec.body),rows=S.targets;
 same(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Literal cumulative1200");
 require(S.native_prior_debits.wall_seconds===0&&S.native_prior_debits.cpu_seconds===0&&S.limits.overall_wall_seconds===1800&&S.limits.overall_cpu_seconds===1800,"Zero cohort prior and retained nominal1800");
 require(S.limits.per_audit_wall_seconds===60&&S.limits.cleanup_wall_seconds===3&&S.limits.virtual_memory_bytes===8589934592&&S.limits.threads===1&&S.limits.default_stack_unchanged===true,"Strict actual resource settings");
 same(C.native_budget.group,S.native_group_caps,"Contract native cap");same(C.native_budget.prior,S.native_prior_debits,"Contract zero prior");
 require(rows.length===2&&S.counts.fresh_modules===2&&S.counts.new_full_endpoints===2&&S.counts.explicit_arguments===34&&S.counts.native_stages===6,"Literal two full17 six-stage component");
 require(S.counts.retained_parent_objects===27&&S.counts.retained_parent_context_files===66&&S.counts.initial_context_files===70&&S.counts.final_context_objects===29&&S.counts.final_context_files===72,"Literal complete context counts");
 require(S.counts.accepted_dependency_compiles===0&&S.counts.accepted_dependency_replays===0&&S.counts.accepted_dependency_audits===0,"No accepted dependency reruns");
 require(rows[1].imports.includes(rows[0].module),"Second fresh consumer depends on first fresh consumer");
 same(IF.preserved_full_statements,rows.flatMap(r=>r.full_statements),"Interface full statements exactly retained");
 same(C.complete_math_interfaces,rows.flatMap(r=>r.full_statements),"Contract full statements exactly retained");
 const sk=[["residue_source","residue_audit"],["palindromic_source","palindromic_audit"]];
 for(const[i,r]of rows.entries()){
   const fs=r.full_statements[0],source=A[sk[i][0]].body,audit=A[sk[i][1]].body;
   U.assertIdentity(pin(A[sk[i][0]].record),pin(r.source),"Whole source "+r.module);
   U.assertIdentity(pin(A[sk[i][1]].record),pin(r.audit),"Whole full17 audit "+r.module);
   require(fs.explicit_arguments===17&&fs.argument_names.length===17&&r.full_statements.length===1,"Complete17 argument count "+r.module);
   same(fs.argument_names,["t","L","m","d","e","ht","hm","hfit","hcan","hc","hfirst","hpal","hp","he","hce","hsource","hwide"],"Unchanged original17 names "+r.module);
   require(source.includes(fs.public_header+" := by\n"),"Literal tactic source header "+r.module);
   require(audit.includes(fs.full_header+fs.header_delimiter)&&audit.includes(fs.full_call),"Literal direct imported header/call "+r.module);
   const at=fs.endpoint.lastIndexOf("."),ns=fs.endpoint.slice(0,at),short=fs.endpoint.slice(at+1);
   require(source.includes("namespace "+ns+"\n")&&source.includes("#print axioms "+short+"\n")&&source.includes("end "+ns),"Local source axiom query namespace "+r.module);
   require(audit.includes("#print axioms "+fs.endpoint),"Qualified audit axiom query "+r.module);
   same([...source.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]),r.imports,"Literal import set "+r.module);
 }
 const expected=["full34-parent27-validation.json"],stages=["01-compile","02-replay","03-audit","04-compile","05-replay","06-audit"];
 for(const n of["compiler-before-native",...stages,"compiler-after-native"]){
   for(const t of["started.json","process-result.json","stdout.bin","stderr.bin"])expected.push("stages/"+n+"/"+t);
   if(n.startsWith("compiler-"))expected.push(n+".json");else expected.push("stage-inputs/"+n+".json","stage-results/"+n+".json");
 }
 expected.push("full34-acceptance.json","attempt-result.json");
 require(expected.length===49&&new Set(expected).size===49,"Derived exact49-member success map");
 same(IF.native_success_members,expected,"Interface complete49 exact map");
 same(C.native_originals.members,expected,"Contract complete49 exact map");
 require(C.native_originals.json_files===33&&C.native_originals.raw_streams===16&&C.native_originals.new_log_decoder_invocations===0,"Actual49 decomposition");
 same(IF.separate_binding_members,["receipts/current-component-binding.json","receipts/materialized-component-binding.json"],"Both separate binding originals");
 require(H.output_raw_contract.success_native_files===49&&H.output_raw_contract.separate_original_host_binding_files===2,"Frozen producer49+2");
 require(pin(H.component.spec).computed_git_blob==="59c84b3332703973dd03c252a837763a04d724b5"&&pin(H.component.controller).computed_git_blob==="ca84f90bdde5de381222acac8453315bcfb59194","Host uses literal native component");
 const producer=A.native_controller.body,engine=A.native_engine.body,host=A.host_source.body;
 for(const literal of["p196-full34-parent27-validation-v1","p196-a0-full34-scoped-acceptance-v1","p196-a0-full34-attempt-v1","A0_FULL34_TWO_MODULES_TWO_FULL_ENDPOINTS34_ACCEPTED","full34-parent27-validation.json","full34-acceptance.json","attempt-result.json"])
   require(producer.includes(literal)&&selected.checker.includes(literal),"Native schema/file/status correspondence "+literal);
 for(const literal of["p196-original18-owned-stage-start-v1","p196-original18-owned-stage-result-v1","p196-original18-native-stage-v1","p196-original18-exact-compiler-observation-v1"])
   require(engine.includes(literal)&&selected.checker.includes(literal),"Strict helper observed schema "+literal);
 for(const literal of["context_before","context_after","direct_dependency_objects","canonical_replay_key","ledger_written","trace_synthesized","observed_axioms","mathematical_endpoint_credit"])
   require(engine.includes('"'+literal+'"')&&selected.checker.includes(literal),"Original stage field "+literal);
 for(const literal of["accepted_next18_validation","parent_context_epoch","final_context_records","compiler_observations","current_stage_records","aggregate_native_wall_seconds","native_group_caps","native_prior_debits"])
   require(producer.includes('"'+literal+'"')&&selected.checker.includes(literal),"Original full34 receipt field "+literal);
 const obligations=[
  "GENUINE_ROOT_SUPPLIED_CURRENT_ORIGINALS","expected_wrapper_records","terminal_outcome","e.host_actual_output_review",
  "source.body.includes(statement.public_header+\" := by\\n\")","Every original caller retained",
  "scope.native_group_caps","scope.native_prior_debits","Both compiler observations same complete executable epoch",
  "Exact strict original command","Cumulative zero-prior remaining budget","Exact minimum timeout",
  "Complete input/before epoch","Same installed dependency","Only standard axioms",
  "One new object only","Same-object full epoch through","Every accepted parent fingerprint retained",
  "Lossless original349 final66 epoch","Lossless original346 final63 epoch","Distinct complete current restoration epoch",
  "No accepted dependency action","Zero new-cohort prior debit","Acceptance whole current native group below1200",
  "Final close follows acceptance without resetting costs","final_cpu_measurement:null",
  "Saved native exact new object identities","Saved native full17+17 statements",
  "optional_companion_upload.does_not_change_native_acceptance","manifest_body_in_primary===false",
  "binary_payloads_acquired_or_independently_inspected:false","root_admission:false",
  "Both results retain their complete17 caller hypotheses"
 ];
 for(const s of obligations)require(selected.checker.includes(s),"Prepared actual obligation "+s);
 for(const s of["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"])
   require(selected.checker.includes(s)&&engine.includes(s),"Exact strict compiler flag "+s);
 require(IF.authorship_disclosure===T.reviewer_disclosure&&C.authorship_disclosure===T.reviewer_disclosure&&T.reviewer_disclosure.includes("authored the full34 native component")&&T.reviewer_disclosure.includes("Zero authored"),"Explicit shared authorship disclosure");
 require(IF.partial_output_policy==="FAIL_CLOSED_NO_FULL34_PASS_FOR_MISSING_FAILED_OR_PARTIAL_CURRENT_OUTPUT"&&selected.checker.includes('e.terminal_outcome==="SUCCESS"')&&selected.checker.includes('p.status==="PASS"')&&selected.checker.includes('r.status==="PASS"'),"No partial full-success verdict path");
 require(J.pair_count===6&&J.new_creations===4&&J.literal_reuses===2&&J.stage_count===6&&J.position_count===6,"Complete bounded creation inverse counts");
 let st=0,pos=0;
 const names={ReviewInterface:"interface",ReviewActualFull34:"checker",ActualInputTemplate:"template",ReviewContract:"contract"};
 for(const p of J.pairs){
   if(p.kind==="LITERAL_UNCHANGED_SUPPLIER"){
     require(p.before.body===p.after.body&&p.stages.length===0,"Literal supplier inverse "+p.path);verify(p.before,"Supplier before");verify(p.after,"Supplier after");continue;
   }
   require(p.before===null,"New file inverse starts absent "+p.path);
   let state="";
   for(const step of p.stages){
     st++;pos+=step.positions.length;
     if(step.before===null)require(state==="","Creation starts empty");else{verify(step.before,"Whole before stage");require(state===step.before.body,"Exact prior stage");}
     let after=state;
     for(const q of step.positions){require(after.slice(q.offset,q.offset+q.remove.length)===q.remove,"Exact forward span");after=after.slice(0,q.offset)+q.insert+after.slice(q.offset+q.remove.length);}
     verify(step.after,"Whole after stage");require(after===step.after.body,"Exact whole forward result");state=after;
   }
   require(state===p.after.body,"Complete selected inverse after");verify(p.after,"Selected inverse body");
   let reversed=state;
   for(const step of [...p.stages].reverse())for(const q of [...step.positions].reverse()){
     require(reversed.slice(q.offset,q.offset+q.insert.length)===q.insert,"Exact reverse span");reversed=reversed.slice(0,q.offset)+q.remove+reversed.slice(q.offset+q.insert.length);
   }
   require(reversed==="","Complete inverse restores absence");
   const base=p.path.split("/").pop().replace(/\.(json|js)$/,""),k=names[base];
   require(k&&p.after.body===selected[k],"Inverse selected publication body "+base);
 }
 require(st===6&&pos===6,"Every recorded stage and position checked in both directions");
 require(J.preseal_corrections.source_interpretation_spans===2&&J.preseal_corrections.actual_verifier_invocations===0&&J.preseal_corrections.source_gate_failures===0,"Two disclosed preseal source-form corrections, no actual call");
 require(C.output_authority.root_admission===false&&C.output_authority.global196_conclusion===false&&C.output_authority.conditional_on_all17_callers===true,"Scoped conditional mathematics and Root separation");
 return{schema:"p196-a0-full34-independent-preparation-source-checks-v1",status:"PASS_SOURCE_ONLY_INDEPENDENT_ACTUAL_INTERFACE",
   selected_records:Object.fromEntries(Object.entries(I.selected).map(([k,v])=>[k,pin(v.record)])),inverse_record:pin(I.inverse.record),
   whole_source_authority_bodies:19,full_callers:[17,17],native_members:49,separate_bindings:2,stage_sequence:stages,
   context_counts:[{objects:27,files:66},{objects:27,files:70},{objects:29,files:72}],
   current_slots:7,current_slots_all_null:true,actual_checker_syntax_constructions:1,actual_checker_invocations:0,
   author_actual_verifier_replays:0,host_actual_verifier_replays:0,log_decoder_invocations:0,synthetic_fixtures:0,
   proof_or_old_source_suite_runs:0,native_runs:0,provider_requests:0,ref_changes:0,
   source_form_corrections:2,source_gate_corrections:2,checks,check_count:checks.length};
}
