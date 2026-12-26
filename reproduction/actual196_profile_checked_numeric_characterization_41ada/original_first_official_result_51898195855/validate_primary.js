function verifyStage1Official(x,H,C){
const checks=[],fail=[],eq=(a,b)=>JSON.stringify(C(a))===JSON.stringify(C(b)),need=(v,l)=>{checks.push({label:l,pass:!!v});if(!v)fail.push(l);};
const raw=x.raw,parse=k=>JSON.parse(raw[k]),p=x.hostedPlan,plan=parse('actual_official_plan'),rec=parse('official_stage_receipt'),iv=parse('official_invocation'),report=parse('official_execution_report'),freeze=parse('actual_freeze_receipt'),ctx=parse('coordinator_context'),done=parse('coordinator_completion'),ROOT='/workspace/scratch/41adaf5a294f';
for(const[k,body]of Object.entries(raw)){need(H(body)===x.descriptors[k].sha256&&unescape(encodeURIComponent(body)).length===x.descriptors[k].bytes,'exact original raw body '+k);}
need(x.run.id===51898195855&&x.run.head_sha==='57587a5e67722921b9bcdd2dc113beda05adf76b'&&x.run.run_attempt===1&&x.run.event==='push'&&x.run.status==='completed'&&x.run.conclusion==='success','provider original run');
need(x.job.id===160455198163&&x.job.run_id===x.run.id&&x.job.status==='completed'&&x.job.conclusion==='success','provider exact original job');
need(ctx.original_run.id===x.run.id&&ctx.original_run.head_sha===x.run.head_sha&&ctx.original_run.run_attempt===1&&ctx.source_commit.sha===x.run.head_sha&&ctx.source_commit.parents.length===1&&ctx.source_commit.parents[0].sha==='301b2db67d4c525c3f26cee1475e566ae46649e1','original provider context/parent');
need(eq(ctx.dispatch,x.dispatch)&&ctx.independent_review_sha256===x.dispatch.independent_review_sha256,'actual exact dispatch and independent source review');
for(const[k,v]of Object.entries(ctx.bindings))need(x.dispatch[k]===v,'actual named dispatch binding '+k);
need(H(raw.actual_official_plan)===p.official_plan_sha256&&iv.plan_sha256===p.official_plan_sha256&&freeze.plan_sha256===p.official_plan_sha256&&report.official_plan_sha256===p.official_plan_sha256,'actual frozen plan matches reviewed bytes');
need(H(x.expectedWrapperRaw)===p.wrapper_sha256&&iv.wrapper_sha256===p.wrapper_sha256&&freeze.wrapper_sha256===p.wrapper_sha256&&report.wrapper_sha256===p.wrapper_sha256,'same reviewed wrapper bytes');
need(iv.helper_sha256===p.helper_sha256&&freeze.helper_sha256===p.helper_sha256&&report.helper_sha256===p.helper_sha256&&p.helper_sha256==='6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c','same official helper');
need(freeze.status==='SOURCE_BOUND_PLAN_PREPARED_NOT_A_PROOF'&&freeze.compiler_calls===0&&freeze.checker_calls===0&&freeze.controls_executed===0&&freeze.old_proof_replays===0,'metadata freezer is not a proof call');
need(freeze.modules===1&&freeze.endpoints===1&&freeze.accepted_imports===87&&freeze.closure_modules===88&&freeze.protected_files===3069,'exact actual frozen scope');
need(plan.modules.length===1&&plan.module_count===1&&plan.endpoint_count===1,'one exact module and endpoint');
const target=plan.modules[0],eps=target.endpoints.map(e=>target.namespace+'.'+e);
need(target.module===p.module&&target.source_sha256===p.source_sha256&&target.object_sha256===p.object_sha256&&target.object_bytes===59320&&target.compile_receipt_sha256===p.compile_receipt_sha256,'exact original source/object/compile receipt');
need(eq(eps,p.endpoints)&&eps.length===1&&eps[0].endsWith('.direct_rows_exact_iff_checked_numeric_clauses'),'exact qualified endpoint');
const compiled=x.originalCompile;
need(compiled.status==='COMPILER_SUCCESS'&&compiled.returncode===0&&compiled.object_sha256===p.object_sha256&&compiled.object_bytes===59320&&compiled.source_sha256===p.source_sha256&&compiled.protected_inputs_unchanged===true&&eq(compiled.protected_inputs_before,compiled.protected_inputs_after),'genuine unchanged original strict compile');
need(Object.keys(compiled.protected_inputs_before).length===2761&&x.strictPeer.all_checks_pass===true&&x.strictPeer.object_sha256===p.object_sha256,'accepted strict proof boundary');
for(const[path,pin]of Object.entries(compiled.protected_inputs_before)){const rel=path.startsWith(ROOT+'/')?path.slice(ROOT.length+1):null;need(rel!==null&&plan.files[rel]?.sha256===pin,'retained original protected input '+path);}
const closure={...plan.accepted_module_pins,[p.module]:{source:p.source_sha256,object:p.object_sha256}};
need(Object.keys(plan.accepted_module_pins).length===87&&Object.keys(closure).length===88&&eq(plan.closures.ProfileCheckedNumericCharacterization,closure)&&eq(rec.before,closure)&&eq(rec.after,closure)&&eq(iv.expected_closure,closure),'complete unchanged88-module same-object closure');
need(x.inventory.modules.length===87&&x.inventory.accepted_dependency_modules===87,'exact87 accepted imported pairs');
const expected=Object.fromEntries(Object.entries(plan.files).map(([path,pin])=>[path,pin.sha256]));
need(Object.keys(expected).length===3069,'exact3069 reviewed plan paths');
for(const row of x.inventory.modules){need(eq(closure[row.module],{source:row.source_sha256,object:row.object_sha256}),'accepted import pair '+row.module);for(const role of ['source','object'])expected[ROOT+'/'+row[role]]=row[role+'_sha256'];}
need(Object.keys(expected).length===3243&&eq(expected,iv.protected_before)&&eq(expected,iv.protected_after),'exact3243 original protection keys before/after');
for(const[path,pin]of Object.entries(expected))need(iv.protected_before[path]===pin&&iv.protected_after[path]===pin,'preserved official input '+path);

need(H(x.originalCompileRaw)===p.compile_receipt_sha256&&eq(JSON.parse(x.originalCompileRaw),compiled),'exact original strict receipt raw bytes');
need(H(x.strictPeerRaw)==='e0b4b5e262dc4b91628a940f716d9b46361592745e6cf4585a113870a1ef2b77','genuine independent strict review bytes');
need(rec.status==='PASS'&&iv.status==='PASS'&&report.status==='FULL_KERNEL_PASS_ONE_MODULE_ONE_ENDPOINT'&&done.status===report.status,'all actual official stages report pass');
need(rec.source_recompile===false&&iv.source_recompile===false&&iv.accepted_import_replays===0&&iv.official_replays===1&&iv.fresh_endpoint_audits===1&&report.source_recompiles===0&&report.old_import_compiles===0&&report.old_proof_replays===0,'one fresh official replay and audit; no old proof operation');
need(rec.compiler_sha256===p.runtime.compiler_sha256&&rec.checker_sha256===p.runtime.checker_sha256&&plan.compiler_sha256===rec.compiler_sha256&&plan.checker_sha256===rec.checker_sha256,'exact official tool identities');
need(rec.address_space_limit_bytes===8589934592&&rec.timeout_per_step===1200&&plan.address_space_limit_bytes===8589934592&&plan.per_step_seconds===1200,'official1200s8GiB limits');
need(rec.steps.length===2&&rec.steps[0].stage==='official_kernel_replay'&&rec.steps[1].stage==='imported_axiom_audit'&&rec.steps.every(s=>s.returncode===0),'both actual successful proof steps');
const checkcmd=[ROOT+'/anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker','--verbose',p.module],queryPath=ROOT+'/profile_checked_numeric_characterization/first_compile/official_gate/transport_kernel_verification/ProfileCheckedNumericCharacterization/attempt_0001/AxiomAudit.lean',auditcmd=[ROOT+'/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean','-j1','-s65536','-DwarningAsError=true',queryPath];
need(eq(rec.steps[0].command,checkcmd)&&eq(rec.steps[1].command,auditcmd),'exact checker and fresh imported-query commands');
need(raw.official_kernel_log==='replaying '+p.module+'\n'&&H(raw.official_kernel_log)===rec.steps[0].log_sha256,'exact kernel target/log bytes');
need(raw.imported_axiom_source==='import '+p.module+'\n'+eps.map(e=>'#print axioms '+e+'\n').join(''),'exact fresh imported query');
const match=/^\s*'([^'\r\n]+)' depends on axioms: \[([^\]]*)\]\s*$/.exec(raw.imported_axiom_log),axioms=match?match[2].split(',').map(s=>s.trim()).filter(Boolean):[];
need(match&&match[1]===eps[0]&&eq(axioms,['propext','Classical.choice','Quot.sound'])&&H(raw.imported_axiom_log)===rec.steps[1].log_sha256,'exact ordered audit with only allowed axioms');
need(eq(iv.ordered_axiom_audit,{[eps[0]]:axioms})&&eq(rec.endpoints,eps),'actual imported audit covers exact endpoint');
need(H(raw.official_stage_receipt)===iv.official_receipt_sha256&&iv.official_receipt_sha256===report.official_receipt_sha256&&done.official_receipt_sha256===iv.official_receipt_sha256,'original receipt byte binding');
need(H(raw.official_invocation)===report.invocation_sha256&&done.invocation_sha256===report.invocation_sha256&&H(raw.official_execution_report)===done.official_execution_report_sha256,'original invocation and completion binding');
need(report.source_commit===x.run.head_sha&&report.run_id===x.run.id&&report.run_attempt===1&&report.object_sha256===p.object_sha256&&report.object_bytes===59320&&report.original_compile_run===51892864726,'actual original report identity');
need(report.original_protected_paths===2760&&report.original_compile_protection_entries===2761&&report.official_plan_files===3069&&report.actual_official_protection_entries===3243&&report.same_object_replays===1&&report.all_restored_bytes_unchanged===true,'truthful actual report counts');
return{schema:'p196-stage1-first-official-original-primary-validation-v1',status:fail.length?'FAIL':'PASS',checks:checks.length,failures:fail,check_records:checks,expected_protection_count:3243,closure_count:88,accepted_import_count:87,ordered_axiom_audit:{[eps[0]]:axioms},official_steps:rec.steps,subject_calls:0,original_intake_calls:0,new_proof_calls:0,FULL:false,independent_review_pending:true};
}
