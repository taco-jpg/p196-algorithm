function checkNext18ActualVerifierSource(I,U){
const checks=[];function ok(v,m){if(!v)throw Error(m);checks.push(m);}
function same(a,b,m){ok(U.equalLosslessValues(a,b),m);}
function pin(p,name){ok(p&&typeof p.body==="string",name+" complete body");U.assertIdentity(U.rawIdentity(U.utf8Encode(p.body,33554432)),{bytes:p.record.bytes,computed_git_blob:p.record.computed_git_blob??p.record.git_blob,sha256:p.record.sha256},name);checks.push(name+" whole identity");return p.body;}
const source=pin(I.verifier,"next18 verifier"),baseline=pin(I.baseline,"unchanged actual70a baseline"),template=JSON.parse(pin(I.template,"null current template")),scope=JSON.parse(pin(I.scope,"literal component scope")),producer=pin(I.controller,"reviewed component controller"),helper=pin(I.helper,"reviewed accepted A0 reader"),inverse=JSON.parse(pin(I.inverse,"complete inverse")),receipt=U.parseLosslessJSON(pin(I.accepted_a0_receipt,"genuine actual346 acceptance")).value;
ok(I.baseline.record.computed_git_blob==="70a49655cd73cb4afc3c0193911a2b9ab07b141b","Exact admitted predecessor verifier");
ok(I.scope.record.computed_git_blob==="ad7c740fdeed7a4835616306a3be6a20eca265f7"&&I.controller.record.computed_git_blob==="a3ba3cf4d2eafa5aa870d8321d2ff0defe0a9ab2"&&I.helper.record.computed_git_blob==="8a2dca84f2248ddfd722c43dd37675375f64bdb4","Exact independently reviewed next18 component");
same(inverse.before.body,baseline,"Complete before body");same(inverse.after.body,source,"Complete after body");
let f=baseline;for(const e of inverse.edits){ok(f.slice(e.offset,e.offset+e.before.length)===e.before,"Forward positioned edit "+e.label);f=f.slice(0,e.offset)+e.after+f.slice(e.offset+e.before.length);}same(f,source,"Complete forward reconstruction");
for(const e of [...inverse.edits].reverse()){ok(f.slice(e.offset,e.offset+e.after.length)===e.after,"Inverse positioned edit "+e.label);f=f.slice(0,e.offset)+e.before+f.slice(e.offset+e.after.length);}same(f,baseline,"Complete inverse reconstruction");
ok(inverse.ordered_edits===inverse.edits.length,"Complete edit count");
ok(typeof Function(source+";return verifyA0Next18Actual;")()==="function","Syntax construction without actual invocation");
ok(template.schema==="p196-a0-next18-actual-input-v1"&&template.raw_files===null,"Future native input remains unbound");
ok(Object.keys(template.external_expected).length===21&&Object.values(template.external_expected).every(v=>v===null),"All21 future authority fields NULL");
same(template.fixed_scope.body,I.scope.body,"Literal whole scope in template");same(template.byte_utility,I.utility,"Unchanged byte utility template");
same(scope.targets[0].full_statements.map(s=>s.explicit_arguments),[9,9],"Complete full9+9 caller arities");
same(scope.targets[0].imports,["P196.Direct196Overflow.AZeroMinimumWidthResidueCore"],"Only admitted A0 direct import");
ok(scope.targets[0].source.git_blob==="850f33c42c050d25f282ff83c6b0dbbfc7937da8"&&scope.targets[0].audit.git_blob==="d3535f0fae42d48fb3766eeb0a42e41065ebe034","Unchanged mathematical source and full audit");
same(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"New finite group caps");ok(scope.native_prior_debits.wall_seconds===0&&scope.native_prior_debits.cpu_seconds===0,"Zero prior next18 debit");
ok(scope.counts.retained_parent_objects===26&&scope.counts.retained_parent_context_files===63&&scope.counts.initial_context_files===65&&scope.counts.final_context_objects===27&&scope.counts.final_context_files===66&&scope.counts.native_stages===3,"Exact26/63 to26/65 to27/66");
function block(s,a,b){const p=s.indexOf(a),q=s.indexOf(b,p);ok(p>=0&&q>p,"Block anchors "+a);return s.slice(p,q);}
same(block(source,"  function checkProcess(","  function printed("),block(baseline,"  function checkProcess(","  function printed("),"Process environment resource and complete stream checks unchanged");
same(block(source,"  const raw = {}, values = {}, analyses = {};","  const missingSuccess="),block(baseline,"  const raw = {}, values = {}, analyses = {};","  const missingSuccess="),"Original-byte and lossless-number transport checks unchanged");
same(block(source,"  const numericLexeme = x => {","  require(obj(input)"),block(baseline,"  const numericLexeme = x => {","  require(obj(input)"),"Numeric rational and complete fingerprint checks unchanged");
const a=source.indexOf("  const acceptedA0Raw="),b=source.indexOf("\n  keys(acceptedA0Raw",a);ok(a>=0&&b>a,"Accepted native31 literal boundary");const raw=JSON.parse(source.slice(a+"  const acceptedA0Raw=".length,b).replace(/;$/,""));same(raw,I.accepted_a0_raw_records,"All31 literal actual346 identities preserved");
same(Object.keys(raw).sort(),scope.accepted_a0_requirement.raw_members.slice().sort(),"Native31 inherited member set");
ok(raw["a0-core14-acceptance.json"].computed_git_blob==="750b9db9882448542a5a35214402720b61f609dc"&&raw["a0-core14-parent-validation.json"].computed_git_blob==="0eacd7d6ee6fd44056ed0180432b6d96aaa54497","Prior original member names unchanged");
ok(receipt.source_commit==="854d6bb25158a0356e488e4b77a6d771ab718895"&&receipt.run_id===52076781155&&receipt.job_id===161023910363&&receipt.attempt===1,"Known genuine actual346 execution");
same(receipt.fresh_modules[scope.accepted_a0_requirement.core.module].full_statements,scope.accepted_a0_requirement.core.full_statements,"Known parent complete full14 statement bodies");
const required=[
'const cwd=e.runner_temp+"/"+scope.work_directory+"/context";',
'same(root.root_input_review,e.host_source_review,"Same actual Root host source review");',
'same(acceptedA0,e.accepted_a0_expected,"Exact external accepted A0 authority");',
'parent.base_parent_context_epoch',
'same(restored.original_final26_context,originalA0.final_context_records',
'same(restored.new_parent26_context_epoch,baseEpoch',
'["accepted_source_compiles","accepted_object_replays","accepted_full_audit_reruns","new_mathematical_credit"]',
'keys(parent.parent_object_epoch,modules,"Exactly26 restored parent objects");',
'same(a.accepted_a0_validation,parent.accepted_a0_validation',
'same(fresh.full_statements,row.full_statements',
'fresh_explicit_arguments:18',
'retained_parent_objects:26,retained_parent_context_files:63',
'final_context_objects:27,final_context_files:66',
'parent_context_files:63,initial_context_files:65,final_context_files:66',
'parent_objects:26,final_objects:27',
'MATCHED_A0_NEXT18_COMPONENT_ORIGINALS_PENDING_ROOT_HOST_ADMISSION'];
for(const s of required)ok(source.includes(s),"Required exact delta "+s);
for(const s of["next18-parent26-validation.json","next18-acceptance.json","p196-a0-next18-attempt-v1","p196-a0-next18-scoped-acceptance-v1","A0_NEXT_ONE_MODULE_TWO_FULL_ENDPOINTS18_ACCEPTED","FAILED_NO_FULL_NEXT18_ACCEPTANCE"])ok(source.includes(s)&&producer.includes(s),"Producer and verifier interface "+s);
ok(helper.includes('GENUINE_A0_FULL14_RESTORED_WITHOUT_NATIVE_RERUN')&&source.includes('GENUINE_A0_FULL14_RESTORED_WITHOUT_NATIVE_RERUN'),"Shared accepted A0 restoration interface");
ok(!source.includes("scope.retry_history")&&!source.includes("scope.retry_budget")&&!source.includes("availableGroupWall===1189")&&!source.includes('const cwd=e.runner_temp+"/p196-original18-standalone/context";'),"No old current336 debit or work directory");
ok(I.current_actual_invocations===0&&I.current_synthetic_fixtures===0&&I.old_suites_rerun===0,"No actual or synthetic current fixture and no old suite replay");
return{schema:"p196-next18-actual-verifier-source-checks-v1",status:"PASS_SOURCE_ONLY_NO_CURRENT_EXECUTION",checks,check_count:checks.length,positioned_edits:inverse.edits.length,full_argument_count:18,success_native_originals:31,future_authority_fields:21,current_actual_invocations:0,current_synthetic_fixtures:0,old_suites_rerun:0,native_execution:0};}