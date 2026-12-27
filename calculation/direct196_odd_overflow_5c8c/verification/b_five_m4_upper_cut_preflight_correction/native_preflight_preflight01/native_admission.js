function nativeEvaluator(){return function(label){
const C=load("NextFiveFix:guardConfig"),K=load("NextFiveFix:config"),H=Function(load("HT:Hfactory")+";return integrityHelpers();")(),checks=[],parsed={};
const ck=(name,pass,details)=>checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});
for(const key of ["main","reservation","namespace","head_runs","branch_runs","active_queued","active_in_progress","active_waiting","active_requested","active_pending"]){
 const rec=load("NextFiveFix:guard:"+label+":"+key);
 ck(key+" ordinary complete response",!!rec&&!rec.response.isError);
 if(rec&&!rec.response.isError){try{parsed[key]=JSON.parse(rec.response.structuredContent.content);}catch(e){ck(key+" JSON parsed",false,String(e));}}
}
const ref=load("NextFiveFix:guard:"+label+":ref")?.response;
ck("exact reserved ref absent",ref?.isError===true&&JSON.stringify(ref.content).includes("GitHub API error 404:"));
if(Object.keys(parsed).length!==10)return{label,status:"INCOMPLETE_RESPONSE",checks,pass:false,remaining_failures:checks.filter(x=>!x.pass),pending_foreign:[]};
const main=parsed.main.commit.sha,ag=load("NextFiveFix:agentsAt:"+main);
ck("fresh current main AGENTS complete exact body",typeof ag==="string"&&H.sha256(ag)==="183423111ab034891946a3fdf7341e303a36dc88c30ecb2d1d1fd6c9e9dd1b61"&&H.git(ag)==="bd0ce474163f7af4d4e9cbe860df49f4405a1616");
ck("primary actual owner identity",parsed.reservation.id===8107834693&&parsed.reservation.user?.login==="sodium-qed"&&parsed.reservation.user?.id===128518157);
ck("whole corrected-candidate primary unchanged",parsed.reservation.body===load("NextFiveFix:primary_frozen_body"));
ck("primary candidate tree manifest and branch", [C.candidate,C.tree,C.manifest_sha256,C.branch].every(x=>parsed.reservation.body.includes(x)));
ck("matching reserved namespace completely absent",Array.isArray(parsed.namespace)&&parsed.namespace.length===0);
for(const key of ["head_runs","branch_runs"])ck(key+" complete zero",parsed[key].total_count===0&&parsed[key].workflow_runs.length===0);
const registration=load("NextFiveFix:guard:"+label+":workflow")?.response;
ck("new native workflow not registered before its first activation",C.new_workflow_path===true&&C.workflow_id===null&&registration?.isError===true&&JSON.stringify(registration.content).includes("GitHub API error 404:"));
const files=load("NextFiveFix:files"),current=load("NextFiveFix:current_files"),actual=load("NextFiveFix:actual_map"),rb=load("NextFiveFix:readbacks"),manifest=load("NextFiveFix:manifest"),wi=load("NextFiveFix:workflow_inventory");
const actualResponse=load("NextFiveFix:actual:page1"),commit=JSON.parse(actualResponse.structuredContent.content);
ck("actual thirteen-path corrected commit and complete body readbacks",load("NextFiveFix:verified")===true&&commit.sha===C.candidate&&commit.commit.tree.sha===C.tree&&commit.parents.length===1&&commit.parents[0].sha===K.PARENT&&actual.length===13&&rb.length===13&&actual.every(f=>typeof files[f.path]==="string"&&H.git(files[f.path])===f.sha)&&rb.every(x=>H.bytes(files[x.path])===x.bytes&&H.sha256(files[x.path])===x.sha256&&H.git(files[x.path])===x.git_blob));
ck("exact current manifest and twelve payloads",H.sha256(files[K.V+"/manifest.json"])===C.manifest_sha256&&manifest.files.length===12&&manifest.files.every(x=>H.bytes(files[x.path])===x.bytes&&H.sha256(files[x.path])===x.sha256&&H.git(files[x.path])===x.git_blob));
ck("complete inherited forty-one-path bce8 source packet",load("NextFive:verified")===true&&load("NextFive:readbacks").length===41&&load("NextFive:actual_map").every(x=>H.git(load("NextFive:files")[x.path])===x.sha));
const policy=JSON.parse(current[K.DIR+"/policy.json"]),pre=JSON.parse(current[K.DIR+"/prerequisites.json"]),imports=JSON.parse(current[K.DIR+"/imports.json"]),target=policy.targets[K.M];
ck("whole corrected policy and two workflow pins",H.sha256(current[K.DIR+"/policy.json"])===C.policy_sha256&&current[K.WORKFLOW].split(C.policy_sha256).length===3);
ck("same exact singleton source and complete full2 audit",policy.target_order.length===1&&policy.target_order[0]===K.M&&target.source_sha256==="cd0ed1422c94d847f91a534b5b3f803a60aad137857ebb0479418bccd0d060fb"&&target.audit_sha256==="66dbb10cd94c9f383784e1d920a98bca397fba6e49e2f90597140375c24b6779"&&H.sha256(current[target.source_file])===target.source_sha256&&H.sha256(current[target.audit_file])===target.audit_sha256&&target.endpoints.length===2&&target.new_endpoints.length===2&&target.definition_endpoints.length===0);
ck("original334 plus one source graph and no H or G6 imports",Object.values(policy.input_modules).reduce((n,v)=>n+v.length,0)===334&&Object.values(policy.expected_provenance_counts).reduce((a,b)=>a+b,0)===334&&Object.keys(imports).length===335&&JSON.stringify(imports[K.M])===JSON.stringify(["P196.Direct196Overflow.AZeroProductChoiceCompleteness"])&&policy.scope.accepted_inputs===334&&policy.scope.closure_modules===335&&policy.scope.target_modules===1&&policy.scope.new_mathematical_endpoints===2&&policy.scope.definition_theorem_credit===undefined&&policy.scope.definition_api_checks===0);
ck("current program pins all exact and earlier557 retained",Object.keys(policy.program_sha256).length===584&&Object.entries(current).filter(([p])=>p.startsWith(K.DIR+"/")&&p!==K.DIR+"/policy.json").every(([p,s])=>policy.program_sha256[p]===H.sha256(s))&&Object.entries(load("H4:current_bodies")).filter(([p])=>p.startsWith("calculation/direct196_odd_overflow_5c8c/isolated/b_zero_tail_stage1/")&&p.endsWith("/policy.json")).every(([,s])=>Object.entries(JSON.parse(s).program_sha256).every(([p,h])=>policy.program_sha256[p]===h)));
ck("three fresh prerequisite command digests match actual current bodies",["fresh_control_command","fresh_historical_contract_command","fresh_original_three_command"].every(k=>pre[k].sha256===H.sha256(current[pre[k].path])));
ck("26 commands and6194 genuine prerequisite declarations",pre.required_command_count===26&&pre.required_test_count===6194&&pre.retained_C_test_count===4332&&pre.fresh_control_command.test_count===226&&pre.fresh_historical_contract_command.test_count===1320&&pre.fresh_original_three_command.test_count===316&&!current[K.DIR+"/test_b_five_m4_upper_cut.py"].includes("fresi_original_three_command"));
ck("both actual current branch guards retained",policy.branch===C.branch&&current[K.DIR+"/common.py"].includes(C.branch)&&current[K.DIR+"/prepare_original314.py"].includes(C.branch));
ck("unchanged oneCPU8GiB1200s proof limits and official runtime",policy.limits.threads===1&&policy.limits.cpu_affinity_count===1&&policy.limits.address_space_bytes===8589934592&&policy.limits.proof_action_cpu_seconds===1200&&policy.limits.proof_action_wall_seconds===1200&&policy.limits.workflow_timeout_minutes===40&&policy.runtime.checker_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f"&&policy.runtime.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&policy.runtime.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
ck("39 whole workflow sources and sole selected branch match",wi.entries.length===39&&wi.entries.every(e=>H.sha256(e.complete_source)===e.selected.sha256&&H.git(e.complete_source)===e.selected.git_blob)&&wi.entries.filter(e=>e.selector_matches).length===1&&wi.entries.find(e=>e.selector_matches).path===K.WORKFLOW);
ck("native exact push and original owned group",current[K.WORKFLOW].includes("on:\n  push:\n    branches: ["+C.branch+"]\n")&&current[K.WORKFLOW].includes("concurrency:\n  group: "+C.groups[0]+"\n  cancel-in-progress: false\n")&&!current[K.WORKFLOW].includes("workflow_dispatch:"));
ck("whole retained C manual output restored without fixture weakening",H.sha256(current[".github/workflows/research-direct196-a-post36-stage1-outputs.yml"])==="c21d6c9ccb4e811ac0d752d2914e445d7efcb03ef5101db3a789badb20d2de4a"&&policy.retained_stage1.output_workflow_sha256==="c21d6c9ccb4e811ac0d752d2914e445d7efcb03ef5101db3a789badb20d2de4a");
for(const key of ["retained_stage1","retained_finite8","retained_b_finite3","retained_b_finite6"]){const v=policy[key];for(const type of ["native_workflow","output_workflow"]){if(v?.[type+"_file"])ck("retained workflow exact "+key+"/"+type,wi.entries.find(e=>e.path===v[type+"_file"])?.selected.sha256===v[type+"_sha256"]);}}
const reviews=load("NextFiveFix:controlReviews");
ck("two independent exact corrected-candidate closure reviews",Array.isArray(reviews)&&reviews.length===2&&new Set(reviews.map(r=>r.reviewer)).size===2&&reviews.every(r=>r.candidate===C.candidate&&r.whole_body_exact===true&&r.actual_path_exact===true&&r.failed===0&&r.blocking_findings===0));
const orig=JSON.parse(load("NextFive:exact_source_peer_original_body")),delta=JSON.parse(load("NextFive:exact_source_peer_delta_body"));
ck("unchanged independent full2 source peer and exact19-check delta",orig.status==="SOURCE_REVIEW_PASS"&&orig.counts.passed===56&&orig.counts.failed===0&&delta.summary.passed===19&&delta.summary.failed===0&&H.sha256(current[target.source_file])===target.source_sha256);
const providers=load("NextFiveFix:providerValidation:"+label);
ck("same-snapshot twelve original334 provider metadata checks",!!providers&&providers.passed===12&&providers.failed===0&&providers.archive_requests===0&&providers.object_requests===0&&providers.log_requests===0);
const cache=load("NextFiveFix:foreignCache")||{},foreign=[],pending=[];
for(const status of ["queued","in_progress","waiting","requested","pending"]){
 const page=parsed["active_"+status];ck(status+" complete active-run page",page.total_count===page.workflow_runs.length&&page.total_count<100);
 for(const run of page.workflow_runs){
  ck("run "+run.id+" actual status and repository",run.status===status&&run.repository?.full_name===C.R);
  ck("run "+run.id+" outside reserved activation",run.head_sha!==C.candidate&&run.head_branch!==C.branch);
  const f=cache[run.head_sha+"|"+run.path],exact=!!f&&f.head===run.head_sha&&f.path===run.path&&typeof f.source==="string"&&H.sha256(f.source)===f.source_sha256&&H.git(f.source)===f.source_git;
  ck("run "+run.id+" complete exact foreign source",exact);
  const disjoint=exact&&typeof f.group==="string"&&C.groups.every(g=>g.toLowerCase()!==f.group.toLowerCase())&&(f.narrow_peer||f.owner_disposition||f.scope||f.generic_guard);
  ck("run "+run.id+" reviewed noncollision with both owned groups",disjoint);
  if(!exact||!disjoint)pending.push({run_id:run.id,head:run.head_sha,path:run.path});
  else foreign.push({run_id:run.id,status,head:run.head_sha,path:run.path,group:f.group,source_sha256:f.source_sha256,source_git:f.source_git,narrow_peer:f.narrow_peer||null,owner_disposition:f.owner_disposition||null,prior_review_scope:f.scope||null,generic_guard:f.generic_guard||"Prior exact immutable source disposition preserved; generic flags unchanged."});
 }
}
const result={label,status:"FRESH_INDEPENDENT_FULL2_NATIVE_ADMISSION",checks,pass:checks.every(x=>x.pass),remaining_failures:checks.filter(x=>!x.pass),pending_foreign:pending,foreign,original_payload_acquisitions:0,original_log_requests:0,ref_mutations:0};
store("NextFiveFix:evaluation:"+label,result);return result;
};}
