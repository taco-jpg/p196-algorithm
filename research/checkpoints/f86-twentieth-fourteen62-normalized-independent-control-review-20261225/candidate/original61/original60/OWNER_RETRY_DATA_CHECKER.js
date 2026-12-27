"use strict";
function verifyTwentiethOwnerRetry(input,H){
 const F=input.files,rows=input.rows,C=[],bad=[],ck=(name,ok)=>{C.push({name,pass:!!ok});if(!ok)bad.push(name);},J=n=>JSON.parse(F[n]),eq=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint;
 const pin=(s,p)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>p[k]===undefined||fp(s)[k]===p[k]);
 const P=J("gate_pins.json"),Q=J("CONTROL_REVIEW_REQUIREMENTS.json"),B=J("history/failed_first_twentieth/gate_pins.json"),R=J("RETRY_BASELINE_RECOVERY.json"),A=J("ACTUAL_NATIVE_CLAIM.json"),D=J("CONTROLLER_DELTA.json"),W=J("WORKFLOW_DELTA.json"),API=J("ORIGINAL_INPUT_API_CONTRACT.json"),by=Object.fromEntries(rows.map(x=>[x.path,x]));
 ck("complete unique current file rows",rows.length===Object.keys(by).length&&rows.length===Q.current_file_count);
 ck("complete current pin count",Object.keys(P.files).length===rows.length-1&&Q.pin_count===rows.length-1&&Q.immutable_approval_count===rows.length-2);
 ck("exact current pin domain",eq(Object.keys(P.files).sort(),rows.map(x=>x.path).filter(n=>n!=="gate_pins.json").sort()));
 ck("all current row hashes agree",Object.entries(P.files).every(([n,h])=>by[n]?.sha256===h));
 const recipe=J("OWNER_RETRY_DATA_INPUT_RECIPE.json");
 ck("all complete recipe texts match current rows",recipe.paths.every(n=>typeof F[n]==="string"&&by[n]&&pin(F[n],by[n])));
 const arc=Object.fromEntries(R.archived_before.map(x=>[x.path,x])),oldRows=[];
 let recover=true;for(const n of [...Object.keys(B.files),"gate_pins.json"]){const a=arc[n],r=by[a?a.archive:n],h=n==="gate_pins.json"?arc[n].sha256:B.files[n];if(!r||r.sha256!==h)recover=false;if(r)oldRows.push({...r,path:n});}
 ck("all3985 failed-gate identities recover",recover&&oldRows.length===3985);
 ck("complete recovered6b90 tree",H.buildGitTree(oldRows,H).sha===R.baseline.packet_tree&&R.baseline.packet_tree==="b38cbb3c6e9195f26d314c03706e0318cffa3331");
 ck("all11 archived before bodies exact",R.archived_before.length===11&&R.archived_before.every(x=>pin(F[x.archive],x)));
 for(const [name,d]of [["run_gate.py",D],["WORKFLOW.yml",W]]){
  const old=F["history/failed_first_twentieth/"+name],now=F[name];ck(name+" full before identity",pin(old,d.baseline));ck(name+" full current identity",pin(now,d.current));
  let f=old,b=now;for(const x of d.operations){ck(name+" unique forward "+x.label,f.split(x.before).length===2);f=f.replace(x.before,x.after);}for(const x of d.operations.slice().reverse()){ck(name+" unique inverse "+x.label,b.split(x.after).length===2);b=b.replace(x.after,x.before);}
  ck(name+" complete forward",f===now);ck(name+" complete inverse",b===old);
 }
 ck("exact five controller seven workflow operations",D.operations.length===5&&W.operations.length===7);
 const rd=J("owner_repair/CONTROLLER_SELECTOR_DELTA.json"),rr=J("owner_repair_review/INDEPENDENT_REPAIR_REVIEW.json");
 ck("genuine exact owner correction review",rr.schema===1&&rr.status==="PASS_STRICT_ADMISSION_OWNER_SELECTOR_REPAIR_UNEXECUTED"&&rr.candidate.commit==="4b716aaf83b5ce12ab91685baf71c52a10b113e0"&&pin(F["owner_repair_review/INDEPENDENT_REPAIR_REVIEW.json"],Q.genuine_component_review));
 ck("approved owner proof remains exact",pin(F["owner_repair/run_gate.py"],rd.current)&&pin(F["CASE60_PROVIDER_CURRENT.py.txt"],rd.provider_mirror.after));
 let justOwner=F["run_gate.py"];for(const x of D.operations.slice(1).reverse())justOwner=justOwner.replace(x.after,x.before);ck("only route authority beyond reviewed owner fix",justOwner===F["owner_repair/run_gate.py"]);
 const N=D.native_unit_unchanged,unit=s=>s.slice(s.indexOf(N.start_marker),s.indexOf(N.following_marker));
 ck("exact native3921 unchanged",unit(F["run_gate.py"])===unit(F["history/failed_first_twentieth/run_gate.py"])&&pin(unit(F["run_gate.py"]),N)&&N.bytes===3921);
 ck("strict exact admission owner string",J("case_admission/ROOT_NATIVE_ACCEPTANCE.json").admission_owner==="Root64 / bowen"&&F["run_gate.py"].includes(rd.operations[0].after)&&!F["run_gate.py"].includes(rd.operations[0].before));
 ck("unchanged accepted60 manifest",P.files["accepted_imports.json"]===B.files["accepted_imports.json"]&&J("accepted_imports.json").imports.length===60);
 ck("full target source audit and authority unchanged",eq(P.targets,B.targets)&&eq(P.source_authorities,B.source_authorities)&&eq(P.runtime,B.runtime)&&eq(P.closure,B.closure));
 ck("scope60 one full endpoint and three stages",eq(P.new_scope,{accepted_inputs:60,new_modules:1,new_endpoints:1,native_stages:3})&&eq(P.new_scope,B.new_scope));
 ck("consumer1200 supplier300 unchanged",eq(P.limits,B.limits)&&P.limits.cpu_seconds===1200&&P.limits.wall_seconds===1200&&API.supplier_limits.cpu_seconds===300&&API.supplier_limits.wall_seconds===300);
 ck("exact genuine new claim",eq(A.task,J("retry_authority/OWNER_STRING_NATIVE_CLAIM.json"))&&A.task.taskId==="p196-r64-fourteen-three-nine-seven-twentieth-owner-string-native-60-1-1"&&A.task.fence===1&&A.task.agentNumber===64&&A.task.owner==="bowen"&&A.task.status==="active"&&A.task.resultEventId===null);
 ck("task lease interval exact",A.task.expiresAt-A.task.updatedAt===900000);
 ck("current pins and requirements bind fresh claim",P.native_task===A.task.taskId&&P.native_task_fence===1&&eq(Q.current_claim,A.task));
 ck("new branch and workflow exact",P.proposed_branch==="research/f86-twentieth60-owner-string-native-20261225"&&P.proposed_workflow===".github/workflows/research-f86-twentieth60-owner-string-native-20261225.yml");
 ck("strict code claim and fence constants",F["run_gate.py"].includes('TASK = "'+A.task.taskId+'"')&&F["run_gate.py"].includes("NATIVE_FENCE = 1"));
 ck("only current controller CODE hash changes",Object.keys(P.code_sha256).length===11&&Object.entries(B.code_sha256).every(([n,h])=>n==="run_gate.py"?P.code_sha256[n]===fp(F[n]).sha256:P.code_sha256[n]===h)&&eq(P.code_sha256,Q.approved_code_sha256));
 ck("receipt and producer schemas remain exact",P.schema===B.schema&&F["run_gate.py"].includes("SCHEMA = 'p196-r64-fourteen-three-nine-seven-twentieth-native-v1'")&&F["WORKFLOW.yml"].includes("'p196-r64-fourteen-three-nine-seven-twentieth-evidence-export-v1'"));
 ck("original verifier21751 remains exact",P.files[API.verifier.file]===B.files[API.verifier.file]&&pin(F[API.verifier.file],API.verifier)&&API.verifier.bytes===21751);
 ck("allthree codec exports and codec bytes unchanged",eq(API.codec.required_exports,["decodeCompactProjection","compactBase64Decode","compactUTF8"])&&P.files[API.codec.file]===B.files[API.codec.file]);
 ck("nine projection contract unchanged",P.files["CURRENT_PROJECTION_CONTRACT.json"]===B.files["CURRENT_PROJECTION_CONTRACT.json"]);
 const fail=J("prior_failure/ROOT_FAILURE_BOUNDARY.json");
 ck("failed old route identity preserved",fail.head==="22ff53f6992dae33eda88b7e3ac0d47267895346"&&fail.run_id===52139994827&&fail.job_id===161226459283&&fail.native_acceptance===false&&fail.native_run_json===null);
 ck("old original counters preserved",fail.log_acquisitions===1&&fail.artifact_acquisitions===0&&fail.compact_decoder_invocations===1&&fail.success_verifier_invocations===0);
 ck("current retry original counters zero",Object.values(API.current_Twentieth_invocations).every(x=>x===0));
 ck("pending genuine current control and disabled gate",P.enabled===false&&J("INDEPENDENT_CONTROL_REVIEW.json").current_approval===false&&J("CURRENT_GATE_STATUS.json").current_genuine_control_review===null);
 ck("new actual head run object null",API.actual_new_head===null&&API.actual_new_run===null&&API.actual_new_object===null);
 const cfg=J("CONFIG_DELTA.json");ck("all11 config before images",cfg.operations.length===11&&cfg.operations.every(x=>pin(F[x.archived_before_file],x.before)));
 ck("all noncyclic current config after pins",cfg.operations.filter(x=>x.after).every(x=>pin(F[x.path],x.after)));
 ck("current cfg self and pins sealed by complete rows",cfg.operations.filter(x=>!x.after).every(x=>pin(F[x.path],by[x.path])));
 ck("historical proof control and original suites not rerun",J("RETRY_HISTORY_QUALIFICATION.json").old_suites_rerun===false&&recipe.historical_suites_rerun===false);
 return{schema:1,status:bad.length?"FAIL_OWNER_STRING_RETRY_DATA":"PASS_OWNER_STRING_RETRY_CURRENT_DATA_INACTIVE",check_count:C.length,failed_count:bad.length,failed:bad,checks:C,execution:"Pure current DATA only; no controller/helper/verifier/codec/Lean/native/original/ref action",historical_suites_rerun:false};
}
