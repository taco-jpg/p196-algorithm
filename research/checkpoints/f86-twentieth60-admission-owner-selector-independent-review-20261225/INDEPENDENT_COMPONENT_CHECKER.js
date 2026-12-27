"use strict";
function verifyOwnerRepairComponent(I,H) {
 const F=I.files,R=I.reference,eq=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint,J=n=>JSON.parse(F[n]),C=[],ck=(name,pass)=>C.push({name,pass:!!pass});
 const D=J("CONTROLLER_SELECTOR_DELTA.json"),S=J("REPAIR_SCOPE.json"),o=D.operations[0],old=F["reference/run_gate.py"],now=F["run_gate.py"],oldMirror=F["reference/CASE60_PROVIDER_CURRENT.py.txt"],mirror=F["CASE60_PROVIDER_CURRENT.py.txt"],A=J("reference/ROOT_NATIVE_ACCEPTANCE.json");
 ck("candidate exact raw identity",I.raw_commit.sha==="4b716aaf83b5ce12ab91685baf71c52a10b113e0"&&I.raw_commit.tree.sha==="f64bdc0cffda81f8ec5fc8374f8c697f2f159937");
 ck("sole original gate parent",I.raw_commit.parents.length===1&&I.raw_commit.parents[0].sha==="6b90d72edaaaa409958a5c61193d1f29161983f3");
 ck("actual18 body tree",I.rows.length===18&&H.buildGitTree(I.rows,H).sha==="a6725722007fc04eaac2cb517b681b4d71904558");
 for(const r of I.rows)ck("whole body identity:"+r.path,["bytes","sha256","git_blob_sha1","mode"].every(k=>fp(F[r.path])[k]===r[k]));
 ck("whole baseline controller exact",old===R["run_gate.py"]&&fp(old).sha256==="9f754d25b2023fb7d5afb00efd7c402bcc44eb04f7bda0d3a0fd3477926f867d");
 ck("whole baseline mirror exact",oldMirror===R["CASE60_PROVIDER_CURRENT.py.txt"]);
 ck("single exact logical operation",D.operations.length===1&&o.before==='and acceptance["admission_owner"] == {"agent":64,"owner":"bowen"}'&&o.after==='and acceptance["admission_owner"] == "Root64 / bowen"');
 for(const [name,a,b]of [["controller",old,now],["provider mirror",oldMirror,mirror]]){
  ck(name+" unique before",a.split(o.before).length===2);ck(name+" unique after",b.split(o.after).length===2);
  ck(name+" whole forward",a.replace(o.before,o.after)===b);ck(name+" whole inverse",b.replace(o.after,o.before)===a);
 }
 ck("exact authentic owner type and value",typeof A.admission_owner==="string"&&A.admission_owner==="Root64 / bowen");
 ck("genuine complete admission unchanged",F["reference/ROOT_NATIVE_ACCEPTANCE.json"]===R["case_admission/ROOT_NATIVE_ACCEPTANCE.json"]);
 ck("genuine binding unchanged",F["reference/CASE59_ADMISSION_BINDING.json"]===R["CASE59_ADMISSION_BINDING.json"]);
 ck("both prior manifest bodies unchanged",F["reference/ACCEPTED_PREVIOUS59_IMPORTS.json"]===R["case_admission/ACCEPTED_PREVIOUS59_IMPORTS.json"]&&F["reference/original59_accepted_imports.json"]===R["original59/accepted_imports.json"]);
 const N=D.native_unit,unit=s=>s.slice(s.indexOf(N.start_marker),s.indexOf(N.following_marker));
 ck("native3921 whole unchanged",unit(old)===unit(now)&&fp(unit(now)).bytes===3921&&fp(unit(now)).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 ck("whole downstream current provider unchanged",now.slice(now.indexOf('    actual = acceptance["actual"]'),now.indexOf("def validate_current_source_boundary("))===old.slice(old.indexOf('    actual = acceptance["actual"]'),old.indexOf("def validate_current_source_boundary(")));
 ck("whole current source validator and native main unchanged",now.slice(now.indexOf("def validate_current_source_boundary("))===old.slice(old.indexOf("def validate_current_source_boundary(")));
 const P=JSON.parse(R["gate_pins.json"]);
 ck("target source/audit descriptor unchanged",eq(S.source,P.targets[0]));
 ck("scope60_1_1_3 unchanged",eq(S.scope,P.new_scope));
 ck("consumer1200 limits unchanged",eq(S.limits,P.limits));
 ck("supplier300 limits unchanged",eq(S.supplier_limits,JSON.parse(R["CASE59_ADMISSION_BINDING.json"]).supplier_limits));
 ck("workflow and manifest whole identities unchanged",fp(R["WORKFLOW.yml"]).sha256===S.workflow_unchanged.sha256&&fp(R["accepted_imports.json"]).sha256===S.accepted60_manifest_unchanged.sha256);
 ck("corrected original verifier unchanged",fp(R["original_data_current/VERIFY_TWENTIETH60_ORIGINAL.js"]).sha256===S.verifier_unchanged.sha256);
 ck("no retry authority implied",S.enabled===false&&S.fresh_native_claim===null&&S.actual_retry_head===null&&S.actual_retry_run===null&&S.new_object===null);
 const failed=C.filter(x=>!x.pass);
 return {schema:1,status:failed.length?"FAIL_STRICT_OWNER_SELECTOR_COMPONENT":"PASS_STRICT_OWNER_SELECTOR_COMPONENT_UNEXECUTED",check_count:C.length,failed_count:failed.length,failed,checks:C,execution:{controller:0,project_helper:0,Lean:0,native:0,decoder:0,original_verifier:0,original_provider:0,historical_suites:0}};
}
