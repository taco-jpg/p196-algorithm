"use strict";
function checkTwentiethControlContextJoin(F,H){
 const r=[],bad=[],ck=(name,ok)=>{r.push({name,pass:!!ok});if(!ok)bad.push(name);},J=n=>JSON.parse(F[n]),same=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint,pin=(s,p)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>fp(s)[k]===p[k]);
 const E=J("CURRENT_ORIGINAL_CONTEXT.json"),T=J("ROOT_INPUT_TEMPLATE.json"),D=J("CONTEXT_CONTROL_DELTA.json"),I=J("CONTROL_REVIEW_IDENTITY.json"),C=J("CURRENT_CONTROL_REVIEW.json"),P=J("reference/gate_pins.json"),Q=J("reference/CONTROL_REVIEW_REQUIREMENTS.json");
 ck("actual whole genuine control receipt",pin(F["CURRENT_CONTROL_REVIEW.json"],I.descriptor)&&I.complete_body_read===true);
 ck("actual control raw commit",I.actual_raw_commit.sha===I.descriptor.commit&&I.actual_raw_commit.parents.length===1&&I.actual_raw_commit.parents[0].sha===E.candidate.commit);
 ck("exact approved current candidate",C.candidate.commit===E.candidate.commit&&C.candidate.tree===E.candidate.whole_tree&&C.candidate.packet_tree===E.candidate.packet_tree&&C.candidate.root===E.candidate.root);
 ck("genuine current required status",C.status===Q.required_status&&C.status===I.descriptor.status);
 ck("current control descriptor inserted",same(E.authority.current_control_review,I.descriptor)&&I.descriptor.commit==="5598e6874cd402d5951027442e1c87b6ad80bae9");
 ck("native gate remains disabled",P.enabled===false&&C.enabled===false);
 ck("genuine approved scope",same(C.approved_scope,P.new_scope)&&same(C.approved_scope,E.scope));
 ck("genuine approved consumer limits",same(C.approved_limits,P.limits)&&P.limits.cpu_seconds===1200&&P.limits.wall_seconds===1200);
 ck("supplier resource separation preserved",E.authority.supplier_native_admission.supplier_limits.cpu_seconds===300&&E.authority.supplier_native_admission.supplier_limits.wall_seconds===300);
 ck("genuine complete CODE map",same(C.approved_code_sha256,P.code_sha256)&&Object.keys(C.approved_code_sha256).length===11);
 ck("genuine immutable current file map",same(C.approved_immutable_input_sha256,Object.fromEntries(Object.entries(P.files).filter(([n])=>n!=="INDEPENDENT_CONTROL_REVIEW.json")))&&Object.keys(C.approved_immutable_input_sha256).length===3983);
 ck("workflow and handoff approvals exact",C.approved_workflow_sha256===P.files["WORKFLOW.yml"]&&C.approved_input_handoff_sha256===P.files[Q.approved_handoff_file]);
 ck("current fence5 receipt snapshot",same(C.current_claim,E.authority.native_task_snapshot.task)&&C.current_claim.fence===5);
 ck("full boundary remains17 14 five",C.original_binders===17&&C.original_premises===14&&C.conclusion_implications===5);
 ck("template control commit exact",T.control_review_commit===I.descriptor.commit&&T.actual.control_review_binding.review_commit===I.descriptor.commit);
 ck("template exact current control whole identity",pin(F["CURRENT_CONTROL_REVIEW.json"],T.actual.control_review_binding)&&same(T.required_current_resolution.final_control,I.descriptor));
 ck("actual original and activation fields still empty",E.authority.activation===null&&Object.values(E.actual).every(v=>v===null)&&T.actual.head===null&&T.actual.run_id===null&&T.actual.job_id===null&&T.actual.attempt===null&&T.actual.original_log_binding===null&&T.actual.active_pins_binding===null);
 ck("only seven exact metadata operations",D.operations.length===7);
 for(const item of [["CURRENT_ORIGINAL_CONTEXT.json","before_context","after_context"],["ROOT_INPUT_TEMPLATE.json","before_template","after_template"]]){
  const [file,before,after]=item,old=F["prior/"+file],current=F[file];
  ck(file+" before whole pin",pin(old,D[before]));ck(file+" current whole pin",pin(current,D[after]));
  const f=JSON.parse(old),b=JSON.parse(current);
  for(const op of D.operations.filter(x=>x.file===file)){let node=f;for(const k of op.path.slice(0,-1))node=node[k];ck(file+" before value "+op.path.join("."),same(node[op.path.at(-1)],op.before));node[op.path.at(-1)]=op.after;}
  for(const op of D.operations.filter(x=>x.file===file).slice().reverse()){let node=b;for(const k of op.path.slice(0,-1))node=node[k];node[op.path.at(-1)]=op.before;}
  ck(file+" full forward exact",JSON.stringify(f,null,2)+"\n"===current);ck(file+" full inverse exact",JSON.stringify(b,null,2)+"\n"===old);
 }
 const G=J("GRAFT_PROVENANCE.json");
 ck("all18 exact reused file identities",G.whole_exact_reuses.length===18&&G.whole_exact_reuses.every(x=>pin(F[x.path],x)));
 ck("no verifier decoder or native execution",D.original_verifier_invocations===0&&D.compact_decoder_invocations===0&&D.native_execution===0);
 return{schema:1,status:bad.length?"FAIL_CONTROL_CONTEXT_JOIN":"PASS_GENUINE_CONTROL_CONTEXT_JOIN_INACTIVE",check_count:r.length,failed_count:bad.length,failed:bad,checks:r,original_verifier_invocations:0,compact_decoder_invocations:0,native_execution:0,current_original_context_independent_review:"PENDING_UNIFORM"};
}
