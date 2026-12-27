function checkCurrentReceiverPacket(J,H,checkOriginal){
 const historical=checkOriginal(J.original,H),checks=[];
 const ck=(name,ok)=>checks.push({name,passed:!!ok});
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const O=J.original,V=J.revision,F={...O.files,...V.files},P=JSON.parse(F["RECEIVE_PLAN.json"]);
 const before=JSON.parse(O.files["RECEIVE_PLAN.json"]),Q=JSON.parse(F["FIVE_WORKFLOW_EXCLUSION.json"]),C=J.current_contract;
 const added=".github/workflows/research-serotine95-five-exterior-union93.yml";
 ck("current source has actual authenticated identity",V.metadata.sha===V.source_commit&&/^[0-9a-f]{40}$/.test(V.source_commit));
 ck("current source is sole child of original core",eq(V.metadata.parents.map(p=>p.sha),[O.source_commit]));
 ck("current source tree is actual nonempty SHA",/^[0-9a-f]{40}$/.test(V.metadata.tree.sha));
 ck("exact two actual revision paths",eq(V.delta.map(x=>x.path).sort(),[O.prefix+"/FIVE_WORKFLOW_EXCLUSION.json",O.prefix+"/RECEIVE_PLAN.json"]));
 ck("exact one modified plan and one added qualification",V.delta.find(x=>x.path.endsWith("/RECEIVE_PLAN.json")).status==="modified"&&V.delta.find(x=>x.path.endsWith("/FIVE_WORKFLOW_EXCLUSION.json")).status==="added");
 ck("both revision bodies fully read with exact pins",V.readbacks.length===2&&V.readbacks.every(x=>eq(H(x.body),x.pin)&&Object.values(V.files).includes(x.body)));
 for(const d of V.delta){const name=d.path.slice(O.prefix.length+1);ck("actual current revision leaf "+name,d.after.mode==="100644"&&d.after.type==="blob"&&d.after.sha===H(F[name]).git_blob&&d.after.size===H(F[name]).bytes);}
 ck("qualification retains complete old plan",Q.exact_before===O.files["RECEIVE_PLAN.json"]&&eq(Q.before_pin,H(Q.exact_before)));
 ck("qualification retains complete current plan",Q.exact_after===F["RECEIVE_PLAN.json"]&&eq(Q.after_pin,H(Q.exact_after)));
 ck("exact FIVE exclusion added once",!before.forbidden_active_workflows.includes(added)&&P.forbidden_active_workflows.filter(x=>x===added).length===1&&Q.added_path===added);
 ck("all earlier exclusions retained in order",eq(P.forbidden_active_workflows,[...before.forbidden_active_workflows,added]));
 const inverse=JSON.parse(JSON.stringify(P));inverse.forbidden_active_workflows=before.forbidden_active_workflows;
 ck("plan inverse restores every previous byte",JSON.stringify(inverse,null,2)+"\n"===O.files["RECEIVE_PLAN.json"]&&Q.inverse_equal===true);
 ck("current plan retains all pending activation identities",P.status==="PREPARED_NOT_AUTHORIZED_TO_RUN"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>P[k]===null));
 ck("unchanged fixed original selection and limits",eq(P.original,before.original)&&eq(P.limits,before.limits)&&P.selected_member_count===24&&P.original_download_limit===1);
 const list=V.current_listing.obj;
 ck("all15 actual current files bound",Array.isArray(list)&&list.length===15&&Object.keys(F).length===15&&list.every(x=>typeof F[x.name]==="string"&&x.type==="file"&&x.sha===H(F[x.name]).git_blob&&x.size===H(F[x.name]).bytes));
 for(const name of ["receive_three.py","restore_received_git3.py","workflow_candidate.yml.txt"])ck("unchanged executable "+name,F[name]===O.files[name]&&list.find(x=>x.name===name).sha===H(O.files[name]).git_blob);
 ck("runtime reads every excluded workflow before receiving",F["receive_three.py"].includes('for name in config["forbidden_active_workflows"]:')&&F["receive_three.py"].includes('require(not (ROOT / relative(name)).exists(), "Another native/receiving workflow is still active")'));
 ck("current contract binds actual revised source",C.reviewed_source_commit===V.source_commit&&C.original_source_commit===O.source_commit&&C.source_programs_unchanged_since===O.source_commit);
 ck("current contract binds exact plan and executable pins",eq(C.prepared_plan_pin,H(F["RECEIVE_PLAN.json"]))&&eq(C.receiver_pin,H(F["receive_three.py"]))&&eq(C.restorer_pin,H(F["restore_received_git3.py"]))&&eq(C.workflow_pin,H(F["workflow_candidate.yml.txt"])));
 ck("current contract preserves two nonauthor controls",C.two_distinct_non_author_reviewers_required===true&&C.independent_control_approval===false&&C.activation_base===null);
 ck("current contract names all five exclusions",eq(C.forbidden_active_workflows,P.forbidden_active_workflows)&&C.forbidden_active_workflows.length===5);
 ck("no live workflow installed by either publication",[...O.delta,...V.delta].every(x=>!x.path.startsWith(".github/")));
 ck("all original/payload/native/ref operations remain zero",J.operations.original_requests===0&&J.operations.original_payload_reads===0&&J.operations.native_runs===0&&J.operations.ref_actions===0&&J.operations.python_execution===false);
 ck("original implementation checks remain separately reproducible",historical.status==="PASS"&&historical.checks_passed===153&&historical.checks_failed===0&&historical.model_count===35);
 return {schema:"p196-three-receiver-current-author-checks-v1",status:checks.every(x=>x.passed)&&historical.status==="PASS"?"PASS":"FAIL",current_source_commit:V.source_commit,current_revision_checks_passed:checks.filter(x=>x.passed).length,current_revision_checks_failed:checks.filter(x=>!x.passed).length,current_revision_checks:checks,inherited_implementation:{source_commit:O.source_commit,checks_passed:historical.checks_passed,checks_failed:historical.checks_failed,model_count:historical.model_count,result:historical},counts_are_separate:true,python_syntax_or_execution_tested:false,original_requests:0,native_processes:0,ref_actions:0,qualification:"The153 original implementation checks and35 explicit JavaScript models are reproduced from their complete saved inputs. Current checks bind only the precise FIVE exclusion successor and current source contract. No Python, receiver, native process or original request was executed."};
}
