function checkReceiverBinding(I,H){
 const checks=[],add=(label,pass)=>checks.push({label,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),C=JSON.parse(I.after["REVIEW_CONTRACT.json"]),R=JSON.parse(I.after["READINESS.json"]);
 add("actual source commit",/^[0-9a-f]{40}$/.test(I.core_commit)&&I.core_metadata.sha===I.core_commit);
 add("actual sole CASE4 seal parent",I.core_metadata.parents.length===1&&I.core_metadata.parents[0].sha===I.core_parent);
 for(const[name,field]of[["REVIEW_CONTRACT.json","reviewed_source_commit"],["READINESS.json","source_commit"]]){const a=JSON.parse(I.after[name]),b=JSON.parse(I.before[name]);add("actual binding "+name,b[field]===null&&a[field]===I.core_commit);a[field]=null;add("single-field inverse "+name,eq(a,b));}
 add("88 whole source file bindings",I.core_readbacks.length===88&&eq(I.core_readbacks.map(r=>r.path).sort(),I.expected_file_paths));
 add("every actual leaf exact",I.core_readbacks.every(r=>r.origin.commit===I.core_commit&&r.origin.path===I.prefix+"/"+r.path&&r.binding.entry.type==="blob"&&r.binding.entry.mode==="100644"&&r.binding.entry.sha===r.pin.git_blob&&r.binding.entry.size===r.pin.bytes&&/^[0-9a-f]{64}$/.test(r.pin.sha256)));
 add("all original path roots actual",I.core_readbacks.every(r=>r.binding.chain[0].tree===I.core_metadata.tree.sha));
 for(const[name,row]of Object.entries(I.programs))add("whole unchanged program "+name,eq(H(row.text),row.pin)&&I.core_readbacks.some(r=>r.path===name&&eq(r.pin,row.pin)));
 add("current receiver pin",eq(C.receiver_pin,I.programs["receive_originals.py"].pin));add("current validator pin",eq(C.validator_pin,I.programs["validate_originals.py"].pin));add("current workflow pin",eq(C.workflow_pin,I.programs["workflow_candidate.yml.txt"].pin));add("prepared plan pin",eq(C.prepared_plan_pin,I.programs["RECEIVE_PLAN.json"].pin));
 const P=JSON.parse(I.programs["RECEIVE_PLAN.json"].text);
 add("prepared plan remains unarmed",P.status==="PREPARED_NOT_AUTHORIZED_TO_RUN"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>P[k]===null));
 add("readiness remains unarmed",R.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["activation_base","root_review","independent_review"].every(k=>R[k]===null));
 add("current controls required",C.status==="AUTHOR_SOURCE_COMPLETE_CURRENT_CONTROLS_PENDING"&&C.two_distinct_non_author_reviewers_required===true);
 add("exact selected counts retained",R.group_count===2&&R.selected_modules===6&&R.full_endpoints===8&&R.selected_members===48);
 return{schema:"p196-two-original-receiver-binding-checks-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,source_checker_invocations:0,original_parser_invocations:0,native_processes:0};
}
