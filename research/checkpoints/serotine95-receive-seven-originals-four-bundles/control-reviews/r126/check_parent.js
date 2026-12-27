function checkReceiverParent(I,H){
 const out=[],c=(name,pass)=>out.push({name,pass:!!pass}),P=I.publication_parent,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),short=p=>p.slice(I.prefix.length+1);
 c("root_report_actual_parent",eq(P.report_metadata.parents.map(x=>x.sha),[I.author_seal.final_commit]));
 c("root_final_actual_parent",eq(P.final_metadata.parents.map(x=>x.sha),[P.report_metadata.sha]));
 c("root_only_five_control_additions",P.delta.length===5&&P.delta.every(x=>x.status==="added"&&short(x.path).startsWith("control-reviews/root_")));
 for(const[p,f]of Object.entries(P.files)){const h=H(f.content);c("root_control_custody:"+p,h.bytes===f.pin.bytes&&h.sha256===f.pin.sha256&&h.git_blob===f.pin.git_blob&&f.origin.commit===P.final_metadata.sha&&f.origin.entry.sha===h.git_blob&&f.origin.entry.size===h.bytes&&f.origin.parents[0].tree===P.final_metadata.tree.sha);}
 const R=JSON.parse(P.files[I.prefix+"/control-reviews/root_control.json"].content),C=JSON.parse(I.author_seal.files["REVIEW_CONTRACT.json"].content);
 c("root_scope_current_only",R.schema===C.report_schema&&R.status==="PASS"&&R.source_commit===I.source_commit&&R.checks_passed===87&&R.checks_failed===0);
 c("root_code_and_plan_exact",R.receiver_sha256===C.receiver_pin.sha256&&R.validator_sha256===C.validator_pin.sha256&&R.workflow_sha256===C.workflow_pin.sha256&&R.prepared_plan_sha256===C.prepared_plan_pin.sha256);
 c("root_distinct_reviewer",R.reviewer!=="R126 / earlier_witness_source"&&R.reviewer!=="Incoming / incoming_repair_gate");
 return out;
}
