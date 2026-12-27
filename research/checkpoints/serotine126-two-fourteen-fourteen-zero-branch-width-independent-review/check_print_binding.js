function reviewPrintOnly(I,role,H){
 const checks=[],ck=(id,ok,detail)=>checks.push({id,pass:!!ok,detail}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),f=I.files;
 const current={source:f[role+"_source"],audit:f[role+"_audit"],binding:f[role+"_binding"],receipt:f[role+"_receipt"]},old=role==="v0"?I.old_v0:I.old_width,doc=JSON.parse(current.binding.content);
 const names=role==="v0"?["actual196_nine_sixteen_three_six_impossible","actual196_two_fourteen_fourteen_zero_branch_fourth_selection"]:["actual196_nine_sixteen_three_fifteen_width_nine_impossible","actual196_two_fourteen_fourteen_zero_branch_width"];
 const module="P196.Actual196NongrowthAdjacency."+(role==="v0"?"TwoFourteenFourteenZeroBranchFourthSelection":"TwoFourteenFourteenZeroBranchWidth");
 const oldS=old.source.content,newS=current.source.content,sourceCore=current.source.binding.commit,final=current.receipt.binding.commit;
 function raw(s,n){const at=s.indexOf("theorem "+n)+("theorem "+n).length;return s.slice(at,s.indexOf(":=",at));}
 for(const[k,r]of Object.entries(current)){
   ck("whole_pin:"+k,eq(H(r.content),r.pin),"Complete current UTF8 body.");
   ck("actual_leaf:"+k,r.pin.git_blob===r.binding.entry.sha&&r.pin.bytes===r.binding.entry.size,"Actual tree leaf matches complete returned body.");
   const b=r.binding,m=I.metadata[b.commit],parts=b.path.split("/");
   ck("actual_path:"+k,m?.tree.sha===b.parents[0]?.tree&&parts.length===b.parents.length&&b.parents.every((p,i)=>{const t=I.actual_trees[p.tree];return t?.sha===p.tree&&!t.truncated&&p.entry.path===parts[i]&&t.tree.some(x=>eq(x,p.entry))&&(i+1===parts.length||p.entry.sha===b.parents[i+1].tree);})&&eq(b.entry,b.parents.at(-1).entry),"Actual complete commit/tree/path chain.");
 }
 const suffix="\n"+names.map(n=>"#print axioms "+module+"."+n).join("\n")+"\n";
 ck("exact_full_source_prefix",newS===oldS+suffix,"Every original byte retained; only the exact two-command suffix is appended.");
 ck("exact_append_bytes",H(suffix).bytes===(role==="v0"?290:274),"Exact current frame length.");
 ck("no_old_prints",(oldS.match(/^#print axioms /gm)||[]).length===0,"Historical source genuinely had zero prints.");
 ck("exact_two_current_prints",eq([...newS.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),names.map(n=>module+"."+n)),"Exactly one source command per selected endpoint.");
 ck("complete_audit_unchanged",current.audit.content===old.audit.content,"Entire imported audit preserved.");
 ck("binding_old_source",doc.original_source_commit===old.core.sha&&doc.original_source_path===old.source.binding.path&&eq(doc.original_source_pin,H(oldS)),"Historical proof-source authority preserved.");
 ck("binding_current_source",eq(doc.current_source_pin,H(newS))&&doc.appended_literal_text===suffix,"Current documented whole-source pin and exact suffix.");
 ck("binding_original_audit",doc.unchanged_audit.commit===old.core.sha&&doc.unchanged_audit.path===old.audit.binding.path&&eq(doc.unchanged_audit.pin,H(old.audit.content)),"Original audit authority is unchanged.");
 ck("binding_selected_names",eq(doc.selected_theorems,names.map(n=>module+"."+n)),"Exact selected theorem names.");
 for(let i=0;i<2;i++){
   ck("literal_type:"+i,raw(newS,names[i])===raw(oldS,names[i]),"Whole public type unchanged.");
   ck("audit_axiom_target:"+i,current.audit.content.includes("#print axioms "+module+"."+names[i]),"Source command agrees with original audit target.");
 }
 const sourceParent=role==="v0"?"4b54b886021c8ce416582b280e8f8ee8f5aae218":"f9bd104ce479403c8e467a3796ca7aac7a2e1202";
 ck("actual_source_parent",eq(I.metadata[sourceCore].parents.map(x=>x.sha),[sourceParent]),"Actual source receiving ancestry.");
 ck("actual_receipt_parent",eq(I.metadata[final].parents.map(x=>x.sha),[sourceCore]),"Actual receipt-only final ancestry.");
 const sd=I.deltas[role+"_source"],fd=I.deltas[role+"_final"];
 ck("exact_source_delta",sd.length===2&&sd.some(x=>x.path===current.source.binding.path&&x.status==="modified"&&x.before.sha===H(oldS).git_blob&&x.after.sha===H(newS).git_blob)&&sd.some(x=>x.path===current.binding.binding.path&&x.status==="added"),"One source append and one current-binding addition only.");
 ck("exact_final_delta",fd.length===1&&fd[0].status==="added"&&fd[0].path===current.receipt.binding.path,"One receipt addition only.");
 ck("source_bytes",H(newS).bytes===(role==="v0"?22457:23902),"Exact current byte count.");
 if(role==="v0"){
   ck("original_genuine_reference",doc.original_genuine_review.report_commit==="17741db3bee93b7c9dde6509b60c65cf0b3bc6ce"&&doc.original_genuine_review.final_commit==="3e198b2a50f1aff49c16264963ddf8bbb0b02607","Unchanged proof remains bound to its existing genuine review.");
 }else{
   ck("current_v0_dependency",doc.current_v0_dependency.source_commit==="81fc0ce40ebdbf4450a8ea74998ed9d75c5dde3b"&&doc.current_v0_dependency.final_commit==="f9bd104ce479403c8e467a3796ca7aac7a2e1202"&&eq(doc.current_v0_dependency.pin,H(f.v0_source.content)),"Current parent print generation explicitly bound.");
   ck("future_only_width",doc.selected_in_current_native_scope===false,"Width successor remains excluded from current native eight.");
 }
 ck("proof_bytes_unchanged",newS.slice(0,oldS.length)===oldS&&newS.slice(oldS.length)===suffix,"No theorem proof, binder, import or option changes.");
 ck("no_native_inference",Object.values(I.operations).every(x=>x===0),"Static current-source binding only.");
 return {schema:"p196-print-only-independent-review-v1",role,status:checks.every(x=>x.pass)?"SOURCE_BINDING_PASS_PROOF_UNCHANGED_NATIVE_PENDING":"SOURCE_BINDING_FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,reviewed_source:sourceCore,author_final:final,source:H(newS),audit:H(current.audit.content),audit_origin:old.core.sha,old_source:H(oldS),suffix_pin:H(suffix),public_types:names.map(n=>raw(newS,n)),endpoints:names.map(n=>module+"."+n),original_proof_reexecuted:false,operations:I.operations};
}
