function reviewRepairThreeFinal(i,U,G){
 const checks=[],c=(name,ok)=>checks.push({name,pass:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=s=>({bytes:U.utf8encode(s).length,sha256:U.sha256(U.utf8encode(s)),git_blob:G(U.utf8encode(s),U)});
 const F=i.coreFiles,B=i.bindingFiles,j=(fs,n)=>JSON.parse(fs[n].content),d=j(B,"FINAL_BINDING_DELTA.json"),a=j(B,"PUBLICATION_ANCESTRY_AMENDMENT.json"),s=j(B,"scope.json"),contract=j(B,"CONTROL_REVIEW_CONTRACT.json"),r=JSON.parse(i.finalReceipt);
 const core=i.core.sha,custody=i.custody.sha,binding=i.binding.sha,final=i.final.sha;
 c("actual core",core==="99fe4fd06d7f738705829e4bf91de960c0fe16f7");
 c("custody sole core parent",eq(i.custody.parents.map(x=>x.sha),[core]));
 c("binding sole custody parent",eq(i.binding.parents.map(x=>x.sha),[custody]));
 c("actual final ordered parents",eq(i.final.parents.map(x=>x.sha),[core,binding]));
 c("unfulfilled final parent plan disclosed",i.finalParentAmendment.original_plan_fulfilled===false&&i.finalParentAmendment.requested_sole_parent===binding&&eq(i.finalParentAmendment.actual_ordered_parents,[core,binding]));
 c("receipt-only final delta",i.finalDelta.changes.length===1&&i.finalDelta.changes[0].path===i.prefix+"/PUBLICATION_READBACK.json");
 c("whole final receipt pin",eq(pin(i.finalReceipt),{bytes:147789,sha256:"2e94e92d78d267f85070e1f4b34717be35ba3c8c804d32dceb3f5cc9d6df5645",git_blob:"29e8986f060bcc978ed0a4a997eae4f25d9f03af"}));
 c("current contract binds core",contract.reviewed_commit===core&&contract.source_snapshot===core);
 c("current roles unchanged",eq(contract.roles,j(F,"CONTROL_REVIEW_CONTRACT.json").roles));
 const oldScope=j(F,"scope.json");c("only source_commit bound",s.source_commit===core&&eq(Object.keys(s).filter(k=>!eq(s[k],oldScope[k])),["source_commit"]));
 c("unfrozen pending controls",s.status==="UNFROZEN"&&s.activation_base===null&&s.root_control_review===null&&s.independent_control_review===null);
 c("five complete frames",d.frames.length===5&&d.core_frame_count===5);
 const lookup=(v,p)=>{for(const k of p){if(v===null||typeof v!=="object"||!Object.prototype.hasOwnProperty.call(v,k))return{exists:false};v=v[k];}return{exists:true,value:v};};let leaves=0;
 for(const f of d.frames){c("whole before "+f.path,F[f.path]?.content===f.before_text&&eq(pin(f.before_text),f.before));c("whole after "+f.path,B[f.path]?.content===f.after_text&&eq(pin(f.after_text),f.after));const x=JSON.parse(f.before_text),y=JSON.parse(f.after_text),seen=new Set();c("all actual changed leaves "+f.path,f.changed_json_leaves.every(q=>{const b=lookup(x,q.path),a=lookup(y,q.path),k=JSON.stringify(q.path),fresh=!seen.has(k);seen.add(k);return fresh&&b.exists===q.before_exists&&a.exists===q.after_exists&&(!b.exists||eq(b.value,q.before))&&(!a.exists||eq(a.value,q.after))&&(b.exists!==a.exists||!eq(b.value,a.value));}));leaves+=f.changed_json_leaves.length;}
 c("116 verified leaves",leaves===116&&d.changed_json_leaf_count===116);
 c("eight documentary replacements",i.bindingDelta.changes.length===8&&i.bindingDelta.changes.every(x=>B[x.path.slice(i.prefix.length+1)]));
 c("no post-core executable/source/review edits",d.executable_source_audit_selected_review_changed===false&&a.source_controller_workflow_selected_review_bytes_unchanged===true);
 c("original core plan disclosed",a.original_plan_fulfilled===false&&eq(a.original_planned_parents,["02c98ee1433b3b14993dd53c6ea7f1fab827209b","d7e63c2001cd7172551772fa33ac746c8f662950"]));
 c("actual core ordered parents",eq(a.actual_ordered_parents,i.core.parents.map(x=>x.sha)));
 c("d7 is provenance only",a.original_receipt_final_is_provenance_only===true&&d.original_d7_final_is_provenance_only===true);
 c("current equivalent source final",a.current_equivalent_source_review_final===custody&&d.actual_equivalent_review_final===custody);
 c("inactive base unchanged",a.actual_inactive_base_unchanged==="02c98ee1433b3b14993dd53c6ea7f1fab827209b");
 c("both new control finals required as ancestors",a.current_control_finals_must_be_activation_ancestors===true&&r.controls.both_actual_current_control_finals_must_be_activation_ancestors===true);
 c("receipt fixes core/descriptor",r.required_reviewed_commit===core&&r.target_descriptor_sha256===contract.target_descriptor_sha256);
 c("no current native claim or activation",r.no_current_native_acceptance_claim===true&&r.activation.allowed===false&&r.activation.frozen===false);
 c("no native/original/ref work by preparer",Object.values(r.operations).every(x=>x===0));
 const graph=i.actualMetadata,reach=(from,to)=>{const seen=new Set(),stack=[from];while(stack.length){const x=stack.pop();if(x===to)return true;if(seen.has(x))continue;seen.add(x);for(const p of graph[x]?.parents||[])stack.push(p.sha);}return false;};
 for(const [n,path] of [a.actual_inactive_ancestry_path,a.actual_source_report_ancestry_path].entries())c("actual complete parent path "+n,path.every((x,k)=>k===path.length-1||graph[x]?.parents.some(p=>p.sha===path[k+1])));
 for(const x of j(F,"scope.json").targets)c("all actual source/audit/report ancestors "+x.module,[x.source_origin_commit,x.audit_origin_commit,x.original_source_review.commit].every(p=>reach(final,p)));
 c("all current source-review finals are actual ancestors",a.current_source_review_finals.every(p=>reach(final,p)));
 c("both earlier control finals retained",reach(final,"c6615d93857bd4475eb70ee693a7a6996d12324e")&&reach(final,"7055b5322862cc7c2dd6c78986a49d565dfd8463"));
 c("exact original review subtree republished",i.originalReviewSubtree.sha==="6ff2a53a358ed040c1a2c2faae4d050c0a2cf418"&&i.currentReviewSubtree===i.originalReviewSubtree.sha);
 c("26 exact custody paths",i.custodyDelta.changes.length===26);
 c("unchanged recovery207 restored",i.custodyDelta.changes.some(x=>x.path===i.prefix+"/activation-three-ten-four-nonzero/continuation/RECOVERY_V207.json"&&x.current?.sha==="42cde240ba4cd4e790298e64f1eb94944e78ea6a"));
 c("unchanged genuine report republished",i.custodyDelta.changes.some(x=>x.path.endsWith("/COMBINED_REVIEW.json")&&x.current?.sha==="919e0d783c9c601c43d62aa5650a3a6a1e80c9e5"));
 c("whole original receipt retained",pin(B["republished-source-review/PUBLICATION_READBACK.json"].content).git_blob==="05df540fdb065d374d362fd8853a8fdafbc14dc8");
 return {schema:"p196-repair-three-root-final-review/v1",status:checks.every(x=>x.pass)?"FINAL_BINDING_PASS_NATIVE_PENDING":"FINAL_BINDING_BLOCKED",reviewed_commit:core,actual_final:final,checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,final_publication_parent_amendment:i.finalParentAmendment,native:0,original_requests:0,original196_status:"UNDECIDED"};
}

