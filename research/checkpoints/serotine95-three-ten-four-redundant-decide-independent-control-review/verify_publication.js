function reviewPublication(I,H,U){
const out=[],C=(id,pass)=>out.push({id,pass:!!pass}),{same}=U,Q=I.publication,F=Q.files,c=I.config,ids=Q.ids,M=I.ancestry_metadata,gate=c.prefix.split("/").at(-1),J=k=>JSON.parse(F[k].content),pin=(t,p)=>{const h=H(t);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob||p.git_blob_sha1);};
const d=J("FINAL_BINDING_DELTA.json"),am=J("PUBLICATION_ANCESTRY_AMENDMENT.json"),r=J("PUBLICATION_READBACK.json"),reach=J("REACHABILITY_REQUIREMENTS.json"),contract=J("CONTROL_REVIEW_CONTRACT.json"),scope=J("scope.json");
for(const[k,v]of Object.entries(F))C("complete final text "+k,pin(v.content,v.pin)&&v.metadata.sha===H(v.content).git_blob&&v.metadata.size===H(v.content).bytes&&v.complete_read===true);
C("actual custody core parent",same(M[ids.custody].parents.map(x=>x.sha),[ids.core]));
C("actual binding custody parent",same(M[ids.binding].parents.map(x=>x.sha),[ids.custody]));
C("actual final two ordered parents",same(M[ids.final].parents.map(x=>x.sha),[ids.core,ids.binding]));
C("planned sole final parent explicitly unfulfilled",Q.actual_final_qualification.planned_sole_parent_fulfilled===false&&Q.actual_final_qualification.planned_sole_parent===ids.binding&&same(Q.actual_final_qualification.actual_ordered_parents,[ids.core,ids.binding])&&r.final_receipt_parent===ids.binding);
const treeDiff=(a,b)=>{const aa=new Map(a.tree.map(x=>[x.path,x])),bb=new Map(b.tree.map(x=>[x.path,x]));return [...new Set([...aa.keys(),...bb.keys()])].filter(k=>aa.get(k)?.sha!==bb.get(k)?.sha||aa.get(k)?.mode!==bb.get(k)?.mode||aa.get(k)?.type!==bb.get(k)?.type).sort();};
for(const[label,chain]of Object.entries(Q.tree_chains)){
 C("actual publication root identity "+label,chain[0].sha===M[ids[label]].tree.sha);
 C("actual publication path "+label,chain.length===3&&chain.every((x,n)=>!x.truncated&&(n===2||x.tree.some(e=>e.path===["research","checkpoints"][n]&&e.sha===chain[n+1].sha&&e.type==="tree"))));
}
for(const label of["custody","binding","final"]){
 const dd=Q.directories[label];
 for(const[name,v]of Object.entries(dd))C("exact publication directory "+label+"/"+name,!v.truncated&&Q.tree_chains[label][2].tree.some(x=>x.path===name&&x.sha===v.sha&&x.type==="tree"));
}
C("custody outside research unchanged",same(treeDiff(I.tree_chains.core[0],Q.tree_chains.custody[0]),["research"]));
C("custody research only checkpoints",same(treeDiff(I.tree_chains.core[1],Q.tree_chains.custody[1]),["checkpoints"]));
C("custody exact restored checkpoints",same(treeDiff(I.tree_chains.core[2],Q.tree_chains.custody[2]),[gate,"serotine126-ten-four-five-redundant-decide-independent-review"].sort()));
C("custody gate only recovery addition",same(treeDiff(I.core_directory,Q.directories.custody[gate]),["activation-three-ten-four-nonzero"]));
const sourceName="serotine126-ten-four-five-redundant-decide-independent-review",sourceDir=Q.directories.historical_source_final[sourceName];
C("whole original25-file source review subtree exact",sourceDir.sha==="6ff2a53a358ed040c1a2c2faae4d050c0a2cf418"&&["custody","binding","final"].every(k=>Q.directories[k][sourceName].sha===sourceDir.sha));
const inner=Q.custody_subtrees["review/inputs"];
C("exact25 source-review files enumerated",sourceDir.tree.filter(x=>x.type==="blob").length+inner.tree.length===25&&sourceDir.tree.find(x=>x.path==="inputs")?.sha===inner.sha&&inner.tree.every(x=>x.type==="blob"));
C("current genuine report copied exactly",sourceDir.tree.find(x=>x.path==="COMBINED_REVIEW.json")?.sha===H(I.selected[0].peer_origin.content).git_blob);
C("original source receipt copied exactly",pin(Q.source_review_receipt.content,reach.source_review_receipt_custody.original_receipt)&&Q.source_review_receipt.metadata.sha===H(Q.source_review_receipt.content).git_blob&&Q.source_review_receipt.metadata.size===H(Q.source_review_receipt.content).bytes);
C("recovery restoration one text path",Q.custody_subtrees["restored-recovery"].tree.length===1&&Q.custody_subtrees["restored-recovery"].tree[0].sha===Q.custody_subtrees["restored-recovery/continuation"].sha&&Q.custody_subtrees["restored-recovery/continuation"].tree.length===1&&Q.custody_subtrees["restored-recovery/continuation"].tree[0].path==="RECOVERY_V207.json");
const exactDocs=["scope.json","CONTROL_REVIEW_CONTRACT.json","READINESS.json","PREPARATION_MANIFEST.json","REACHABILITY_REQUIREMENTS.json","PUBLICATION_ANCESTRY_AMENDMENT.json","CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json"].sort();
C("exact eight binding replacements",same(treeDiff(Q.directories.custody[gate],Q.directories.binding[gate]),exactDocs));
C("exact sole final receipt replacement",same(treeDiff(Q.directories.binding[gate],Q.directories.final[gate]),["PUBLICATION_READBACK.json"]));
for(const[a,b]of[["custody","binding"],["binding","final"]]){
 C("whole outside-research "+a+"/"+b,same(treeDiff(Q.tree_chains[a][0],Q.tree_chains[b][0]),["research"]));
 C("whole outside-checkpoints "+a+"/"+b,same(treeDiff(Q.tree_chains[a][1],Q.tree_chains[b][1]),["checkpoints"]));
 C("whole outside-gate "+a+"/"+b,same(treeDiff(Q.tree_chains[a][2],Q.tree_chains[b][2]),[gate]));
}
const flatten=(v,path=[],m=new Map())=>{if(v&&typeof v==="object"&&Object.keys(v).length){for(const k of Object.keys(v))flatten(v[k],path.concat(k),m);}else m.set(JSON.stringify(path),v);return m;};
const leaves=(a,b)=>{const aa=flatten(a),bb=flatten(b);return[...new Set([...aa.keys(),...bb.keys()])].sort().flatMap(k=>aa.has(k)===bb.has(k)&&same(aa.get(k),bb.get(k))?[]:[{path:JSON.parse(k),before_exists:aa.has(k),after_exists:bb.has(k),before:aa.has(k)?aa.get(k):null,after:bb.has(k)?bb.get(k):null}]);};
let leafCount=0;
for(const x of d.frames){const actual=leaves(JSON.parse(x.before_text),JSON.parse(x.after_text));leafCount+=actual.length;
 C("whole bound frame "+x.path,x.before_text===I.current_files[x.path].content&&x.after_text===F[x.path].content&&pin(x.before_text,x.before)&&pin(x.after_text,x.after));
 C("all exact changed leaves "+x.path,same(actual,x.changed_json_leaves));
}
C("five frames 116 leaves",d.frames.length===5&&d.core_frame_count===5&&d.changed_json_leaf_count===116&&leafCount===116);
C("six ordinary snapshot leaves",d.ordinary_binding_fields===6&&d.reviewed_commit===ids.core&&d.source_snapshot===ids.core&&d.binding_parent===ids.custody);
C("current core contract binding",contract.reviewed_commit===ids.core&&contract.source_snapshot===ids.core&&scope.source_commit===ids.core&&J("READINESS.json").source_commit===ids.core&&J("PREPARATION_MANIFEST.json").source_commit===ids.core&&J("PREPARATION_MANIFEST.json").reviewed_commit===ids.core);
C("unchanged final targets and roles",same(scope.targets,JSON.parse(I.current_files["scope.json"].content).targets)&&same(contract.roles,JSON.parse(I.current_files["CONTROL_REVIEW_CONTRACT.json"].content).roles)&&contract.target_descriptor_sha256===c.expected_descriptor);
C("unfrozen final approvals null",scope.status==="UNFROZEN"&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null&&J("READINESS.json").activation_allowed===false);
for(const[k,v]of Object.entries(I.current_files))if(!exactDocs.includes(k))C("unchanged after core "+k,Q.directories.final[gate].tree.some(x=>x.path===k&&x.sha===v.pin.git_blob)||k.startsWith("sources/")&&Q.directories.final[gate].tree.find(x=>x.path==="sources")?.sha===I.core_directory.tree.find(x=>x.path==="sources")?.sha||k.startsWith("reviews/")&&Q.directories.final[gate].tree.find(x=>x.path==="reviews")?.sha===I.core_directory.tree.find(x=>x.path==="reviews")?.sha);
C("old6/111 subtree unchanged final",Q.directories.final[gate].tree.find(x=>x.path==="original-members")?.sha===I.core_directory.tree.find(x=>x.path==="original-members")?.sha);
const pathOK=xs=>xs.every((x,n)=>n===xs.length-1||M[x]?.parents.some(p=>p.sha===xs[n+1]));
C("actual final binding custody core path",pathOK([ids.final,ids.binding,ids.custody,ids.core]));
for(const x of reach.inherited_actual_paths)C("final inherited actual ancestry "+x.ancestor,pathOK(x.path));
C("final current source report ancestry",pathOK(reach.current_repair_source_path)&&pathOK(reach.actual_custody_to_source_report_path));
C("original receipt provenance not claimed ancestor",reach.original_publication_plan_fulfilled===false&&reach.source_review_receipt_custody.original_final_is_provenance_only===true&&reach.source_review_receipt_custody.original_final_ancestor_not_claimed===true&&reach.required_current_source_review_finals[0]===ids.custody);
C("amendment actual core and replacement custody",am.original_plan_fulfilled===false&&am.reviewed_core===ids.core&&same(am.actual_ordered_parents,M[ids.core].parents.map(x=>x.sha))&&am.current_equivalent_source_review_final===ids.custody&&am.original_receipt_final_is_provenance_only===true);
C("future control review ancestors still required",am.current_control_reports_pending&&am.current_control_finals_must_be_activation_ancestors&&reach.actual_current_control_reviews.root===null&&reach.actual_current_control_reviews.independent===null&&r.controls.both_actual_current_control_finals_must_be_activation_ancestors);
C("all eight receipt-bound documentary pins",r.binding.complete_reads.length===8&&r.binding.complete_reads.every(x=>F[x.path]&&pin(F[x.path].content,x)&&x.complete_text_equal));
for(const[role,q]of Object.entries(contract.roles))C("final receipt complete role "+role,same(r.final_role_pins[role],q));
C("final fixed3 full3 9 old6 111 39 receipt",same(r.fixed_scope,{new_modules:3,full_public_types:3,native_stages:9,old_imports:6,old_restored_members:111,accepted_targets_excluded:39})&&r.required_reviewed_commit===ids.core&&r.required_source_snapshot===ids.core&&r.target_descriptor_sha256===c.expected_descriptor);
C("no current acceptance or activation",r.no_current_native_acceptance_claim===true&&r.activation.allowed===false&&r.activation.frozen===false&&r.activation.expected_head===null&&r.activation.root_only===true&&Object.values(r.operations).every(x=>x===0));
return{checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,checks:out,actual_final_qualification:Q.actual_final_qualification,complete_frame_count:d.frames.length,changed_json_leaf_count:leafCount};
}
