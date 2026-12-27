function reviewThreeBinding(i,U,G,S){
 const F=i.files,B=i.bindingFiles,b=JSON.parse(B["FINAL_BINDING_DELTA.json"].content),checks=[],c=(name,ok)=>checks.push({name,pass:!!ok});
 const eq=(a,b)=>S.same(a,b),pin=s=>{const x=U.utf8encode(s);return {bytes:x.length,sha256:U.sha256(x),git_blob:G(x,U)};};
 const old=n=>JSON.parse(F[n].content),now=n=>JSON.parse(B[n].content);
 c("binding sole actual joint core",eq(i.binding.parents.map(x=>x.sha),[i.core.sha])&&i.binding.tree.sha==="62e0fb5a94be3b74b2d734c1a51e56a81e134a85");
 for(const[n,f]of Object.entries(B))c("complete documentary binding "+n,pin(f.content).git_blob===f.sha&&i.bindingDelta.changes.find(x=>x.path===i.prefix+"/"+n)?.current?.sha===f.sha);
 c("seven documentary changes only",i.bindingDelta.changes.length===7&&eq(i.bindingDelta.changes.map(x=>x.path.slice(i.prefix.length+1)).sort(),b.expected_changed_paths.slice().sort()));
 c("five full frames and17 semantic records",b.frames.length===5&&b.frame_count===5&&b.changed_json_leaves.length===17&&b.changed_json_leaf_count===17);
 const actual=[];
 for(const f of b.frames){
   c("exact whole binding before "+f.path,F[f.path].content===f.complete_before&&eq(pin(f.complete_before),f.before));
   c("exact whole binding after "+f.path,B[f.path].content===f.complete_after&&eq(pin(f.complete_after),f.after));
   const changes=JSON.parse(JSON.stringify(S.semanticChanges(JSON.parse(f.complete_before),JSON.parse(f.complete_after))));
   c("exact semantic changes "+f.path,eq(changes,f.changes));
   actual.push(...changes.map(x=>({file:f.path,...x})));
 }
 c("all17 records exact",eq(actual,b.changed_json_leaves));
 c("six null-to-core identity leaves exact",b.snapshot_binding_leaves.length===6&&b.snapshot_binding_leaves.every(x=>x.before===null&&x.after===i.core.sha)&&eq(b.snapshot_binding_leaves,actual.filter(x=>x.before===null&&x.after===i.core.sha)));
 c("eleven documentary parent-plan records exact",b.publication_qualification_leaves.length===11&&eq(b.publication_qualification_leaves,actual.filter(x=>!(x.before===null&&x.after===i.core.sha))));
 const allowed={"scope.json":["source_commit"],"CONTROL_REVIEW_CONTRACT.json":["reviewed_commit","source_snapshot"],"READINESS.json":["source_commit"],"PREPARATION_MANIFEST.json":["source_commit","reviewed_commit","publication_parent","publication_parent_plan_qualification"],"REACHABILITY_REQUIREMENTS.json":["planned_core_parents","selected_source_and_report_paths","original_unfulfilled_core_parent_plan","actual_core_parent_vector","original_direct_retirement_plan_fulfilled","actual_core_metadata","publication_parent_amendment_authority","joint_qualification","outside_gate_source_selected"]};
 for(const f of b.frames)c("only documented top-level leaves "+f.path,f.changes.every(x=>x.path.length===1&&allowed[f.path].includes(x.path[0]))&&eq(f.changes.map(x=>x.path[0]).sort(),allowed[f.path].slice().sort()));
 const s=now("scope.json"),ct=now("CONTROL_REVIEW_CONTRACT.json"),m=now("PREPARATION_MANIFEST.json"),r=now("REACHABILITY_REQUIREMENTS.json");
 c("runtime scope unchanged except actual snapshot",eq({...s,source_commit:null},old("scope.json")));
 c("contract roles unchanged except actual snapshot",eq({...ct,reviewed_commit:null,source_snapshot:null},old("CONTROL_REVIEW_CONTRACT.json")));
 c("unfrozen pending both current controls",s.status==="UNFROZEN"&&s.activation_base===null&&s.root_control_review===null&&s.independent_control_review===null);
 c("actual reviewed core throughout",s.source_commit===i.core.sha&&ct.reviewed_commit===i.core.sha&&ct.source_snapshot===i.core.sha&&m.source_commit===i.core.sha&&m.reviewed_commit===i.core.sha);
 const parents=i.core.parents.map(x=>x.sha),q=m.publication_parent_plan_qualification;
 c("actual joint parent vector documented",eq(parents,r.actual_core_parent_vector)&&eq(parents,r.planned_core_parents)&&eq(parents,q.actual_ordered_parents)&&m.publication_parent===parents[0]&&eq(m.additional_ancestry,parents.slice(1)));
 c("old direct-retirement plan retained unfulfilled",r.original_direct_retirement_plan_fulfilled===false&&q.original_plan_fulfilled===false&&eq(r.original_unfulfilled_core_parent_plan,old("REACHABILITY_REQUIREMENTS.json").planned_core_parents));
 c("disjoint source checkpoint honestly excluded",q.outside_gate_additions===15&&q.outside_gate_additions_include_disjoint_source_and_author_documentation===true&&q.disjoint_four_eleven_source_selected===false&&r.outside_gate_source_selected===false&&b.additional_disjoint_source_selected===false);
 c("unchanged exact gate and actual tree",q.unchanged_gate_subtree===i.gateTree.sha&&q.actual_core_tree===i.core.tree.sha);
 const qp=pin(i.jointQualificationText);
 c("joint qualification full observed blob",q.qualification_source.commit===i.core.sha&&q.qualification_source.path==="research/checkpoints/serotine95-four-eleven-even-third-incoming/NEXT_THREE_JOINT_PUBLICATION.json"&&qp.bytes===q.qualification_source.bytes&&qp.sha256===q.qualification_source.sha256&&qp.git_blob===q.qualification_source.git_blob);
 c("current ancestry destinations unchanged",eq(r.selected_source_and_report_paths.map(x=>[x.role,x.module,x.sha]),old("REACHABILITY_REQUIREMENTS.json").selected_source_and_report_paths.map(x=>[x.role,x.module,x.sha])));
 for(const x of r.selected_source_and_report_paths){const p=x.path_from_intended_parent;c("bound actual ancestor "+x.role+" "+(x.module||x.sha),parents.includes(p[0])&&p.at(-1)===x.sha&&p.slice(0,-1).every((v,k)=>i.actualMetadata[v]?.parents.some(y=>y.sha===p[k+1])));}
 const prod=b.binding_producer;
 c("complete binding producer pin",eq(pin(prod.source),prod.source_pin)&&eq(pin(prod.complete_checker_source),prod.checker_pin));
 c("complete binding producer inputs pin",eq(pin(JSON.stringify(prod.complete_inputs)),prod.input_pin));
 c("producer actual core metadata independently matched",eq(prod.complete_inputs.Core.metadata,i.core)&&prod.complete_inputs.Core.sha===i.core.sha);
 c("producer original frames independently matched",Object.entries(prod.complete_inputs.Core.files).every(([n,s])=>F[n]?.content===s));
 c("producer requested parents retained",eq(prod.complete_inputs.Auth.original_requested_parents,old("REACHABILITY_REQUIREMENTS.json").planned_core_parents)&&eq(prod.complete_inputs.Auth.authorized_current_parents,parents));
 const receipt=now("CORE_READBACK_RECEIPT.json");
 c("core receipt immutable source and status",receipt.core_commit===i.core.sha&&receipt.source_snapshot===i.core.sha&&receipt.core_tree===i.core.tree.sha&&receipt.activation_allowed===false);
 c("core receipt honest parent amendment",receipt.exact_original_parent_plan_fulfilled===false&&receipt.authorized_joint_publication_verified===true&&eq(receipt.actual_ordered_core_parents,parents));
 c("core receipt measured87 current versions",receipt.complete_current_text_file_reads===87&&receipt.historical_versions_counted_as_current===false);
 c("all counts and no proof reruns",b.counts.new_modules===3&&b.counts.full_public_endpoints===4&&b.counts.new_native_stages===9&&b.counts.old_imports===6&&b.counts.original_grafts===111&&b.accepted_modules_excluded===52&&Object.values(b.operations).every(x=>x===0)&&Object.values(receipt.operations).every(x=>x===0));
 c("binding no source/runtime/review edit",b.core_runtime_source_audit_and_peer_bytes_unchanged===true&&b.activation_fields_remain_null===true&&b.all_111_original_grafts_unchanged===true);
 return {schema:"p196-three-five-thirteen-root-binding-review-v1",status:checks.every(x=>x.pass)?"BINDING_SOURCE_PASS_FINAL_RECEIPT_PENDING":"BINDING_SOURCE_BLOCKED",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,blockers:checks.filter(x=>!x.pass).map(x=>x.name)};
}
