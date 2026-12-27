function checkThirteenDocumentary(C,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass});
 const canon=x=>Array.isArray(x)?"["+x.map(canon).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}":JSON.stringify(x),eq=(a,b)=>canon(a)===canon(b),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const core="32772e912f4900c5b3c3b96860ffa14792f24269",binding="ae1d609f9548b235b1df1182d3d05b61249c20fc",final="dbcc64807ebf145c57da2b823517496b1a768985",G=C.gate,F=C.files,D=C.documentary_reads;
 const J=n=>JSON.parse(D[n].content),six=["CONTROL_REVIEW_CONTRACT.json","CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json","PREPARATION_MANIFEST.json","READINESS.json","scope.json"];
 const norm=d=>d.map(x=>({path:x.path,status:x.status,before:x.before?{mode:x.before.mode,type:x.before.type,sha:x.before.sha}:null,after:x.after?{mode:x.after.mode,type:x.after.type,sha:x.after.sha}:null})).sort((a,b)=>a.path.localeCompare(b.path));
 const counts={new_modules:13,new_endpoints:14,new_stages:39,old_imports:6,old_grafts:111,accepted_exclusions:60},descriptor="44a0a00861b86d431c5cbf9dc0b6445c8fed683293ebb2f3d35e50a4a6fa79ff";
 add("actual bound identity/tree/sole core",C.binding_metadata.sha===binding&&C.binding_metadata.tree.sha==="8620d5a97aaacd12c68ec55a14066b56f653c070"&&eq(C.binding_metadata.parents.map(x=>x.sha),[core]));
 add("actual final identity/tree/sole binding",C.final_metadata.sha===final&&C.final_metadata.tree.sha==="90fd3259d1a6c686407328424476f13a5c183af8"&&eq(C.final_metadata.parents.map(x=>x.sha),[binding]));
 add("exact six documentary modifications",eq(C.binding_delta.map(x=>x.path.slice(G.length+1)).sort(),six.slice().sort())&&C.binding_delta.every(x=>x.status==="modified"));
 add("exact sole final inherited receipt replacement",C.final_delta.length===1&&C.final_delta[0].path===G+"/PUBLICATION_READBACK.json"&&C.final_delta[0].status==="modified");
 add("seven whole documentary versions",Object.keys(D).length===7);
 for(const [name,r] of Object.entries(D)){
  const h=H(r.content),b=r.binding,want=name==="PUBLICATION_READBACK.json"?final:binding,m=name==="PUBLICATION_READBACK.json"?C.final_metadata:C.binding_metadata;
  add("whole actual documentary path "+name,b.commit===want&&b.path===G+"/"+name&&b.entry.mode==="100644"&&b.entry.type==="blob"&&b.entry.sha===h.git_blob&&b.entry.size===h.bytes&&b.parents[0].tree===m.tree.sha);
  const d=(want===final?C.final_delta:C.binding_delta).find(x=>x.path===G+"/"+name),before=F[name]??C.inherited_before_reads[name]?.content;
  add("whole actual before and after "+name,typeof before==="string"&&d.before.sha===H(before).git_blob&&d.after.sha===h.git_blob);
 }
 for(const [name,r]of Object.entries(C.inherited_before_reads)){const h=H(r.content),b=r.binding;add("historical before-image "+name,!(name in F)&&b.commit===core&&b.path===G+"/"+name&&b.entry.sha===h.git_blob&&b.entry.size===h.bytes&&b.parents[0].tree===C.core_metadata.tree.sha);}
 const b=J("FINAL_BINDING_DELTA.json"),r=J("CORE_READBACK_RECEIPT.json"),p=J("PUBLICATION_READBACK.json"),contract=J("CONTROL_REVIEW_CONTRACT.json"),scope=J("scope.json"),prep=J("PREPARATION_MANIFEST.json"),ready=J("READINESS.json");
 const fields={"scope.json":["source_commit"],"CONTROL_REVIEW_CONTRACT.json":["reviewed_commit","source_snapshot"],"READINESS.json":["source_commit"],"PREPARATION_MANIFEST.json":["source_commit","reviewed_commit"]},leaves=[];
 add("four whole binding frames",b.frames.length===4&&eq(b.frames.map(x=>x.path).sort(),Object.keys(fields).sort()));
 for(const [name,ks]of Object.entries(fields)){
  const f=b.frames.find(x=>x.path===name),before=F[name],after=D[name].content,v=JSON.parse(before),w=JSON.parse(after),forward=JSON.parse(before),inverse=JSON.parse(after);
  for(const k of ks){leaves.push({file:name,path:[k],before:v[k],after:w[k]});forward[k]=core;inverse[k]=null;}
  add(name+" exact full before/after/pins",f.complete_before===before&&f.complete_after===after&&eq(f.before_pin,H(before))&&eq(f.after_pin,H(after)));
  add(name+" independently restored forward",JSON.stringify(forward,null,2)+"\n"===after);
  add(name+" independently restored inverse",JSON.stringify(inverse,null,2)+"\n"===before);
  add(name+" exact permitted identity leaves",ks.every(k=>v[k]===null&&w[k]===core)&&eq(f.changes,ks.map(k=>({path:[k],before:null,after:core}))));
 }
 add("six exact independently derived leaves",leaves.length===6&&eq(leaves,b.changed_json_leaves));
 for(const [name,v]of [["binding",b],["core receipt",r],["final receipt",p]])add(name+" actual current core metadata",eq(v.actual_core,C.core_metadata)&&v.required_reviewed_commit===core);
 add("binding source snapshot and unchanged authority",b.source_snapshot===core&&b.controller_source_audit_peer_workflow_unchanged===true&&b.root_control_review===null&&b.independent_control_review===null&&b.activation_base===null);
 add("binding and readback actual parent plan",eq(b.planned_core_parents,C.core_metadata.parents.map(x=>x.sha))&&b.actual_parent_vector_matches_plan===true&&eq(r.planned_core_parents,b.planned_core_parents)&&r.actual_parent_vector_matches_plan===true);
 add("core receipt actual inactive preparation base",eq(r.actual_preparation_base,C.ancestry_metadata[C.author_inputs.base]));
 const filePins=Object.keys(F).sort((a,b)=>a.localeCompare(b)).map(name=>({path:G+"/"+name,...H(F[name])}));
 add("165 core receipt pins from whole returned bodies",r.complete_current_file_versions===165&&r.full_readbacks.length===165&&eq(r.full_readbacks.map(x=>({path:x.path,...pin(x)})).sort((a,b)=>a.path.localeCompare(b.path)),filePins));
 add("165 core receipt path bindings",r.full_readbacks.every(x=>x.commit===core&&x.complete===true&&x.binding.entry.sha===x.git_blob&&x.binding.entry.size===x.bytes&&x.binding.entry.mode==="100644"&&x.binding.chain[0].tree===C.core_metadata.tree.sha&&x.binding.chain.at(-1).sha===x.git_blob));
 add("unique whole core blob accounting",r.unique_complete_git_text_blobs===new Set(filePins.map(x=>x.git_blob)).size);
 add("core manifest exact pin and actual path",eq(pin(r.core_manifest),H(F["CURRENT_CORE_FILE_MANIFEST.json"]))&&r.core_manifest.commit===core&&r.core_manifest.path===G+"/CURRENT_CORE_FILE_MANIFEST.json"&&r.core_manifest.binding.entry.sha===r.core_manifest.git_blob);
 add("core actual140 leaf delta",eq(norm(r.actual_delta_from_base),norm(C.actual_delta))&&eq(r.exact_delta_counts,{added:98,modified:33,removed:9})&&r.actual_delta_all_within_gate===true);
 add("core receipt fixed counts and descriptor",eq(r.counts,counts)&&r.target_descriptor_sha256===descriptor);
 add("unchanged original111/Lean/tools metadata",r.unchanged_original_member_subtree==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc"&&r.unchanged_lean_tree==="d619af060d75e2aaa6e12ff838e61cbe48f1dbd9"&&r.unchanged_tools_tree==="fd344f382f4bc97a72e079a4a14b71d6c29f71bc"&&r.original_member_payloads_read===0&&r.active_workflow_absent===true);
 add("whole author reproduction recorded separately",r.returned_text_reproduction.parts===49&&r.returned_text_reproduction.generated_files===93&&r.returned_text_reproduction.checks_passed===488&&r.returned_text_reproduction.checks_failed===0&&r.returned_text_reproduction.all_generated_bytes_match_actual_core===true&&C.author_reproduction.checks_passed===488&&C.author_reproduction.exact_file_equality===true&&eq(r.author_checks,{passed:488,failed:0}));
 add("runtime reset qualified and no candidate change",r.runtime_recovery.pending_mutations===false&&r.runtime_recovery.old_ephemeral_stores_lost===true&&r.runtime_recovery.no_current_candidate_changes===true&&r.runtime_recovery.raw_initial_create_response_not_retained_in_replaced_store===true&&r.runtime_recovery.actual_git_metadata_is_publication_evidence===true);
 add("core receipt no authority/native result",eq(r.current_controls,{root:null,independent:null})&&r.activation_base===null&&r.activation_allowed===false&&Object.values(r.operations).every(x=>x===0)&&r.original196_status==="UNDECIDED");
 add("final actual binding metadata",eq(p.actual_binding,C.binding_metadata)&&p.source_snapshot===core&&eq(p.actual_core_parents,C.core_metadata.parents.map(x=>x.sha))&&eq(p.actual_binding_parents,[core]));
 add("final original retirement and preparation base",p.actual_retired_native_head==="73924adc58b7c5211ff04762258fbacf6b6f0dbd"&&p.actual_preparation_base===C.author_inputs.base);
 add("final fixed counts/order/descriptor",eq(p.counts,counts)&&eq(p.exact_order,C.author_inputs.order)&&p.target_descriptor_sha256===descriptor);
 add("final current manifest identity",eq(p.current_manifest,{commit:core,path:G+"/CURRENT_CORE_FILE_MANIFEST.json",...H(F["CURRENT_CORE_FILE_MANIFEST.json"])}));
 add("final all165 whole core pins",eq(p.core_full_readbacks.map(x=>({path:x.path,...pin(x)})).sort((a,b)=>a.path.localeCompare(b.path)),filePins)&&p.core_full_readbacks.every(x=>x.commit===core&&x.complete===true));
 add("final six whole binding pins",p.binding_full_readbacks.length===6&&p.binding_full_readbacks.every(x=>x.commit===binding&&x.complete===true&&D[x.path.slice(G.length+1)]&&eq(pin(x),H(D[x.path.slice(G.length+1)].content))&&x.binding.entry.sha===x.git_blob)&&six.every(n=>eq(p.current_binding_pins[n],H(D[n].content))));
 add("final all172 current file versions",p.complete_core_file_versions===165&&p.complete_binding_file_versions===6&&p.complete_versions_before_this_receipt===171&&Object.keys(F).length+Object.keys(D).length===172);
 add("final exact140/6/1 documentary chain",eq(p.core_delta_from_actual_base,{added:98,modified:33,removed:9,total:140,all_within_gate:true})&&eq(norm(p.binding_delta),norm(C.binding_delta))&&p.planned_final_parent===binding&&C.final_delta.length===1);
 add("final four whole frames six leaves",p.complete_binding_frame_count===4&&p.exact_null_to_core_identity_leaf_count===6&&p.unchanged_controller_source_audit_genuine_workflow===true);
 add("final exact recorded preparer reproduction",eq(p.returned_text_reproduction,r.returned_text_reproduction));
 const hist=p.standalone_binding_publication_history;
 add("failed standalone404 exact request retained",hist.first_request.parent_sha===core&&hist.first_request.tree_sha===C.binding_metadata.tree.sha&&hist.first_response.isError===true&&hist.first_response.structuredContent.error_code==="NOT_FOUND"&&hist.first_result.includes("no SHA"));
 add("unchanged Root assist actual origin qualified",hist.unchanged_assist.submitted_by==="Root"&&hist.unchanged_assist.same_tree_parent_message===true&&hist.unchanged_assist.reported_actual_sha===binding&&hist.unchanged_assist.independently_authenticated_actual_metadata===true&&hist.unmodified_tree_published===true);
 add("receipt author logging correction explicit",p.receipt_authoring_qualification.error==="TypeError: text is not a function"&&p.receipt_authoring_qualification.checker_source_controller_unchanged===true&&p.receipt_authoring_qualification.effect.includes("no commit or ref action"));
 add("current37-byte repair source/review identities",p.source_repair.source_origin==="73924adc58b7c5211ff04762258fbacf6b6f0dbd"&&p.source_repair.source_bytes===8804&&p.source_repair.source_git_blob==="8f7877c2fad6a8de6db9889b0ac805348220a981"&&p.source_repair.source_review==="43d8a71020909386a9f20e0012401349f970b446"&&p.source_repair.source_review_final==="d0603f5ed4aad0fa47b44000ab9c0a44d3f680ca"&&p.source_repair.exact_private_insertion_bytes===37&&p.source_repair.public_type_public_proof_and_audit_unchanged===true);
 add("final60 exact accepted exclusions",p.accepted_modules_excluded.length===60&&eq(p.accepted_modules_excluded,JSON.parse(F["NATIVE_ATTEMPT_LINEAGE.json"]).known_accepted_targets_excluded));
 add("deferred accepted-provider consumer remains unselected",eq(p.deferred_consumer,JSON.parse(F["DEFERRED_ACCEPTED_PROVIDER_CONSUMER.json"]))&&p.deferred_consumer.scope_selected===false&&p.deferred_consumer.object_acquisition===0&&p.deferred_consumer.accepted_reexecution===0);
 add("old6/111 custody unchanged",p.old_original_imports===6&&p.old_original_grafts===111&&p.original_member_subtree==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc"&&p.original_member_payload_reads===0);
 add("final no premature control authority",eq(p.current_control_reviews,{root:null,independent:null})&&p.activation_base===null&&p.activation_allowed===false&&Object.values(p.operations).every(x=>x===0)&&p.original196_status==="UNDECIDED");
 add("bound scope remains unfrozen",scope.source_commit===core&&scope.status==="UNFROZEN"&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null&&scope.new_module_count===13&&scope.new_endpoint_count===14&&scope.new_native_stages===39&&scope.old_module_count===6);
 add("bound preparation and readiness await controls",prep.source_commit===core&&prep.reviewed_commit===core&&prep.activation_allowed===false&&prep.expected_native_head===null&&eq(prep.current_controls,{root:null,independent:null})&&ready.source_commit===core&&ready.activation_allowed===false&&ready.activation_base===null&&ready.root_control_review===null&&ready.independent_control_review===null);
 add("bound native contract required fields",contract.reviewed_commit===core&&contract.source_snapshot===core&&contract.required_schema==="p196-r95-affine-nine-consumers-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&contract.new_module_count===13&&contract.new_endpoint_count===14&&contract.new_native_stages===39&&contract.old_module_count===6&&contract.source_api_reviews_preserved===true&&contract.source_audit_changed===false&&eq(contract.blockers,[]));
 add("bound contract eight roles",Object.keys(contract.roles).length===8);
 for(const [role,q]of Object.entries(contract.roles))add("bound contract role "+role,eq(q,{path:q.path,...H(F[q.path.slice(G.length+1)])}));
 return{schema:"p196-r126-thirteen-pending-documentary-checks-v1",status:"COMPLETE_CURRENT_CORE_BINDING_AND_FINAL_STATIC_REVIEW",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,core,binding,final,current_file_versions:172,additional_historical_beforeimages:3,complete_frames:4,null_to_core_leaves:6,binding_paths:6,final_paths:1,native_actions:0,original_requests:0,ref_mutations:0};
}
