function checkSixteenDocumentary(C,H){
 const checks=[],add=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});
 const canon=x=>Array.isArray(x)?"["+x.map(canon).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}":JSON.stringify(x),eq=(a,b)=>canon(a)===canon(b);
 const core="352d7f495ed5114d511be9e7fa317c8d497843c3",binding="12c9eba47edd8fb2d785e994030fa23683e85eaa",final="ab3aa1564089368965b4f82410450f45ae5c39de",G=C.gate,F=C.files;
 const historical=Object.fromEntries(C.inherited_before_reads.map(x=>[x.name,x.content]));
 const reads=C.documentary_reads,D=Object.fromEntries(reads.map(x=>[x.path.slice(G.length+1),x.content])),J=n=>JSON.parse(D[n]),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const normalizedDelta=x=>x.map(y=>({path:y.path,status:y.status,before:y.before?{mode:y.before.mode,type:y.before.type,sha:y.before.sha}:null,after:y.after?{mode:y.after.mode,type:y.after.type,sha:y.after.sha}:null})).sort((a,b)=>a.path.localeCompare(b.path));
 const coreMeta={commit:core,tree:C.core_metadata.tree.sha,ordered_parents:C.core_metadata.parents.map(x=>x.sha)},bindingMeta={commit:binding,tree:C.binding_metadata.tree.sha,ordered_parents:C.binding_metadata.parents.map(x=>x.sha)};
 add("actual binding identity/tree/sole core",C.binding_metadata.sha===binding&&C.binding_metadata.tree.sha==="a1a4462562b8d39fca3dac20ffca0e70f051a157"&&eq(bindingMeta.ordered_parents,[core]));
 add("actual final identity/tree/sole binding",C.final_metadata.sha===final&&C.final_metadata.tree.sha==="f165f8db82e17256d6758021b8f4af04a561cca9"&&eq(C.final_metadata.parents.map(x=>x.sha),[binding]));
 const six=["CONTROL_REVIEW_CONTRACT.json","CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json","PREPARATION_MANIFEST.json","READINESS.json","scope.json"];
 add("exact six binding documentary modifications",eq(C.binding_delta.map(x=>x.path.slice(G.length+1)).sort(),six.slice().sort())&&C.binding_delta.every(x=>x.status==="modified"));
 add("exact sole final receipt replacement",C.final_delta.length===1&&C.final_delta[0].path===G+"/PUBLICATION_READBACK.json"&&C.final_delta[0].status==="modified");
 add("seven complete documentary versions",reads.length===7&&new Set(reads.map(x=>x.commit+":"+x.path)).size===7);
 for(const r of reads){
  const h=H(r.content),b=r.binding,p=r.path.slice(G.length+1),expected=p==="PUBLICATION_READBACK.json"?final:binding;
  add("whole read and actual path "+p,r.commit===expected&&b.commit===expected&&b.path===r.path&&b.entry.mode==="100644"&&b.entry.type==="blob"&&b.entry.sha===h.git_blob&&b.entry.size===h.bytes&&b.parents[0].tree===(expected===final?C.final_metadata:C.binding_metadata).tree.sha);
  const d=(expected===final?C.final_delta:C.binding_delta).find(x=>x.path===r.path);
  add("actual documentary before/after blobs "+p,typeof (F[p]??historical[p])==="string"&&d?.before?.sha===H(F[p]??historical[p]).git_blob&&d?.after?.sha===h.git_blob);
 }
 for(const old of C.inherited_before_reads){const h=H(old.content);add("historical before-image actual path "+old.name,old.binding.commit===core&&old.binding.path===G+"/"+old.name&&old.binding.entry.sha===h.git_blob&&old.binding.entry.size===h.bytes&&old.binding.parents[0].tree===C.core_metadata.tree.sha&&!(old.name in F));}
 const b=J("FINAL_BINDING_DELTA.json"),r=J("CORE_READBACK_RECEIPT.json"),pub=J("PUBLICATION_READBACK.json"),contract=J("CONTROL_REVIEW_CONTRACT.json"),scope=J("scope.json"),prep=J("PREPARATION_MANIFEST.json"),ready=J("READINESS.json");
 const expectedFields={"scope.json":["source_commit"],"CONTROL_REVIEW_CONTRACT.json":["reviewed_commit","source_snapshot"],"READINESS.json":["source_commit"],"PREPARATION_MANIFEST.json":["source_commit","reviewed_commit"]};
 add("binding frame membership",b.frames.length===4&&eq(b.frames.map(x=>x.path).sort(),Object.keys(expectedFields).sort()));
 const independentLeaves=[];
 for(const [path,keys]of Object.entries(expectedFields)){
  const frame=b.frames.find(x=>x.path===path),before=F[path],after=D[path],v=JSON.parse(before),w=JSON.parse(after);
  const forward=JSON.parse(before),inverse=JSON.parse(after);
  for(const key of keys){independentLeaves.push({file:path,path:[key],before:v[key],after:w[key]});forward[key]=core;inverse[key]=null;}
  add(path+" exact complete preserved frame",frame.complete_before===before&&frame.complete_after===after&&eq(frame.before_pin,H(before))&&eq(frame.after_pin,H(after)));
  add(path+" independent forward whole JSON",JSON.stringify(forward,null,2)+"\n"===after);
  add(path+" independent inverse whole JSON",JSON.stringify(inverse,null,2)+"\n"===before);
  add(path+" only intended identity leaves",keys.every(key=>v[key]===null&&w[key]===core)&&eq(frame.changes,keys.map(key=>({path:[key],before:null,after:core}))));
 }
 add("six exact independently computed null-to-core leaves",independentLeaves.length===6&&eq(b.changed_json_leaves,independentLeaves));
 add("binding actual core record",eq(b.actual_core,coreMeta)&&b.required_reviewed_commit===core&&b.source_snapshot===core&&eq(b.planned_core_parents,coreMeta.ordered_parents)&&b.actual_parent_vector_matches_plan===true);
 add("binding pending authority remains explicit",b.controller_source_audit_peer_workflow_unchanged===true&&b.root_control_review===null&&b.independent_control_review===null&&b.activation_base===null);
 add("core readback actual immutable identity",eq(r.actual_core,coreMeta)&&eq(r.planned_core_parents,coreMeta.ordered_parents)&&r.actual_parent_vector_matches_plan===true);
 const filePins=Object.keys(F).sort((a,b)=>a.localeCompare(b)).map(path=>({path:G+"/"+path,...H(F[path])})),claimed=r.complete_files.map(x=>({path:x.path,...pin(x)})).sort((a,b)=>a.path.localeCompare(b.path));
 add("all177 core receipt body pins independently match",r.current_text_versions===177&&r.complete_files.length===177&&eq(claimed,filePins));
 add("all177 core receipt complete/path assertions",r.complete_files.every(x=>x.complete===true&&x.binding.entry.sha===x.git_blob&&x.binding.entry.size===x.bytes&&x.binding.entry.mode==="100644"&&x.binding.chain[0].tree===coreMeta.tree&&x.binding.chain.at(-1).sha===x.git_blob));
 add("core reader reuse accounting",r.new_whole_blob_reads+r.previously_complete_identical_blob_bindings===177);
 add("core current manifest independently hashed",eq(r.current_manifest,{path:G+"/CURRENT_CORE_FILE_MANIFEST.json",...H(F["CURRENT_CORE_FILE_MANIFEST.json"])}));
 add("complete171 current delta matches actual Git metadata",eq(normalizedDelta(r.exact_core_delta),normalizedDelta(C.actual_delta))&&eq(r.core_delta_summary,{added:140,modified:25,removed:6}));
 add("source/audit/genuine48 copies",r.source_audit_genuine_origin_copies===48&&r.source_api_genuine_reviews_preserved===true);
 const counts={new_modules:16,new_endpoints:17,new_stages:48,old_imports:6,old_grafts:111,accepted_exclusions:58};
 add("current receipt cardinalities/old closure",r.new_modules===16&&r.full_endpoints===17&&r.new_stages===48&&r.old_modules===6&&r.original_grafts===111&&r.accepted_exclusions===58&&r.original_member_subtree==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc");
 add("current receipt bounded no-execution status",r.native_actions===0&&r.original_endpoint_actions===0&&r.ref_mutations===0&&r.scalar_or_proof_execution===0&&r.original_graft_payloads_read===0&&r.original196_status==="UNDECIDED"&&r.activation_base===null&&r.status_of_scope==="UNFROZEN"&&eq(r.current_control_reviews,{root:null,independent:null}));
 add("core author reproduction separate and actual",r.checks_passed===520&&r.checks_failed===0&&r.returned_reproduction.core===core&&r.returned_reproduction.input_parts===54&&r.returned_reproduction.generated_files===100&&r.returned_reproduction.all_generated_bytes_match_actual_core===true&&C.author_reproduction.checks_passed===520&&C.author_reproduction.exact_file_equality===true);
 add("inherited receipts explicitly historical/replaced",Object.keys(r.inherited_receipt_replacements).length===3&&Object.values(r.inherited_receipt_replacements).every(x=>typeof x==="string"&&x.length>30));
 add("publication actual core/binding",eq(pub.actual_core,coreMeta)&&eq(pub.actual_binding,bindingMeta)&&pub.required_reviewed_commit===core&&pub.source_snapshot===core);
 add("publication fixed counts/descriptor",eq(pub.counts,counts)&&pub.target_descriptor_sha256==="a54965de5dcf19d0a6319394486e1e0961678dad9500bd280a685938eb785b71");
 add("publication all177 independently computed pins",eq(pub.current_core_file_pins.slice().sort((a,b)=>a.path.localeCompare(b.path)),filePins));
 add("publication full184 current versions including receipt",pub.current_core_file_versions===177&&pub.current_binding_file_versions===6&&pub.complete_file_version_reads_before_this_receipt===183&&pub.all_reads_complete===true&&Object.keys(F).length+reads.length===184);
 add("publication all6 binding pins independently match",pub.binding_reads.length===6&&pub.binding_reads.every(x=>{const q=reads.find(y=>y.commit===binding&&y.path===x.path);return !!q&&x.complete===true&&x.commit===binding&&eq(pin(x),H(q.content))&&x.binding.entry.sha===x.git_blob;}));
 add("publication current manifest/readback pins",eq(pub.current_core_manifest,r.current_manifest)&&eq(pub.core_readback_receipt,{commit:binding,path:G+"/CORE_READBACK_RECEIPT.json",...H(D["CORE_READBACK_RECEIPT.json"])}));
 add("publication exact6 documentary delta",eq(normalizedDelta(pub.binding_exact_delta),normalizedDelta(C.binding_delta))&&pub.core_exact_delta_summary.added===140&&pub.core_exact_delta_summary.modified===25&&pub.core_exact_delta_summary.removed===6);
 add("publication complete frame/leaf counts",pub.binding_frames===4&&pub.binding_null_to_core_leaves===6);
 add("preparer current27 binding checks kept separate",pub.final_binding_checks.checks_passed===27&&pub.final_binding_checks.checks_failed===0&&pub.final_binding_checks.checks.length===27&&pub.final_binding_checks.checks.every(x=>x.pass===true));
 add("publication author520 separate and full reproduction",pub.author_checks.passed===520&&pub.author_checks.failed===0&&eq(pub.returned_reproduction,r.returned_reproduction));
 const failed=pub.failed_binding_attempt;
 add("failed preparer404 preserved without invented SHA",failed.actor==="Incoming"&&failed.commit===null&&failed.raw_response.isError===true&&failed.raw_response.structuredContent.error_code==="NOT_FOUND"&&failed.request.parent_sha===core&&failed.request.tree_sha===C.binding_metadata.tree.sha);
 add("actual unchanged Root assist preserves authorship",pub.binding_publication_assist.actor==="Root"&&pub.binding_publication_assist.authorship_transfer===false&&pub.binding_publication_assist.source_or_controller_change===false&&pub.binding_publication_assist.actual_metadata_verified===true);
 add("actual final fulfills exact sole-parent/one-path plan",pub.final_publication_plan.sole_parent===binding&&eq(pub.final_publication_plan.changed_paths,C.final_delta.map(x=>x.path))&&pub.final_publication_plan.actual_final_commit===null);
 add("publication runtime/source/peer preservation",pub.source_audit_review_bytes_unchanged_after_core===true&&pub.controller_workflow_bytes_unchanged_after_core===true&&C.binding_delta.every(x=>six.includes(x.path.slice(G.length+1)))&&C.final_delta[0].path===G+"/PUBLICATION_READBACK.json");
 add("old6/111/exclusions58 and accepted3 remain exact",pub.old_six_original_context_unchanged===true&&pub.original_grafts===111&&pub.original_graft_payloads_read===0&&pub.accepted_exclusions===58&&pub.accepted3_not_selected===true&&pub.original_terminal_and_parser_closed_once===true&&pub.artifact_payloads_unread===true);
 add("publication operation counters zero and no premature result",Object.values(pub.operations).every(x=>x===0)&&pub.original196_status==="UNDECIDED"&&pub.root_control_review===null&&pub.independent_control_review===null&&pub.activation_base===null&&pub.scope_status==="UNFROZEN");
 add("final scope still unfrozen full16/17/48",scope.source_commit===core&&scope.status==="UNFROZEN"&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null&&scope.new_module_count===16&&scope.new_endpoint_count===17&&scope.new_native_stages===48&&scope.old_module_count===6);
 add("final preparation and readiness await genuine controls",prep.source_commit===core&&prep.reviewed_commit===core&&prep.activation_allowed===false&&prep.expected_native_head===null&&eq(prep.current_controls,{root:null,independent:null})&&ready.source_commit===core&&ready.activation_allowed===false&&ready.activation_base===null&&ready.root_control_review===null&&ready.independent_control_review===null);
 add("final exact unchanged native control contract",contract.reviewed_commit===core&&contract.source_snapshot===core&&contract.required_schema==="p196-r95-affine-nine-consumers-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&contract.new_module_count===16&&contract.new_endpoint_count===17&&contract.new_native_stages===48&&contract.old_module_count===6&&contract.source_api_reviews_preserved===true&&contract.source_audit_changed===false&&eq(contract.blockers,[]));
 for(const[role,p]of Object.entries(contract.roles))add("final native-contract role "+role,eq(p,{path:p.path,...H(F[p.path.slice(G.length+1)])}));
 return{schema:"p196-r126-sixteen-pending-documentary-checks-v1",status:"COMPLETE_CURRENT_CORE_BINDING_AND_FINAL_STATIC_REVIEW",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,core,binding,final,current_file_versions:184,complete_frames:4,null_to_core_leaves:6,binding_paths:6,final_paths:1,native_actions:0,original_requests:0,ref_mutations:0};
}
