function checkStrictWidthPrivateRepairControls(I,H){
 const result=[],add=(name,pass,detail)=>result.push({name,pass:!!pass,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),c=x=>JSON.parse(JSON.stringify(x)),w=x=>JSON.stringify(x,null,2)+"\n";
 const F=I.files,P=I.pins,T=JSON.parse(F.template.body),OT=JSON.parse(F.oldTemplate.body),M=JSON.parse(F.manifest.body),OM=JSON.parse(F.oldManifest.body),C=JSON.parse(F.closure.body),OC=JSON.parse(F.oldClosure.body),D=JSON.parse(F.delta.body),R=F.runner.body,OR=F.oldRunner.body,W=F.workflow.body,OW=F.oldWorkflow.body,S=I.spec;
 for(const[name,f]of Object.entries(F))add("whole_pin_"+name,eq(H.fingerprint(f.body),f.pin));
 function patch(b,ops,inverse){for(const o of inverse?[...ops].reverse():ops){const before=inverse?o.after:o.before,after=inverse?o.before:o.after;if(b.split(before).length!==2)return null;b=b.replace(before,after);}return b;}
 add("one_runner_context",D.runner.operations.length===1);add("four_workflow_contexts",D.workflow.operations.length===4);
 add("runner_forward",patch(OR,D.runner.operations,false)===R);add("runner_inverse",patch(R,D.runner.operations,true)===OR);
 add("workflow_forward",patch(OW,D.workflow.operations,false)===W);add("workflow_inverse",patch(W,D.workflow.operations,true)===OW);
 add("workflow_exact_labels",eq(D.workflow.operations.map(x=>x.label),["activation_trigger","runner_download_pin","activation_download","activation_runner_pin"]));
 const canonical=v=>Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;
 function meta(original,ops,inverse){
  let x=c(original);for(const raw of inverse?[...ops].reverse():ops){const o=inverse?{...raw,op:raw.op==="add"?"remove":raw.op==="remove"?"add":raw.op,before:raw.after,after:raw.before}:raw;let parent=x;for(const k of o.path.slice(0,-1))parent=parent[k];const key=o.path.at(-1),v=o.path.length?parent[key]:x;
   if(o.op==="order"){if(!eq(Object.keys(v),o.before))throw Error("order preimage");const n=Object.fromEntries(o.after.map(k=>[k,v[k]]));if(o.path.length)parent[key]=n;else x=n;continue;}
   if(o.path.length===0)throw Error("root replacement");if(o.op==="add"){if(Array.isArray(parent))parent.splice(key,0,c(o.after));else{if(Object.hasOwn(parent,key))throw Error("existing add");const e=Object.entries(parent);e.splice(o.insert_at,0,[key,c(o.after)]);for(const k of Object.keys(parent))delete parent[k];Object.assign(parent,Object.fromEntries(e));}continue;}
   if(!eq(canonical(v),canonical(o.before)))throw Error("value preimage");if(o.op==="remove"){if(Array.isArray(parent))parent.splice(key,1);else delete parent[key];}else if(o.op==="replace")parent[key]=c(o.after);else throw Error("operation");
  }return x;
 }
 for(const name of["manifest","closure","template","installation"]){const before=JSON.parse(F["old"+name[0].toUpperCase()+name.slice(1)].body),after=JSON.parse(F[name].body),d=D.metadata[name];add(name+"_forward",w(meta(before,d.operations,false))===F[name].body);add(name+"_inverse",w(meta(after,d.operations,true))===F["old"+name[0].toUpperCase()+name.slice(1)].body);add(name+"_no_root_value_replacements",d.operations.every(o=>o.op==="order"||o.path.length>0));}
 const parse=b=>JSON.parse(JSON.parse(b.split("\n").find(x=>x.startsWith("TARGETS = json.loads(")).slice("TARGETS = json.loads(".length,-1)));const target=parse(R)[0],old=parse(OR)[0];
 add("single_target_exact",parse(R).length===1&&eq(target,I.target));
 for(const field of["module","source_imports","source_commands","source_queries","audit_pin","audit_git_sha1","audit_imports","audit_commands","audit_queries","source_relative_path","source_archive_path","audit_relative_path","audit_archive_path","literal_declarations","public_theorem_declarations","predicate_declarations","definition_declarations","proposition_definition_declarations","object_relative_path","required_leaf_stage_order","required_leaf_stage_count","provider_scope"])add("unchanged_target_"+field,eq(target[field],old[field]));
 add("current_source_identity",eq(target.source_pin,[P.source.bytes,P.source.sha256])&&target.source_git_sha1===P.source.git_blob_sha1);
 add("current_source_peer_identity",target.source_review_blob===P.sourcePeer.git_blob_sha1&&eq(T.current_source_authority.source_peer,P.sourcePeer));
 add("current_focused_review",T.current_source_authority.genuine_comparisons===I.currentReviewComparisons&&T.current_source_authority.genuine_assessments===I.currentReviewAssessments);

 add("correct_repair_author_roles",T.current_source_authority.source_author==="Cap950"&&T.current_source_authority.source_reviewer==="Root797");
 add("original_source_review_retained",eq(T.current_source_authority.original_complete_review_retained,{pin:P.oldSourcePeer,comparisons:291,assessments:18,repeated:false}));
 add("actual_failure_control_peer",I.failureHistory.genuine_control_peer.git_blob_sha1===P.oldControlPeer.git_blob_sha1);
 add("source_publication_alias",eq(target.source_origin,I.sourceOrigin)&&eq(target.source_review_origin,I.peerOrigin));
 add("unchanged_audit_origin",eq(target.audit_origin,old.audit_origin)&&eq(T.current_source_authority.audit,P.audit));
 const currentPeer=JSON.parse(F.sourcePeer.body);
 add("current_peer_exact_repair_source_audit_delta",eq(currentPeer.source,P.source)&&eq(currentPeer.full_literal_audit,P.audit)&&eq(currentPeer.exact_delta,P.sourceDelta));
 add("current_peer_complete_interface_inventory",eq(currentPeer.interfaces.map(x=>x.arity),[9,10,7,0])&&currentPeer.queries.source===8&&currentPeer.queries.audit===8&&currentPeer.definitions===3);
 add("current_peer_independent_roles_and_counts",currentPeer.reviewer==="/root"&&currentPeer.author==="/root/cap_continuation"&&currentPeer.current_comparisons===56&&currentPeer.mathematical_assessments===6&&eq(currentPeer.prior_genuine_peer,P.oldSourcePeer)&&currentPeer.prior_suite_repeated===false);
 const cmds=b=>b.split("\n").map(x=>x.trim()).filter(x=>x.startsWith("#"));
 add("eight_source_outputs",eq(cmds(F.source.body),target.source_commands)&&target.source_queries.length===8);
 add("eight_full_outputs",eq(cmds(F.audit.body),target.audit_commands)&&target.audit_queries.length===8);
 add("four_full_interfaces",target.literal_declarations===4&&eq(T.current_source_authority.public_arities,[9,10,7,0])&&eq(T.current_source_authority.full_literal_arities,[9,10,7,0]));
 add("three_definitions_three_propositions",target.definition_declarations===3&&target.predicate_declarations===3&&T.current_source_authority.value_definitions===0);
 add("all214_provider_rows_literal",M.objects.length===214&&eq(M.objects,OM.objects));
 add("all231_identities_unchanged",F.identities.body===F.oldIdentities.body&&JSON.parse(F.identities.body).objects.length===231);
 add("same_exact_imports",eq(M.accepted_imports,OM.accepted_imports)&&eq(C.graph,OC.graph)&&eq(C.topological_order,OC.topological_order));
 add("all_five_archives_literal",eq(M.archives,OM.archives)&&Object.keys(M.archives).length===5);
 add("exact214_provider_transport",M.objects.reduce((n,x)=>n+x.expected_object.bytes,0)===165108392&&M.objects.reduce((n,x)=>n+x.parts.length,0)===157&&M.objects.filter(x=>x.encoding==="archive-member").length===157);
 add("all_counts_unchanged",eq(T.expected_provider_counts,OT.expected_provider_counts)&&eq(C.counts,OC.counts)&&eq(M.selected_provider_counts,OM.selected_provider_counts));
 add("archive_constant_byte_exact",R.split("\n").find(x=>x.startsWith("ORIGINAL_ACCEPTED_ARCHIVES = "))===OR.split("\n").find(x=>x.startsWith("ORIGINAL_ACCEPTED_ARCHIVES = ")));
 add("historical_identity_constants_byte_exact",R.split("\n").find(x=>x.startsWith("PHYSICAL_CUSTODY = "))===OR.split("\n").find(x=>x.startsWith("PHYSICAL_CUSTODY = "))&&R.split("\n").find(x=>x.startsWith("PHYSICAL_CUSTODY_GIT = "))===OR.split("\n").find(x=>x.startsWith("PHYSICAL_CUSTODY_GIT = ")));
 add("manifest_pin_updated",eq(T.closed_manifest_pin,[F.manifest.pin.bytes,F.manifest.pin.sha256])&&eq(C.manifest,F.manifest.pin));
 add("closure_pin_updated",eq(T.exact_selected_closure,F.closure.pin));
 add("template_runner_workflow_hashes",T.approved_runner_sha256===F.runner.pin.sha256&&T.approved_workflow_sha256===F.workflow.pin.sha256);
 add("workflow_runner_hash_twice",W.split(F.runner.pin.sha256).length-1===2);
 add("workflow_new_source_hash_twice",W.split(P.source.sha256).length-1===2);
 add("new_source_claim_exact",T.claim_path==="research/checkpoints/owner-native-verification/claims/"+P.source.sha256+".json"&&T.activation_path===S.root+"/activations/"+P.source.sha256+".json");
 add("current_scope_repair01",T.scope_id===S.scope);
 add("disabled_fresh_authority",T.enabled===false&&T.approved_preparation_commit===null&&T.owner_authorization===null&&T.current_root_ledger===null&&T.current_genuine_control_review===null&&T.physical_installation===null);
 add("three_strict_gates_unchanged",eq(T.required_leaf_actions,OT.required_leaf_actions)&&eq(target.required_leaf_stage_order,["compile","default_replay","full_literal_audit"]));
 add("limits_and_budget_unchanged",eq(T.limits,OT.limits)&&T.runner_budget_seconds===OT.runner_budget_seconds);
 add("owner_dedup_and_claim_controls_unchanged",eq(T.deduplication,OT.deduplication)&&eq(T.provider_restoration,OT.provider_restoration));
 add("public_exporter_and_authority_runtime_unchanged",patch(R,D.runner.operations,true)===OR);
 add("workflow_permissions_serial_limits_unchanged",W.includes("permissions:\n  actions: read\n  contents: read\n")&&W.includes("group: p196-owner-native-verification-v1\n  cancel-in-progress: false")&&W.includes("timeout-minutes: 14"));
 const failure=JSON.parse(F.failure.body),receipt=JSON.parse(F.failureReceipt.body),history=I.failureHistory;
 add("complete_failure_source_and_run",failure.run===52921011362&&failure.job===163840843851&&failure.head==="0e1bd56bd65db8002be0a19ddb079f23f5814a07"&&eq(failure.source,P.oldSource));
 add("complete_receipt_bound",failure.full_receipt.git_blob_sha1===F.failureReceipt.pin.git_blob_sha1&&failure.full_receipt.sha256===F.failureReceipt.pin.sha256);
 add("complete_log_bound",failure.complete_compile_log.git_blob_sha1===F.failureLog.pin.git_blob_sha1&&failure.complete_compile_log.sha256===F.failureLog.pin.sha256);
 add("no_original_admission",failure.actual_failure.admitted_modules.length===0&&failure.actual_failure.default_replay_entered===false&&failure.actual_failure.full_literal_audit_entered===false);
 add("old_claim_remains_spent",failure.source_claim_remains_consumed===true&&history.source_claim_remains_consumed===true);
 add("once_charge_exact",failure.whole_seconds_added_once==="30.617303490"&&receipt.current_runner_charge_seconds==="30.617303490"&&history.whole_seconds_already_charged_once==="30.617303490");
 add("historical_full_receipt_log_retained",history.complete_receipt.git_blob_sha1===F.failureReceipt.pin.git_blob_sha1&&history.complete_compile_log.git_blob_sha1===F.failureLog.pin.git_blob_sha1);
 add("new_charge_zero_unknown_totals",T.accounting_prerequisites.target_new_charge_here==="0"&&T.accounting_prerequisites.historical_all_time_totals===null);
 add("standard_alias_present",JSON.parse(F.installation.body).files.some(x=>x.path.endsWith("/STANDARD_LIBRARY_PINS.json")&&x.pin.git_blob_sha1===F.standard.pin.git_blob_sha1));
 add("current_peer_alias_present",JSON.parse(F.installation.body).files.some(x=>x.path.endsWith("/CURRENT_SOURCE_REVIEW.json")&&x.pin.git_blob_sha1===P.sourcePeer.git_blob_sha1));
 add("no_installation_or_execution",JSON.parse(F.installation.body).native_calls===0&&JSON.parse(F.installation.body).provider_calls===0&&JSON.parse(F.installation.body).ref_mutations===0);
 const sourceDelta=JSON.parse(F.sourceDelta.body);
 add("one_private_source_span_bound",sourceDelta.changes.length===1&&eq(sourceDelta.changes.map(x=>x.name.split(":")[0]),["flat_even_prefix_carries"])&&eq(sourceDelta.baseline,P.oldSource)&&eq(sourceDelta.current,P.source)&&eq(sourceDelta.unchanged_full_audit,P.audit));
 add("source_delta_forward_exact",patch(F.oldSource.body,sourceDelta.changes,false)===F.source.body);
 add("source_delta_inverse_exact",patch(F.source.body,sourceDelta.changes,true)===F.oldSource.body);
 add("source_public_header_definition_import_identity",eq(currentPeer.changed_private_bodies,["flat_even_prefix_carries"])&&currentPeer.original_source.git_blob_sha1===P.oldSource.git_blob_sha1&&currentPeer.assessments[0].includes("All13 headers,12 other complete declarations"));
 add("original_diagnosis_retained_correction_explicit",eq(history.actual_failure,failure.actual_failure)&&history.diagnosis_correction===sourceDelta.diagnosis_correction&&JSON.parse(F.failurePublicationRecord.body).diagnosis.includes("Original exact source already contained Nat.add_zero")&&currentPeer.assessments[1].includes("already contains Nat.add_zero"));
 add("operative_packet_unchanged",S.root===I.oldSpec.root&&R.includes("PACKET = "+JSON.stringify(S.root))&&W.includes("      P196_PACKET: "+S.root));
 add("operative_executing_workflow_unchanged",S.workflow===I.oldSpec.workflow&&R.includes(JSON.stringify("/"+S.workflow+"@refs/heads/main"))&&W.includes('workflow=fetch("'+S.workflow+'",100000)')&&T.workflow_path===S.workflow);
 add("only_target_runtime_label",eq(D.runner.operations.map(x=>x.label),["current_repaired_target_authority"]));
 add("old_Root63_current_control_authority",JSON.parse(F.oldControlPeer.body).current_comparisons===63&&JSON.parse(F.oldControlPeer.body).current_assessments===12&&P.oldControlPeer.git_blob_sha1==="7457f8be8a9b76b4757f94c9f62f1aba9a9f460b");
 add("all_required_physical_aliases",JSON.parse(F.installation.body).files.length===10&&["runner","workflow","template","manifest","identities","closure","source","audit","source_peer","standard"].every(k=>JSON.parse(F.installation.body).files.some(x=>x.kind===k&&x.required===true&&x.whole_read===true)));

 const standard=JSON.parse(F.standard.body),pn=standard.files.find(x=>x.path==="lib/lean/Lean/PrivateName.olean");
 add("protected_PrivateName_pin_unchanged",eq(T.protected_standard_import,OT.protected_standard_import)&&pn.bytes===84280&&pn.sha256==="01331d62033f1a153ccfce0e26b19eec216989653b9170e09690f3f30017cd9e"&&pn.permissions===420);
 add("exact_standard_target_and_graph_allowance",R.includes('require(set(target["source_imports"]) <= available | {"Lean.PrivateName"}, "New target is ordered before its dependency")')&&R.includes('if name in {"Std", "Lean.PrivateName"}:')&&!R.includes('name.startswith("Lean")'));
 add("provider_standard_guard_unchanged",R.includes('all(isinstance(dep, str) and dep in set(expected) | {"Std", "Lean.PrivateName"} for dep in imports)')&&eq(Object.entries(M.accepted_imports).filter(([,xs])=>xs.includes("Lean.PrivateName")).map(([k])=>k),["OneEightLow111FirstHitHeadElevenZeroRunAncestryCore","OneEightLow111FirstHitHeadElevenZeroRunLateCore"]));
 const pub=JSON.parse(F.publicationMetadata.body),sd=JSON.parse(pub.source_directory_response),rd=JSON.parse(pub.root_directory_response);
 add("exact_current_source_publication",pub.commit==="b97fe7abc840773d577abf440076363b54ecc70d"&&sd.some(x=>x.path===target.source_origin.path&&x.sha===P.source.git_blob_sha1&&x.size===P.source.bytes)&&rd.some(x=>x.path===target.source_review_origin.path&&x.sha===P.sourcePeer.git_blob_sha1&&x.size===P.sourcePeer.bytes));
 add("unchanged_audit_also_republished",sd.some(x=>x.path.endsWith("/source/ModuleLiteralAudit.lean.txt")&&x.sha===P.audit.git_blob_sha1&&x.size===P.audit.bytes));
 add("metadata110_operations_no_orders",Object.values(D.metadata).reduce((s,x)=>s+x.operation_count,0)===110&&Object.values(D.metadata).every(x=>x.property_order_operations===0));
 add("original_control_peer_binds_all_baseline_files",["runner","workflow","template","manifest","identities","closure"].every(k=>eq(JSON.parse(F.oldControlPeer.body)[k],F["old"+k[0].toUpperCase()+k.slice(1)].pin)));
 return{schema:"p196-strict-width-private-repair01-current-control-comparisons-v1",pass:result.every(x=>x.pass),comparison_count:result.length,failed:result.filter(x=>!x.pass),comparisons:result,scope:"Current source-bound control/failure/inverse metadata only. No old finite/orbit/source/provider/native suite.",native:0,provider:0};
}
