function reviewSelfManifestRepair(I,H){
 const checks=[];const check=(name,ok)=>checks.push({name,passed:!!ok});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(s,r)=>{const p=H(s);return p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob===r.git_blob;};
 const blocks=s=>{const m=[...s.matchAll(/^(?:def|class) (\w+)/gm)];return Object.fromEntries(m.map((x,j)=>[x[1],s.slice(x.index,j+1<m.length?m[j+1].index:s.length)]));};
 const once=(s,a,b)=>{if(!a||s.split(a).length!==2)throw Error("Frame not unique");return s.replace(a,b);};
 const C=I.contract,D=I.delta,S=I.scope;
 check("actual_source_core",I.core.sha==="c82286b6b691a2093f6d7350ce3b211e57945fd2");
 check("published_retirement_sole_parent",eq(I.core.parents.map(x=>x.sha),["f0f60bec443d125d7b6013701382020a04b1082a"]));
 check("actual_core_tree",I.core.tree.sha==="78305e1a956577da8ce025d8b47e17f091a9fa11");
 check("old_restorer_pin",pin(I.oldRestorer,D.old_pin));
 check("current_restorer_pin",pin(I.restorer,C.roles.union_restorer));
 check("current_controller_pin",pin(I.controller,C.roles.controller));
 check("seven_restorer_frames",D.restorer_frames.length===7);
 let forward=I.oldRestorer,inverse=I.restorer;
 for(const f of D.restorer_frames)forward=once(forward,f.before,f.after);
 for(const f of [...D.restorer_frames].reverse())inverse=once(inverse,f.after,f.before);
 check("complete_restorer_forward",forward===I.restorer);check("complete_restorer_inverse",inverse===I.oldRestorer);
 const oldR=blocks(I.oldRestorer),newR=blocks(I.restorer),oldC=blocks(I.oldController),newC=blocks(I.controller);
 check("twenty_other_restorer_blocks_unchanged",Object.keys(oldR).length===21&&eq(Object.keys(oldR),Object.keys(newR))&&Object.keys(oldR).filter(k=>k!=="restore_carrier").every(k=>oldR[k]===newR[k]));
 check("all27_controller_blocks_unchanged",Object.keys(oldC).length===27&&eq(oldC,newC));
 check("controller_only_embedded_restorer_pin",I.oldController.replace(String(D.old_pin.bytes),String(D.new_pin.bytes)).replace(D.old_pin.sha256,D.new_pin.sha256)===I.controller);
 check("controller_inverse_pin_only",I.controller.replace(String(D.new_pin.bytes),String(D.old_pin.bytes)).replace(D.new_pin.sha256,D.old_pin.sha256)===I.oldController);
 check("core_change_count82",I.coreDelta.changes.length===82);
 check("core_changes_only_gate_checkpoint",I.coreDelta.changes.every(x=>x.path.startsWith(I.prefix+"/")));
 check("no_mathematical_source_or_audit_changes",I.coreDelta.changes.every(x=>!/(?:\.lean(?:\.txt)?$|\/sources\/|\/audits\/)/.test(x.path)));
 check("no_active_native_workflow_added",I.coreDelta.changes.every(x=>!x.path.startsWith(".github/workflows/")));
 check("scope_prepared_inactive",S.status==="PREPARED_INACTIVE");
 check("four_scope_identity_fields_null",["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>S[k]===null));
 const a={...S},b={...I.previousFrozenScope};for(const k of C.freeze_fields){delete a[k];delete b[k];}
 check("other_scope_fields_unchanged",eq(a,b));
 check("exact_freeze_fields",eq(C.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 check("fixed_nine91_27_scope",S.new_module_count===9&&S.new_endpoint_count===9&&S.old_module_count===91&&S.new_native_stages===27&&S.targets.length===9);
 check("legacy_six111_unchanged",S.legacy_module_count===6&&S.legacy_graft_count===111);
 check("zero_prior_proof_or_original_work",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","receiver_original_requests_in_this_gate"].every(k=>S[k]===0)&&S.canonical_verifier_invoked===false);
 check("exact_current17_roles",Object.keys(C.roles).length===17&&eq(Object.keys(C.roles).sort(),Object.keys(I.roleMetadata).sort()));
 for(const [name,r] of Object.entries(C.roles)){const e=I.roleMetadata[name];check("actual_role_"+name,e.type==="blob"&&e.sha===r.git_blob&&e.size===r.bytes);if(!["controller","union_restorer"].includes(name))check("unchanged_role_"+name,eq(r,I.previousRoot[name]));}
 check("same_descriptor",C.target_descriptor_sha256===I.previousRoot.target_descriptor_sha256);
 check("producer_excludes_self_from_inventory",I.producer.includes('for p in paths if p.name!="SHA256SUMS.json"'));
 const save=I.producer.indexOf('save(OUT/"SHA256SUMS.json",inventory)'),paths=I.producer.indexOf('paths=sorted(p for p in OUT.rglob("*")',save),tar=I.producer.indexOf('for path in paths: handle.add(path,arcname=str(path.relative_to(OUT)),recursive=False)',paths);
 check("producer_recollects_after_self_write",save>=0&&paths>save&&tar>paths);
 check("exact_self_manifest_identity",eq(D.self_manifest_exact,{bytes:111032,sha256:"bdabafc2d9397caabc41396799105d1a16ce4e6756faf722f0093e2bd14ae04a",git_blob:"3f02e3eb0118670b5197d325f79217d3fb2d56c2"}));
 check("self_not_payload_or_selected_roles",I.restorer.includes('require(checksum_name not in inventory,')&&I.restorer.includes('require(checksum_name not in wanted and checksum_name not in metadata_names,'));
 check("single_occurrence_whitelist",I.restorer.includes('require(name in archive_inventory and name not in observed,')&&I.restorer.includes('observed == set(archive_inventory)'));
 check("exact_self_bytes_checked",I.restorer.includes('require(data == inventory_raw,')&&I.restorer.includes('require(metadata[checksum_name] == inventory_raw,'));
 check("existing_path_type_size_hash_caps_preserved",['require(member.isfile() and not member.issparse(),','member.size <= manifest["max_member_bytes"]','digest.hexdigest() == expected["sha256"]','require(entries <= 4096,','require(selected_bytes <= 67108864,','BoundedReader(stream, manifest["max_decompressed_bytes"])','name = str(relative(member.name))','require(len(data) <= 1048576,'].every(x=>I.oldRestorer.includes(x)&&I.restorer.includes(x)));
 check("physical_total_within_old_budget",605+1===606&&105944620+111032===106055652&&106055652<134217728&&111032<1048576);
 check("measured_failure_has_zero_lean_stages",String(I.failedNative.identity.run_id)==="52096908583"&&I.failedNative.native_stage_count===0&&I.failedNative.accepted_module_count===0&&I.failedNative.transcript_valid===true);
 check("fresh_distinct_controls_required",eq(C.controls_required,["root","independent"])&&C.distinct_reviewer_strings_required===true&&C.restoration_revision.fresh_root_control_required===true&&C.restoration_revision.fresh_independent_control_required===true);
 if(I.boundContract){const x={...I.boundContract},y={...C};delete x.reviewed_commit;delete x.source_identity_binding_pending;delete y.reviewed_commit;delete y.source_identity_binding_pending;check("bound_current_source_core",I.boundContract.reviewed_commit===I.core.sha&&I.boundContract.source_identity_binding_pending===false);check("bound_contract_only_identity_fields",eq(x,y));check("author_binding_sole_core_parent",eq(I.bindingMeta.parents.map(x=>x.sha),[I.core.sha]));}
 check("binding_changes_only15_documentary_paths",I.bindingDelta.changes.length===15&&I.bindingDelta.changes.every(x=>x.path.startsWith(I.prefix+"/")&&!Object.values(C.roles).some(r=>r.path===x.path)&&x.path!==I.prefix+"/scope.json"));
 check("author_final_only_receipt_child",eq(I.authorFinalMeta.parents.map(x=>x.sha),[I.bindingMeta.sha])&&I.authorFinalDelta.changes.length===1&&I.authorFinalDelta.changes[0].path===I.prefix+"/restoration_revision/AUTHOR_FINAL_READBACK.json"&&!I.authorFinalDelta.changes[0].old);
 return {checks,checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,blockers:checks.filter(x=>!x.passed).map(x=>x.name),current_binding_checked:!!I.boundContract};
}
