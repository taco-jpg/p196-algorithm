function checkCurrentRepair(E,H,R,runtimeDelta) {
 const checks=[];function check(name,pass,details){const row={name,pass:!!pass};if(details!==undefined)row.details=details;checks.push(row);}
 const before=E.before,after=E.after,oldRest=before["restore_union91.py"].text,newRest=after["restore_union91.py"].text;
 const D=runtimeDelta(oldRest,newRest,before["prepare_nine_union91_gate.py"].text,after["prepare_nine_union91_gate.py"].text,H,R);
 const bc=JSON.parse(before["CONTROL_REVIEW_CONTRACT.json"].text),cc=JSON.parse(after["CONTROL_REVIEW_CONTRACT.json"].text);
 const bs=JSON.parse(before["scope.json"].text),cs=JSON.parse(after["scope.json"].text);
 const inventory=JSON.parse(after["CARRIER85_INVENTORY.json"].text),manifest=JSON.parse(after["CARRIER85_MANIFEST.json"].text),union=JSON.parse(after["PROVIDER_UNION.json"].text),native=JSON.parse(after["CARRIER85_NATIVE_ACCEPTANCES.json"].text);
 for(const [kind,files] of Object.entries({before,after}))for(const [n,f]of Object.entries(files)){check(kind+"_whole_text_pin_"+n,R.pin(f));if(f.binding){const last=f.binding.chain[f.binding.chain.length-1];check(kind+"_actual_path_blob_"+n,last.type==="blob"&&last.sha===f.git_blob&&last.size===f.bytes&&f.binding.entry.sha===last.sha);}}
 check("actual_core_sole_retirement_parent",E.core.parents.length===1&&E.core.parents[0].sha===E.base.sha&&E.base.sha==="f0f60bec443d125d7b6013701382020a04b1082a");
 check("actual_core_tree",E.core.tree.sha===E.core_tree.sha&&E.core_tree.truncated===false);
 check("whole_restorer_forward_inverse",D.restorer.forward_exact&&D.restorer.inverse_exact);
 check("restorer_exact_1205_bytes_seven_frames",D.restorer.byte_delta===1205&&D.restorer.frames.length===7);
 check("only_restore_carrier_changes",R.same(D.restorer.changed_blocks,["restore_carrier"])&&D.restorer.preamble_unchanged&&D.restorer.block_names_unchanged);
 for(const b of D.restorer.unchanged_blocks)check("unchanged_complete_restorer_block_"+b.name,R.blocks(oldRest).list.find(x=>x.name===b.name).body===R.blocks(newRest).list.find(x=>x.name===b.name).body);
 check("twenty_other_restorer_blocks",D.restorer.unchanged_blocks.length===20);
 check("controller_single_pin_frame_inverse",D.controller.frames.length===1&&D.controller.forward_exact&&D.controller.inverse_exact);
 check("all27_controller_blocks_exact",D.controller.all27_bodies_unchanged&&D.controller.whole_blocks.length===27);
 for(const b of D.controller.whole_blocks)check("unchanged_complete_controller_block_"+b.name,R.blocks(before["prepare_nine_union91_gate.py"].text).list.find(x=>x.name===b.name).body===R.blocks(after["prepare_nine_union91_gate.py"].text).list.find(x=>x.name===b.name).body);
 check("17_current_role_names",Object.keys(cc.roles).length===17&&R.same(Object.keys(bc.roles).sort(),Object.keys(cc.roles).sort()));
 const pre=E.prefix+"/";
 for(const [role,p]of Object.entries(cc.roles)){
  const n=p.path.slice(pre.length),f=after[n];check("current_role_pin_"+role,!!f&&p.path===pre+n&&R.same({bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob},{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
  if(!["controller","union_restorer"].includes(role))check("unchanged_role_"+role,R.same(p,bc.roles[role])&&before[n].text===f.text);
 }
 check("current_contract_actual_core",cc.reviewed_commit===E.core.sha&&cc.source_identity_binding_pending===false);
 check("contract_schema_status_preserved",cc.schema===bc.schema&&cc.required_report_schema===bc.required_report_schema&&cc.required_status===bc.required_status);
 check("contract_counts9_9_91_27_6_111",cc.new_module_count===9&&cc.new_endpoint_count===9&&cc.old_module_count===91&&cc.new_native_stages===27&&cc.legacy_module_count===6&&cc.legacy_graft_count===111);
 check("contract_literal_requirements_preserved",R.same(cc.required_literals,bc.required_literals));
 check("contract_current_two_reviewers_required",R.same(cc.controls_required,["root","independent"])&&cc.distinct_reviewer_strings_required===true&&cc.current_approval===false);
 check("contract_five_freeze_fields_preserved",R.same(cc.freeze_fields,bc.freeze_fields)&&cc.freeze_fields.length===5);
 const withoutFreeze=x=>Object.fromEntries(Object.entries(x).filter(([k])=>!cc.freeze_fields.includes(k)));
 check("scope_only_activation_freeze_fields_reset",R.same(withoutFreeze(bs),withoutFreeze(cs)));
 check("scope_prepared_and_unarmed",cs.status==="PREPARED_INACTIVE"&&cs.activation_base===null&&cs.root_control_review===null&&cs.independent_control_review===null&&cs.source_commit===null);
 check("scope_descriptor_and_counts_unchanged",R.same(cs.targets,bs.targets)&&cs.targets.length===9&&cs.new_module_count===9&&cs.new_endpoint_count===9&&cs.old_module_count===91&&cs.new_native_stages===27);
 check("scope_descriptor_digest",H(R.stable(cs.targets)).sha256===cc.target_descriptor_sha256&&cc.target_descriptor_sha256===bc.target_descriptor_sha256);
 check("full_type_inventory_unchanged",after["FULL_TYPE_INVENTORY.json"].text===before["FULL_TYPE_INVENTORY.json"].text);
 check("workflow_entire_body_unchanged",after["research-serotine134-nine-source-union91.yml.txt"].text===before["research-serotine134-nine-source-union91.yml.txt"].text);
 for(const n of ["sources","reviews","original-members"]){const a=E.before_packet.tree.find(x=>x.path===n),b=E.after_packet.tree.find(x=>x.path===n);check("unchanged_entire_subtree_"+n,!!a&&!!b&&a.type==="tree"&&b.type==="tree"&&a.sha===b.sha);}
 for(const target of cs.targets){
  const source=E.sources_tree.tree.find(x=>x.path===target.source_path.slice((pre+"sources/").length));
  const audit=E.sources_tree.tree.find(x=>x.path===target.audit_path.slice((pre+"sources/").length));
  const review=E.reviews_tree.tree.find(x=>x.path===target.original_source_review.local_file.slice("reviews/".length));
  check("source_path_pin_"+target.module,!!source&&source.sha===target.source_git_blob&&source.size===target.source_bytes);
  check("audit_path_pin_"+target.module,!!audit&&audit.sha===target.audit_git_blob&&audit.size===target.audit_bytes);
  check("source_review_path_pin_"+target.module,!!review&&review.sha===target.original_source_review.git_blob&&review.size===target.original_source_review.bytes);
 }
 check("source_and_audit_count18",E.sources_tree.tree.length===18&&E.reviews_tree.tree.length===9);
 check("inventory605_and_bytes105944620",Object.keys(inventory).length===605&&Object.values(inventory).reduce((s,x)=>s+x.bytes,0)===105944620);
 check("inventory_self_manifest_not_payload",!Object.hasOwn(inventory,"SHA256SUMS.json"));
 check("inventory_frozen_three_pins",R.same(H(after["CARRIER85_INVENTORY.json"].text),{bytes:111032,sha256:"bdabafc2d9397caabc41396799105d1a16ce4e6756faf722f0093e2bd14ae04a",git_blob:"3f02e3eb0118670b5197d325f79217d3fb2d56c2"}));
 check("direct_saved_checksum_equals_inventory",E.producer_inventory.text===after["CARRIER85_INVENTORY.json"].text&&R.pin(E.producer_inventory));
 check("direct_saved_producer_complete_pin",R.pin(E.producer_source));
 const producer=E.producer_source.text;
 check("producer_excludes_self_inventory",producer.includes('for p in paths if p.name!="SHA256SUMS.json"'));
 check("producer_saves_then_refreshes_then_archives",producer.indexOf('save(OUT/"SHA256SUMS.json",inventory)')<producer.lastIndexOf('paths=sorted(p for p in OUT.rglob("*") if p.is_file() and not p.is_symlink())')&&producer.lastIndexOf('paths=sorted(p for p in OUT.rglob("*") if p.is_file() and not p.is_symlink())')<producer.indexOf('for path in paths: handle.add(path,arcname=str(path.relative_to(OUT)),recursive=False)'));
 const f=R.blocks(newRest).list.find(x=>x.name==="restore_carrier").body;
 const guards=[
 ["exact_name",'checksum_name = "SHA256SUMS.json"'],
 ["no_inventory_overlap",'require(checksum_name not in inventory, "Checksum inventory must exclude its own member")'],
 ["copy_payload_inventory",'archive_inventory = dict(inventory)'],
 ["single_added_key",'archive_inventory[checksum_name] = {"bytes": len(inventory_raw), "sha256": sha(inventory_raw)}'],
 ["retain_original_authority_input",'selected = validate_authorities(here, union, inventory, native)'],
 ["retain_original170_14_roles",'require(len(wanted) == 170 and len(metadata_names) == 14, "Unexpected selected carrier role count")'],
 ["exclude_provider_and_authority_overlap",'require(checksum_name not in wanted and checksum_name not in metadata_names, "Checksum member overlaps selected roles")'],
 ["relative_path_validation",'name = str(relative(member.name))'],
 ["regular_nonsparse",'require(member.isfile() and not member.issparse(), "Nonregular or sparse carrier member")'],
 ["no_unknown_or_duplicate",'require(name in archive_inventory and name not in observed, "Unexpected or duplicate carrier member")'],
 ["exact_member_size",'require(member.size == expected["bytes"] and member.size <= manifest["max_member_bytes"], "Carrier member size differs")'],
 ["bounded_stream_read",'block = source.read(min(1024 * 1024, expected["bytes"] + 1 - count))'],
 ["no_member_overflow",'require(count <= expected["bytes"], "Carrier member overflow")'],
 ["complete_member_hash",'require(count == expected["bytes"] and digest.hexdigest() == expected["sha256"], "Carrier member bytes differ")'],
 ["selected64MiB",'require(selected_bytes <= 67108864, "Selected carrier material exceeds bounded budget")'],
 ["metadata1MiB",'require(len(data) <= 1048576, "Original receipt exceeds JSON/log cap")'],
 ["checksum_byte_equality",'require(data == inventory_raw, "Carrier checksum manifest bytes differ")'],
 ["whole_observed_set",'require(observed == set(archive_inventory) and'],
 ["whole_physical_bytes",'total == manifest["expected_regular_file_bytes"] + len(inventory_raw)'],
 ["final_checksum_required",'require(metadata[checksum_name] == inventory_raw, "Missing or changed checksum manifest")'],
 ["inventory_accounting",'"inventory_members": len(inventory), "inventory_file_bytes": manifest["expected_regular_file_bytes"]'],
 ["manifest_accounting",'"checksum_manifest": {"member": checksum_name, **pins(inventory_raw)}']
 ];
 for(const [n,s]of guards)check("current_guard_"+n,f.includes(s));
 check("guard_manifest_pin_before_archive",f.indexOf('require(pins(inventory_raw)')<f.indexOf('archive = assemble_archive('));
 check("guard_type_before_membership_before_stream",f.indexOf('require(member.isfile()')<f.indexOf('require(name in archive_inventory')&&f.indexOf('require(name in archive_inventory')<f.indexOf('source = tar.extractfile(member)'));
 check("guard_checksum_equality_before_write",f.indexOf('require(data == inventory_raw')<f.indexOf('write_new(evidence / "carrier85-original-evidence"'));
 check("guard_complete_set_before_success_return",f.indexOf('require(observed == set(archive_inventory)')<f.indexOf('return {"status": "VERIFIED_GIT_CARRIER_SOURCE_OBJECTS"'));
 check("archive_frozen_and_caps_unchanged",manifest.bytes===30703875&&manifest.sha256==="b6ed8f7f9ac6766186b436d9ae6362ed3282622fde9e394d4dafcb79327deea5"&&manifest.parts.length===8&&manifest.max_decompressed_bytes===134217728&&manifest.max_member_bytes===13922984&&manifest.max_part_bytes===4194304&&manifest.max_selected_bytes===67108864&&manifest.max_archive_entries===4096);
 const wanted=union.providers.filter(x=>x.restoration==="carrier85").flatMap(x=>[x.source.member,x.object.member]);
 const names=new Set(native.records.flatMap(x=>[x.member,...Object.keys(x.record.actual_stage_receipts).map(k=>x.stage_prefix+k)]));
 const sum=xs=>[...xs].reduce((s,k)=>s+inventory[k].bytes,0);
 check("provider_union_partition_85_5_1",union.providers.length===91&&union.providers.filter(x=>x.restoration==="carrier85").length===85&&union.providers.filter(x=>x.restoration==="old6").length===5&&union.providers.filter(x=>x.restoration==="received1912").length===1);
 check("frozen_selected170_provider14_authority",wanted.length===170&&new Set(wanted).size===170&&names.size===14&&!names.has("SHA256SUMS.json")&&!wanted.includes("SHA256SUMS.json"));
 check("selected44973250_below_unchanged_cap",sum(wanted)+sum(names)+111032===44973250&&44973250<manifest.max_selected_bytes);
 check("physical606_106055652",Object.keys(inventory).length+1===606&&sum(Object.keys(inventory))+111032===106055652);
 const outcome=JSON.parse(E.outcome.text),oldResult=JSON.parse(E.saved_result.text);
 check("prior_no_lean_acceptance_preserved",outcome.status==="PREFLIGHT_PASSED_RESTORE_FAILED_NO_LEAN_ATTEMPT"&&outcome.new_lean_compiles===0&&oldResult.accepted_module_count===0&&oldResult.native_stage_count===0&&oldResult.partition.unattempted.length===9);
 check("prior_diagnosis_qualification_preserved",outcome.source_based_diagnosis.qualification.includes("did not print the offending member name"));
 check("no_prohibited_operations",Object.values(E.operations).every(x=>x===0));
 return {schema:"p196-independent-union91-self-manifest-source-checks-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,blockers:checks.filter(x=>!x.pass).map(x=>x.name),runtime_delta:D};
}
function checkPublishedRepair(E,H,R,runtimeDelta) {
 const result=checkCurrentRepair(E,H,R,runtimeDelta),checks=result.checks;
 function check(name,pass){checks.push({name,pass:!!pass});}
 const prefix=E.prefix+"/";
 check("actual_binding_sole_core_parent",E.author_binding.parents.length===1&&E.author_binding.parents[0].sha===E.core.sha);
 check("actual_final_sole_binding_parent",E.author_final.parents.length===1&&E.author_final.parents[0].sha===E.author_binding.sha);
 check("author_final_one_receipt_addition",E.author_final_delta.length===1&&E.author_final_delta[0].status==="added"&&E.author_final_delta[0].path===prefix+"restoration_revision/AUTHOR_FINAL_READBACK.json"&&E.author_final_delta[0].after.sha===E.author_final_receipt.git_blob);
 check("complete_final_receipt_pin",R.pin(E.author_final_receipt));
 check("core_exact82_changes",E.core_delta.length===82&&E.core_delta.filter(x=>x.status==="added").length===67&&E.core_delta.filter(x=>x.status==="modified").length===15&&E.core_delta.every(x=>x.path.startsWith(prefix)));
 check("core_changes_no_selected_mathematical_source",E.core_delta.every(x=>!x.path.startsWith(prefix+"sources/")&&!x.path.startsWith(prefix+"reviews/")&&!x.path.startsWith(prefix+"original-members/")));
 check("core_only_two_python_files_changed",R.same(E.core_delta.filter(x=>x.path.endsWith(".py")).map(x=>x.path).sort(),[prefix+"prepare_nine_union91_gate.py",prefix+"restore_union91.py"].sort()));
 check("core_no_workflow_change",E.core_delta.every(x=>!x.path.startsWith(".github/")&&!x.path.endsWith(".yml.txt")));
 check("binding_exact15_document_changes",E.binding_delta.length===15&&E.binding_delta.filter(x=>x.status==="added").length===6&&E.binding_delta.filter(x=>x.status==="modified").length===9&&E.binding_delta.every(x=>x.path.startsWith(prefix)&&!/\.(?:py|lean|txt|yml)$/.test(x.path)&&x.path!==prefix+"scope.json"));
 const frames=JSON.parse(E.binding_files["restoration_revision/BINDING_DELTA.json"].text).frames;
 check("binding_six_complete_identity_frames",frames.length===6);
 for(const f of frames)check("actual_identity_frame_"+f.path,!!E.core_changed_files[f.path]&&!!E.binding_files[f.path]&&f.before===E.core_changed_files[f.path].text&&f.after===E.binding_files[f.path].text&&R.same(H(f.before),f.before_pin)&&R.same(H(f.after),f.after_pin));
 const old=JSON.parse(E.core_contract.text),now=JSON.parse(E.after["CONTROL_REVIEW_CONTRACT.json"].text);const expected={...old,reviewed_commit:E.core.sha,source_identity_binding_pending:false};
 check("bound_contract_exact_two_field_update",R.same(expected,now));
 for(const r of E.core_read_records){check("complete_actual_core_read_"+r.path.slice(prefix.length),R.pin(r)&&r.commit===E.core.sha&&r.binding.entry.sha===r.git_blob&&r.binding.entry.size===r.bytes);}
 for(const r of E.binding_read_records){check("complete_actual_binding_read_"+r.path.slice(prefix.length),R.pin(r)&&r.commit===E.author_binding.sha&&r.binding.entry.sha===r.git_blob&&r.binding.entry.size===r.bytes);}
 for(const r of E.author_current_body_records){check("complete_author_input_body_bound_"+r.path.slice(prefix.length),R.pin(r)&&r.commit===E.core.sha&&r.binding.entry.sha===r.git_blob&&r.binding.entry.size===r.bytes);}
 check("author214_separate_exact_reproduction",E.author_reproduction.checks_passed===214&&E.author_reproduction.checks_failed===0&&E.author_reproduction.checks.filter(x=>x.name.startsWith("model_")).length===23);
 check("author_binding15_separate_exact_reproduction",E.author_binding_reproduction.checks_passed===15&&E.author_binding_reproduction.checks_failed===0);
 check("source_producer_matches_saved_producer",R.pin(E.producer_original_source)&&E.producer_original_source.text===E.producer_source.text);
 check("current_workflow_absent",E.core_workflows.tree.tree.every(x=>x.path!=="research-serotine134-nine-source-union91.yml"));
 const rc=JSON.parse(E.after["RESTORATION_CONTRACT.json"].text),a=E.accounting;
 check("restoration_contract_current_source",rc.repair.current_source_origin===E.core.sha&&rc.repair.status==="SOURCE_ONLY_RUNTIME_PENDING");
 check("restoration_accounting_matches_independent_totals",rc.carrier85.regular_members===a.physical_regular_members&&rc.carrier85.regular_bytes===a.physical_regular_bytes&&rc.carrier85.payload_inventory_members===a.inventory_members&&rc.carrier85.payload_inventory_bytes===a.inventory_bytes&&rc.carrier85.expected_selected_bytes===a.selected_total_with_manifest);
 check("restoration_contract_checksum_required_nonduplicate_exact",rc.carrier85.checksum_manifest.member==="SHA256SUMS.json"&&rc.carrier85.checksum_manifest.required===true&&rc.carrier85.checksum_manifest.exact_byte_equality===true&&rc.carrier85.checksum_manifest.duplicate_allowed===false);
 const ready=JSON.parse(E.after["READINESS.json"].text);
 check("readiness_binds_actual_core_without_activation",ready.source_commit===E.core.sha&&ready.activation_base===null&&ready.root_control_review===null&&ready.independent_control_review===null&&ready.activation_authorized===false&&ready.native_executed===false);
 check("core_final_runtime_hashes_preserved_by_document_deltas",E.binding_delta.every(x=>!x.path.endsWith(".py"))&&E.author_final_delta.every(x=>!x.path.endsWith(".py")));
 check("historical_reviews_not_current_checks",E.historical_controls.length===2&&E.historical_controls.every(x=>x.counts_counted_as_current===false));
 check("reviewer_operations_all_zero",Object.values(E.operations).every(x=>x===0));
 result.checks_passed=checks.filter(x=>x.pass).length;result.checks_failed=checks.filter(x=>!x.pass).length;result.blockers=checks.filter(x=>!x.pass).map(x=>x.name);result.schema="p196-independent-union91-self-manifest-current-checks-v1";return result;
}
