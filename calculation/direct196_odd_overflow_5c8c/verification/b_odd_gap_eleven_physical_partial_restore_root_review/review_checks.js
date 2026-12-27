function reviewPartialRestorer(packet, descriptorRaw, oldBodies, custodyPeerRaw, U) {
 const B="calculation/direct196_odd_overflow_5c8c/verification/b_odd_gap_eleven_physical_partial_restore_draft/";
 const C="calculation/direct196_odd_overflow_5c8c/isolated/b_odd_gap_eleven_stage1/";
 const checks=[],check=(id,pass,evidence)=>checks.push({id,pass:!!pass,...(evidence===undefined?{}:{evidence})});
 const pin=s=>({bytes:U.bytes(s),sha256:U.sha256(s),git_blob:U.git(s)});
 const same=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
 function sort(v){if(Array.isArray(v))return v.map(sort);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])]));return v;}
 function fn(src,n){let i=src.search(new RegExp("^def "+n+"\\(","m"));if(i<0)return null;let e=src.indexOf("\ndef ",i+1);return src.slice(i,e<0?undefined:e+1);}
 const source=packet[B+"restore_j_partial.py.txt"],map=JSON.parse(packet[B+"source_map.json"]),api=JSON.parse(packet[B+"api.json"]),manifest=JSON.parse(packet[B+"manifest.json"]),assembly=JSON.parse(packet[B+"readback/assembly.json"]);
 const d=JSON.parse(descriptorRaw),old=JSON.parse(oldBodies[C+"policy.json"]),prior=JSON.parse(oldBodies[C+"original_j_three.json"]),reuse=JSON.parse(packet[B+"reuse_j_partial.template.json"]),retained=JSON.parse(packet[B+"retained_j_partial.template.json"]),peer=JSON.parse(custodyPeerRaw);
 check("candidate-source-pin",same(pin(source),map.source)&&same(map.source,api.source_pin),pin(source));
 check("all-source-ASCII",/^[\x00-\x7F]*$/.test(source));
 check("whole-partial-descriptor",U.git(descriptorRaw)==="0a9c0f44bb23f452aaf896784bab000d98dfa94d"&&U.sha256(descriptorRaw)==="c2a8fc6be6526ede92d049a673d0594151644308734a612d2de69cbef56231d7"&&U.bytes(descriptorRaw)===483975,pin(descriptorRaw));
 check("independent-custody-peer-bound",U.git(custodyPeerRaw)==="b7b1b532db48632b1dde2f68e9c2a6781a949034"&&peer.candidate.commit==="422c28664b30a3c0ee916fbebda38b3b87c0d60e"&&peer.findings.length===0,{status:peer.status,git:U.git(custodyPeerRaw)});
 for(const x of manifest.files)check("whole-candidate-file:"+x.path,same(pin(packet[B+x.path]),{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),pin(packet[B+x.path]));
 for(const a of assembly.bodies){
  let joined="",offset=0;
  for(const x of a.parts){const s=packet[B+x.path];check("carrier-part:"+x.path,x.character_offset===offset&&x.character_count===s.length&&same(pin(s),{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}));joined+=s;offset+=s.length;}
  check("whole-carrier:"+a.path,joined===packet[B+a.path]&&same(pin(joined),{bytes:a.bytes,sha256:a.sha256,git_blob:a.git_blob}));
 }
 const funcs={};
 for(const x of map.function_slices){
  const s=source.slice(x.offset,x.end);funcs[x.name]=s;
  check("complete-function:"+x.name,s===fn(source,x.name)&&s.startsWith(x.signature+":\n")&&same(pin(s),x.pin),{signature:x.signature,bytes:U.bytes(s),git_blob:U.git(s)});
 }
 check("API-complete-function-order",same(api.functions.map(x=>x.name),map.function_slices.map(x=>x.name)));
 check("API-exact-signatures",api.functions.every(x=>funcs[x.name].startsWith(x.signature+":\n")));
 for(const n of map.retained_exact_primitives)check("unchanged-retained-primitive:"+n,fn(oldBodies[C+"restore_j_three.py"],n)===funcs[n]);
 for(const [file,expected] of [["restore_j_three.py","03872cd132db43dedffa51fc102d0fc81da300e250dce0d98f1708efd4e6b530"],["common.py","c537e36f84ed2e522cb6b16eb9014407eae1ed6d8b1d6928d5a42e0d36896034"],["policy.json","9b04871a589e071b25beabb241f70c825fb32aba3756d89712a75e1051ce0aab"],["original_j_three.json","4ae413afd3586e2d51cd6a8548e657318dde3cf0fa61c83feb57b8427422e712"]])check("retained-whole-body:"+file,U.sha256(oldBodies[C+file])===expected,pin(oldBodies[C+file]));
 check("only-live-verify-call",(source.match(/\.verify\(/g)||[]).length===1&&funcs.acquire_originals.includes("common.verify(root, out, root / CONTROL / \"policy.json\", policy)"));
 check("no-historical-verify",!/(?:old_common|j_common|i_common|f_common|previous)\.verify\(/.test(source));
 check("no-environment-reassignment",!/^ *os\.environ\[.*\]\s*=/m.test(source));
 check("no-subprocess-or-native-run-call",!/\b(?:subprocess|Popen|os\.system|utility\.run_targets)\b/.test(source));
 check("no-old-acquisition-call",!/\b(?:previous|i_restorer|three|two|one|eight)\.(?:restore|acquire_originals)\(/.test(source));
 check("one-outer-binary-reader-call",(source.match(/reader\.get\(/g)||[]).length===1);
 check("six-seeded-nested-carriers",(funcs.acquire_originals.match(/three\.seed_nested\(/g)||[]).length===6);
 check("all-seven-caches-fresh",funcs.acquire_originals.includes("len(set(cache_names)) == 7")&&funcs.acquire_originals.indexOf("all seven custody caches are fresh")<funcs.acquire_originals.indexOf("reader.get("));
 check("current-verify-precedes-outer-request",funcs.acquire_originals.indexOf("common.verify(")<funcs.acquire_originals.indexOf("reader.get("));
 check("all-whole-contracts-before-writer",funcs.acquire_originals.indexOf("validate_all(")<funcs.acquire_originals.indexOf("common.atomic("));
 check("all-whole-contracts-before-original-installer",funcs.install_original_targets.indexOf("_validate_restored_bundle(")<funcs.install_original_targets.indexOf("previous.install_original_targets("));
 check("whole-prior335-dictionary-preserved",same(d.accepted335,prior.accepted335));
 check("whole-prior338-dictionary-preserved",same(d.accepted338,prior.accepted338));
 check("whole-three-global-contracts-preserved",same(d.original_global_bindings,prior.original_global_bindings));
 check("whole-original-target-binding",same(d.source_targets[d.partial_module],old.targets[d.partial_module]));
 check("original-source-remains-distinct-from-audit-repair",d.source_targets[d.partial_module].source_sha256==="335a093e2ad1051f8bbb1dd556ffd6aaf123674643483662410046bd2a22ef76"&&d.source_targets[d.partial_module].audit_sha256==="f70098e08faef12c6016828f2813bb43b99e22db4231211ac1b1206e3ef4d7cf"&&reuse.repaired_audit_sha256==="684a58bea1f3334381ff41ddab9865da823ee9a5b85fe5708ceb413f096547f3");
 check("global-target-order",same(old.target_order,d.counts.original_target_order)&&same(old.target_order,[...reuse.completed_modules,reuse.partial_module,...reuse.remaining_modules]));
 check("three-complete-plus-one-pending-plus27",reuse.completed_modules.length===3&&reuse.remaining_modules.length===27&&old.target_order.length===31);
 check("partial-six-endpoints-no-definitions",d.original_partial_target.endpoints.length===6&&old.targets[d.partial_module].definition_endpoints.length===0);
 check("local-three-actions-and-failed-fourth",d.original_partial_local_contract.actions.length===3&&d.original_partial_local_contract.full_type_audit.status==="failed"&&d.original_partial_local_contract.status==="running");
 check("global-failed-no-partial-binding",d.original_global_fields.status==="FAILED_INCOMPLETE"&&!Object.hasOwn(d.original_global_bindings,d.partial_module)&&d.original_acceptance===null);
 check("same-object-exact-byte-identity",d.object_pins[d.partial_module].bytes===1344696&&d.object_pins[d.partial_module].sha256==="ef1652faf8b50e5e437076fa790ca7c8fb23df6bbd39451053007181f0b2d3fe"&&same(d.object_pins[d.partial_module],d.binary_pins["payload/"+old.targets[d.partial_module].object]));
 check("source-and-passed-logs-only-stage",funcs.partial_members.includes('members = [node + "/target-0.json", node + "/AuditTarget0.lean"]')&&funcs.partial_members.includes('members += [node + "/" + name + ".log" for name in PASSED_ACTIONS]'));
 check("failed-records-excluded-from-staging",!funcs.partial_members.includes("/execution.json")&&!funcs.partial_members.includes("FAILED_ACTION"));
 check("exact-five-staged-leaves-inventory",funcs.stage_pending_target.includes("actual_members == set(members)")&&funcs.stage_pending_target.includes("exactly five staged passed files"));
 check("source-audit-before-pending-copy",funcs.stage_pending_target.indexOf("unchanged source and repaired full audit pass")<funcs.stage_pending_target.indexOf("common.copy_exact("));
 check("exclusive-pending-destinations",funcs.stage_pending_target.includes("not destination.exists()")&&funcs.stage_pending_target.includes("not (out / node).exists()"));
 check("exact338-before-staging",funcs.stage_pending_target.includes("len(ready) == len(expected) == 338")&&funcs.stage_pending_target.includes("_object_inventory(out, common) == expected"));
 check("exact339-after-staging",funcs.stage_pending_target.includes("len(expected) == 339")&&funcs.stage_pending_target.includes('expected[b["object"]] = obj["sha256"]'));
 check("pending-return-no-readiness",funcs.pending_identity.includes('"full_type_acceptance": False, "completed_module": False, "ready_membership": False'));
 check("no-new-first-three-actions",funcs.pending_identity.includes('"new_compilation": False, "new_replay": False, "new_imported_endpoint_audit": False'));
 check("staged-validation-leaves-current-output-validation-to-controller",funcs.validate_staged.includes("controller separately validates new audit outputs")&&!funcs.validate_staged.includes("full_type_acceptance\": True"));
 check("original-eight-value-contract",api.eight_value_original335_tuple.length===8&&api.returns.restore==="unchanged eight_value_original335_tuple"&&api.returns.validate_restored==="unchanged eight_value_original335_tuple");
 check("restore-return-unchanged",funcs.restore.includes("return acquire_originals(")&&funcs.acquire_originals.trimEnd().endsWith("return result"));
 check("validate-return-unchanged",funcs.validate_restored.trimEnd().endsWith("return result"));
 check("installer-return-pair-only",funcs.install_original_targets.trimEnd().endsWith("return completed, global_bindings"));
 check("stager-return-distinct-pending",funcs.stage_pending_target.trimEnd().endsWith("return validate_staged(root, out, common, policy, descriptor, utility)")&&funcs.validate_staged.trimEnd().endsWith("return pending_identity(policy, descriptor)"));
 check("outer-binary-bound16MiB",source.includes("BINARY_CAP = 16 * 1048576")&&d.transport.artifact_bytes===2553585&&d.transport.artifact_bytes<16*1048576&&d.transport.artifact_bytes>2*1048576);
 check("old-J3-child-bound-unchanged",oldBodies[C+"restore_j_three.py"].includes('archive.stat().st_size == descriptor["transport"]["artifact_bytes"] <= 2 * 1048576')&&prior.transport.artifact_bytes<=2*1048576);
 check("36-text-two-binary42-regular",Object.keys(d.text_pins).length===36&&Object.keys(d.binary_pins).length===2&&d.counts.compact_regular_files===42);
 check("18-saved-versus21-current-APIs",Object.keys(d.current_api_records).length===18&&reuse.current_api_snapshot_count===21&&funcs.validate_context_api.includes("len(expected) == 18")&&funcs.validate_current_metadata.includes("len(descriptors) == 7"));
 check("four-current-restoration-envelopes",reuse.current_restoration_envelope_count===4&&funcs.restoration_fields.includes('"current_restoration_envelope_count": 4'));
 check("child112-action-plan",d.current_restoration_records.original_j_three.fields.fresh_actions===112&&funcs.restoration_fields.includes('"planned_fresh_actions": 112'));
 check("child124-action-plan",d.current_restoration_records.original_i.fields.fresh_actions===124&&funcs.restoration_fields.includes('"planned_fresh_actions": 124'));
 check("child-four-action-plan",d.current_restoration_records.original_three.fields.fresh_actions===4&&funcs.restoration_fields.includes('"planned_fresh_actions": 4'));
 check("current109-plan",reuse.fresh_actions===1+4*27&&reuse.fresh_actions===109&&reuse.fresh_full_target_actions===108&&reuse.fresh_audit_only_actions===1);
 check("aggregate124-target-actions",12+3+reuse.fresh_actions===124&&d.counts.cumulative_target_actions_if_complete===124);
 check("no-definition-theorem-credit",reuse.definition_theorem_credit===0&&d.counts.definition_theorem_credit===0);
 check("partial-full-type-credit-zero",reuse.original_partial_full_type_acceptance===0&&d.counts.partial_full_type_acceptance_credit===0);
 check("no-raw335-hash-invented",funcs.validate_all.includes('previous.validate_all(')&&loadNoRaw335(funcs));
 function loadNoRaw335(f){return !/original335\]\[["']sha256/.test(f.validate_all+f.validate_original_context);}
 check("current84469-receipt-distinct",d.text_pins["accepted_input_origin_receipt.json"].bytes===84469&&d.accepted335.original_origin_receipt.bytes===79763);
 check("all-seven-caches-snapshotted",funcs.fixed_inputs.includes('"original_two", "original_one", "original_eight"')&&funcs.fixed_inputs.includes('folder.rglob("*")'));
 check("old-original-paths-retained",source.includes('ORIGINAL_OUT = Path("/home/runner/work/_temp/b-odd-gap-eleven-stage-isolated")'));
 check("live-loader-authenticates-historical-source",funcs.historical_helpers.includes('common.pinned(root, path, wanted)')&&funcs.historical_helpers.includes('common.historical_j_partial_context(root, policy)'));
 check("repaired-audit-only-target-delta",funcs.historical_helpers.includes('expected["audit_sha256"] = REPAIRED_AUDIT_SHA')&&funcs.historical_helpers.includes('same(policy["targets"][name], expected)'));
 check("saved-text-only-draft-status",manifest.status==="SOURCE_ONLY_DRAFT_UNEXECUTED"&&manifest.no_native_execution===true&&manifest.no_original_acquisition===true&&manifest.no_active_control_change===true);
 return {checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),functions:map.function_slices.map(x=>({name:x.name,signature:x.signature,pin:x.pin}))};
}
