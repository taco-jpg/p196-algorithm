function authenticateCorrectedCore1(H, r, m, cfg, retained, originalBatches) {
const checks=[],stable=x=>Array.isArray(x)?"["+x.map(stable).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}":JSON.stringify(x),eq=(a,b)=>stable(a)===stable(b);
const check=(name,pass)=>{checks.push({name,pass});if(!pass)throw Error(name);};
const names=m.subjects.map(x=>x.module),originals=[...m.foundation_bundle.selected,...m.original_objects],originalNames=originals.map(x=>x.module);
check("manifest_scope",eq(m.scope,cfg.scope));check("result_schema_status",r.schema==="p196-code1-head-core-source-verification-result-v1"&&r.status==="CODE1_HEAD_CORE_OFFICIAL_VERIFICATION_PASS");
check("ordered_subjects",eq(r.subjects.map(x=>x.module),names));check("disjoint1_and55",names.length===1&&originalNames.length===55&&new Set(originalNames).size===55&&names.every(x=>!originalNames.includes(x)));
check("activation",r.activation.commit==="40a85cf778df8e2b006bc4da6daaa2fdae8797d1"&&r.activation.parent==="a37c8fe7a6657b06bdd379722bd83eeb3e1736e9"&&r.activation.run_id==="52094752183"&&r.activation.run_attempt===1);
check("activation_inverses",r.activation.ready_only_inverse===true&&r.activation.workflow_hash_only_inverse===true&&r.activation.stage===cfg.source_stage_commit&&r.activation.stage_tree===cfg.source_stage_tree);
for(const[k,v]of Object.entries({native_invocations:1,completed_process_records:1,official_subjects:1,current_source_first_invocations:1,observed_failure_repair_invocations:0,qualification_gap_reverifications:0,restored_original_count:55,restored_prior_official_success_count:0,old_source_compiles:0,old_proof_replays:0,old_kernel_object_keys_recomputed:0,accepted_original_recompiles:0,native195_raw_objects_adopted:0,original_actions_artifact_downloads:0,native_invocations_count_is_lower_bound:false,canonical_acceptance:false,ledger_changed:false}))check("result_"+k,r[k]===v);
check("success_names",eq([...r.successful_subjects].sort(),[...names].sort()));check("no_unfinished",Array.isArray(r.started_without_final_process_record)&&r.started_without_final_process_record.length===0);
const t=r.toolchain,et=cfg.toolchain;
check("official_asset",t.asset_id===et.asset_id&&t.bytes===et.asset_bytes&&t.url===et.url&&t.upstream_asset_digest===et.upstream_digest);
check("Lean419_version",t.version==="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)\n");
check("toolchain_pins",/^[a-f0-9]{64}$/.test(t.observed_archive_sha256)&&t.executable.sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&t.executable.git_blob==="1d71eb1937c09bbb698499dfa83dc5cdd5900c7d"&&t.executable.bytes===8880);
check("toolchain_processes",t.decompression.returncode===0&&t.decompression.termination===null&&t.version_process.returncode===0&&t.version_process.termination===null);
check("old_distribution_qualification",t.historical_research_dependencies_reauthenticated_as_compiled===false);
const f=r.foundation,mf=m.foundation_bundle;
check("foundation_archive",f.archive_bytes===mf.archive.zip_bytes&&f.archive_sha256===mf.archive.zip_sha256&&f.retained_commit===mf.retained_commit&&f.original_run_id===mf.original_run_id);
check("foundation_inner",f.inner.bytes===mf.inner.bytes&&f.inner.sha256===mf.inner.sha256);check("all50_foundations",eq(f.selected,mf.selected)&&f.selected.length===50);check("foundation_selected_inventory",f.inspection.selected_object_files===50&&f.inspection.all_regular_members===mf.cache_regular_members&&f.inspection.declared_regular_bytes===mf.cache_regular_bytes&&f.inspection.unselected_payload_hashes_computed===0);
for(const k of["old_source_compiles","old_proof_replays","old_kernel_object_keys_recomputed","original_actions_artifact_downloads"])check("foundation_zero_"+k,f[k]===0);
check("foundation_qualification",f.ledger_read_or_installed===false&&f.old_acceptance_reclassified===false&&f.decompression.returncode===0&&f.decompression.termination===null);
const shared=r.shared_import_root;
check("shared_counts",shared.original_imports===55&&shared.new_subject_destinations===1&&shared.links.length===56&&shared.original_payloads_modified===0&&shared.old_source_compiles===0&&shared.old_proof_replays===0);
check("shared_names",eq(shared.links.map(x=>x.module).sort(),Object.keys(m.imports).sort()));
for(const x of shared.links)check("shared_kind:"+x.module,x.kind===(names.includes(x.module)?"new-subject-output":"retained-original")&&x.import_path.endsWith(x.module.replaceAll(".","/")+".olean")&&x.resolved_path.endsWith(x.module.replaceAll(".","/")+".olean"));
const fw=r.qualified_forward_original,wf=m.qualified_forward_original,fr=m.original_objects.find(x=>x.module===wf.module);
check("Forward_qualification",fw.original_status===wf.original_status&&fw.official_acceptance===false&&fw.canonical_acceptance===false&&fw.ledger_adoption===false&&fw.raw_decode_and_identity_verification==="EXACT_BEFORE_INSTALL");
check("Forward_identity",eq(fw.source,fr.source)&&eq(fw.object,fr.object)&&eq(fw.envelope,wf.envelope)&&eq(fw.execution,wf.execution));

const recent=r.authenticated_recent_originals;
check("recent_selected2",eq([...recent.selected_modules].sort(),[...m.selected_recent_modules].sort())&&recent.objects.length===2&&recent.raw_verification_completed===true);
check("recent_batches",eq(recent.batch_counts,{native33:2}));
check("recent_no_replay",recent.new_compile_count===0&&recent.proof_replay_count===0&&recent.canonical_acceptance===false&&recent.ledger_changed===false&&recent.original_costs_unchanged===true&&recent.local_qualifications_preserved===true);
for(const x of recent.objects){const old=m.recent_originals.find(y=>y.module===x.module);check("recent_identity:"+x.module,!!old&&eq(x.source,old.source)&&eq(x.object,old.object)&&eq(x.transport,old.transport));const original=old.result?originalBatches[old.result.git_blob]?.subjects.find(y=>y.module===x.module):null;if(original)check("recent_saved_original:"+x.module,eq(original.source,old.source)&&eq(original.object,old.object)&&eq(original.execution,old.original_execution)&&eq(original.axioms,old.printed_axioms));check("recent_process:"+x.module,eq(x.original_execution,old.original_execution)&&eq(x.printed_axioms,old.printed_axioms)&&x.original_status===(Object.hasOwn(old,"original_status")?old.original_status:original?.status)&&x.original_source_changed===(Object.hasOwn(old,"source_changed")?old.source_changed:original?.source_changed));check("recent_raw:"+x.module,x.raw_verification_completed===true&&x.new_compile===false&&x.proof_replay===false);}
const n33=recent.native33_originals;
check("Native33_raw_selected2",n33.raw_installations===2&&n33.raw_verification_completed===true&&n33.complete_original_success_count===14&&n33.complete_original_failure_count===6&&n33.complete_original_blocked_count===13&&n33.new_compile_count===0&&n33.proof_replay_count===0&&n33.canonical_acceptance===false&&n33.ledger_adoption===false);
check("Native33_selected",eq([...n33.selected_modules].sort(),m.recent_originals.filter(x=>x.original_run_id===52068797408).map(x=>x.module).sort()));
check("no_selected_Std2",m.selected_std2_modules.length===0&&!Object.hasOwn(r,"authenticated_std2_original"));
const reuse=r.reused_official_originals;
check("prior_official_selection",eq(reuse.selected_modules,m.selected_official_modules)&&reuse.objects.length===0&&reuse.new_compile_count===0&&reuse.proof_replay_count===0&&reuse.canonical_acceptance===false&&reuse.ledger_changed===false);
for(const x of reuse.objects){const old=m.original_objects.find(y=>y.module===x.module);check("prior_official_identity:"+x.module,!!old&&eq(x.source,old.source)&&eq(x.object,old.object)&&x.recompiled===false&&x.proof_replayed===false&&x.original_execution.returncode===0);}
const hist=r.subject_history_authentication;
check("history_original",eq(hist.original_native33_result,m.subject_history.original_native33_result));check("history_subjects",eq(hist.prior_histories,m.subject_history.subjects));
check("history_counts",hist.planned_current_source_first_invocations===1&&hist.planned_observed_failure_repair_invocations===0&&hist.planned_qualification_gap_reverifications===0&&hist.accepted_original_recompiles===0&&hist.raw_objects_adopted_from_native195===0);
const parsed=[],compressed=[],byKey=new Map(retained.map(x=>[x.module+"\0"+x.kind,x])),allowed=new Set(["propext","Classical.choice","Quot.sound"]),available=new Set(originalNames);
check("3_complete_groups",retained.length===3&&byKey.size===3);let prints=0;
for(let i=0;i<m.subjects.length;i++){
const s=m.subjects[i],x=r.subjects[i],p=s.module+":",e=x.execution;
check(p+"source",eq(s.source,x.source)&&x.source_git_blob===s.source.git_blob);
check(p+"status_history",x.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"&&x.prior_status===s.prior_status&&x.verification_kind===s.verification_kind&&x.source_changed===(s.previous_source.git_blob!==s.source.git_blob));
check(p+"dependency_order",(m.imports[s.module]??[]).every(n=>n==="Std"||available.has(n)));
check(p+"complete_process",e.returncode===0&&e.termination===null&&Number.isFinite(e.elapsed_seconds)&&e.elapsed_seconds>=0&&e.elapsed_seconds<=1200&&Number.isFinite(e.peak_rss_kib)&&e.peak_rss_kib>0);
check(p+"limits_command",e.address_space_limit_bytes===6442450944&&e.wall_limit_seconds===1200&&e.command.length===5&&e.command[0].endsWith("/toolchain/lean-4.19.0-linux/bin/lean")&&e.command[1]==="-j1"&&e.command[2]==="-o"&&e.command[3].endsWith("/new-lib/"+s.module.replaceAll(".","/")+".olean")&&e.command[4]===s.module.replaceAll(".","/")+".lean");
const stdout=byKey.get(s.module+"\0stdout"),stderr=byKey.get(s.module+"\0stderr"),env=byKey.get(s.module+"\0original_object_envelope");
check(p+"output_pins",!!stdout&&!!stderr&&eq(stdout.pin,e.stdout)&&eq(stderr.pin,e.stderr)&&stderr.raw==="");
check(p+"no_failure",!/(?:sorryAx|(^|\n)[^\n]*error:)/.test(stdout.raw));
const actual=[...stdout.raw.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g)].map(z=>({declaration:z[1],axioms:z[2]===undefined?[]:z[2].split(",").map(y=>y.trim()).filter(Boolean)}));
check(p+"axiom_count",actual.length===s.axiom_commands.length);
for(let j=0;j<actual.length;j++){const a=actual[j],want=s.axiom_commands[j];check(p+"declaration_"+j,a.declaration===want||a.declaration.endsWith("."+want));check(p+"axioms_"+j,a.axioms.every(z=>allowed.has(z)));}
check(p+"original_audits",eq(actual,x.axioms));
const o=JSON.parse(env.raw);
check(p+"envelope_identity",o.schema==="p196-cp114-original-official-object-v1"&&o.encoding==="gzip+base64"&&o.module===s.module&&eq(o.source,s.source)&&eq(o.execution,e)&&eq(o.original_object,x.object)&&eq(x.retained_original_object,x.object));
check(p+"envelope_qualification",o.canonical_acceptance===false&&o.old_object_recompiled===false&&o.inherited_research_distribution_qualification_preserved===true);
check(p+"compressed_bound",typeof o.data==="string"&&o.data.length<=12*1024*1024&&/^[A-Za-z0-9+/]*={0,2}$/.test(o.data));
const bytes=H.decode(o.data),pin=H.pinBytes(bytes);
check(p+"compressed_identity",H.encode(bytes)===o.data&&pin.bytes===o.compressed_bytes&&pin.sha256===o.compressed_sha256);
check(p+"gzip_header",bytes.length>=18&&bytes[0]===31&&bytes[1]===139&&bytes[2]===8);
const n=bytes.length,declared=(bytes[n-4]+bytes[n-3]*256+bytes[n-2]*65536+bytes[n-1]*16777216)>>>0;
check(p+"declared_raw_bound",x.object.bytes>0&&x.object.bytes<=67108864&&declared===x.object.bytes);
compressed.push({module:s.module,pin,data:o.data,envelope:env.pin,raw:x.object});
parsed.push({module:s.module,source:s.source,prior_status:x.prior_status,verification_kind:x.verification_kind,source_changed:x.source_changed,original_execution:e,printed_axioms:actual,stdout:stdout.pin,stderr:stderr.pin,envelope:env.pin,compressed:pin,raw:x.object,raw_decode_completed_by_intake_owner:false});
prints+=actual.length;available.add(s.module);
}
check("all3prints",prints===3);check("all56nodes",available.size===56);
return{checks,count:checks.length,subjects:parsed,compressed,total_prints:prints};
}
