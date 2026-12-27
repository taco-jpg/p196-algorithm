function verifyNative33Evidence(c) {
  const {H,m,r,cfg,retained}=c, checks=[], successes=[], rejected=[], blocked=[];
  const stable=x=>Array.isArray(x)?"["+x.map(stable).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}":JSON.stringify(x);
  const same=(a,b)=>stable(a)===stable(b);
  function check(name,pass){checks.push({name,pass:!!pass});}
  const pinSame=(a,b)=>a&&b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
  const expectedSubjects=new Map(m.subjects.map(x=>[x.module,x]));
  const originalRows=[...m.foundation_bundle.selected,...m.original_objects];
  const originalNames=new Set(originalRows.map(x=>x.module)), passed=new Set();
  check("result schema",r.schema==="p196-through36-light-source-verification-result-v1");
  check("original mixed outcome",r.status==="SUBJECT_FAILURES_PRESERVED"&&r.official_subjects===33&&r.subjects.length===33);
  check("actual activation",r.activation.commit==="5e47c88bb257f674b3becfb95bb35d7cdc84fb28"&&r.activation.parent==="d41dd68ec882f2e6cdb0ee3c4d1ca0c86f63ffd0"&&r.activation.run_id==="52068797408"&&r.activation.run_attempt===1);
  check("stage and two inverses",r.activation.stage==="ec796e3730b9d36db602a30f1ce23047749259ce"&&r.activation.stage_tree==="7b9672fd788ca0f6338ffafd283047703c9c7891"&&r.activation.ready_only_inverse===true&&r.activation.workflow_hash_only_inverse===true);
  check("exact source scope",m.subjects.length===33&&m.subjects.reduce((n,x)=>n+x.axiom_commands.length,0)===200&&originalNames.size===153);
  for(const key of ["accepted_original_recompiles","native195_raw_objects_adopted","old_source_compiles","old_proof_replays","old_kernel_object_keys_recomputed","original_actions_artifact_downloads"])check("zero "+key,r[key]===0);
  check("no canonical or ledger promotion",r.canonical_acceptance===false&&r.ledger_changed===false);
  check("complete final process accounting",r.native_invocations===20&&r.completed_process_records===20&&r.current_source_first_invocations===17&&r.qualification_gap_reverifications===3&&r.native_invocations_count_is_lower_bound===false&&same(r.started_without_final_process_record,[]));
  const tc=r.toolchain;
  check("official toolchain asset",tc.asset_id===cfg.toolchain.asset_id&&tc.bytes===cfg.toolchain.asset_bytes&&tc.url===cfg.toolchain.url&&tc.upstream_asset_digest===cfg.toolchain.upstream_digest);
  check("exact observed compiler version",tc.version==="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)\n");
  check("version process",tc.version_process.returncode===0&&tc.version_process.termination===null&&pinSame(H.pin(tc.version),tc.version_process.stdout));
  check("toolchain extraction",tc.decompression.returncode===0&&tc.decompression.termination===null&&tc.unpacked_members===5066&&tc.unpacked_bytes===1672908404);
  check("archive and compiler recorded",/^[a-f0-9]{64}$/.test(tc.observed_archive_sha256)&&tc.executable.git_blob==="1d71eb1937c09bbb698499dfa83dc5cdd5900c7d"&&tc.historical_research_dependencies_reauthenticated_as_compiled===false);
  const f=r.foundation,b=m.foundation_bundle;
  check("foundation archive",f.archive_bytes===b.archive.zip_bytes&&f.archive_sha256===b.archive.zip_sha256&&f.retained_commit===b.retained_commit&&f.original_run_id===b.original_run_id);
  check("foundation inner stream",f.inner.bytes===b.inner.bytes&&f.inner.sha256===b.inner.sha256&&f.new_scoped_inner_streams===1);
  check("foundation decompression",f.decompression.returncode===0&&f.decompression.termination===null);
  check("104 foundation identities",f.selected.length===104&&new Set(f.selected.map(x=>x.module)).size===104&&f.inspection.selected_object_files===104);
  const foundationMap=new Map(b.selected.map(x=>[x.module,x]));
  for(const row of f.selected)check("foundation "+row.module,same(row,foundationMap.get(row.module)));
  for(const key of ["old_source_compiles","old_proof_replays","old_kernel_object_keys_recomputed","original_actions_artifact_downloads"])check("foundation zero "+key,f[key]===0);
  check("foundation qualification unchanged",f.old_acceptance_reclassified===false&&f.ledger_read_or_installed===false);
  check("153 complete restored originals",r.restored_original_count===153&&r.restored_prior_official_success_count===2);
  check("shared import graph counts",r.shared_import_root.original_imports===153&&r.shared_import_root.new_subject_destinations===33&&r.shared_import_root.links.length===186&&new Set(r.shared_import_root.links.map(x=>x.module)).size===186);
  for(const link of r.shared_import_root.links)check("import link "+link.module,(originalNames.has(link.module)||expectedSubjects.has(link.module))&&link.import_path.endsWith("/"+link.module.replaceAll(".","/")+".olean")&&link.resolved_path.endsWith("/"+link.module.replaceAll(".","/")+".olean"));
  const recent=r.authenticated_recent_originals, recentMap=new Map(m.recent_originals.map(x=>[x.module,x]));
  check("ten restored recent originals",recent.objects.length===10&&same(recent.selected_modules,m.selected_recent_modules)&&recent.raw_verification_completed===true&&recent.new_compile_count===0&&recent.proof_replay_count===0&&recent.original_costs_unchanged===true&&recent.local_qualifications_preserved===true);
  for(const row of recent.objects){
    const old=recentMap.get(row.module);
    check("recent source/object "+row.module,!!old&&pinSame(row.source,old.source)&&pinSame(row.object,old.object)&&same(row.original_execution,old.original_execution)&&same(row.printed_axioms,old.printed_axioms)&&row.qualification===old.qualification);
    check("recent exact raw restore "+row.module,row.raw_verification_completed===true&&row.new_compile===false&&row.proof_replay===false);
  }
  const sd=r.authenticated_std2_original, sr=m.original_objects.find(x=>x.module===m.selected_std2_modules[0]);
  check("Std2 selected original",same(sd.selected_modules,m.selected_std2_modules)&&pinSame(sd.original_source,sr.source)&&pinSame(sd.original_object,sr.object)&&sd.original_run_id===m.prior_std2_verification.run_id&&sd.original_job_id===m.prior_std2_verification.job_id);
  check("Std2 raw install",sd.raw_decode_completed===true&&sd.raw_object_installed===true&&sd.new_compile===false&&sd.proof_replay===false&&sd.canonical_acceptance===false);
  const forward=r.qualified_forward_original, fr=m.original_objects.find(x=>x.module==="P196.W20ScalarT240.ActualPrefixForward");
  check("Forward exact retained qualification",same(forward.basis_record,fr)&&forward.original_status==="QUALIFIED_LOCAL_DIAGNOSTIC_ONLY"&&forward.official_acceptance===false&&forward.canonical_acceptance===false&&forward.ledger_adoption===false);
  check("Forward exact raw identity gate",forward.raw_decode_and_identity_verification==="EXACT_BEFORE_INSTALL"&&forward.old_source_compiles===0&&forward.old_proof_replays===0);
  const official=r.reused_official_originals, originalMap=new Map(m.original_objects.map(x=>[x.module,x]));
  check("two selected historical originals",same(official.selected_modules,m.selected_official_modules)&&official.objects.length===2&&official.historical_originals_authenticated===4&&official.new_compile_count===0&&official.proof_replay_count===0);
  for(const row of official.objects){const old=originalMap.get(row.module);check("selected official "+row.module,!!old&&pinSame(row.source,old.source)&&pinSame(row.object,old.object)&&row.recompiled===false&&row.proof_replayed===false);}
  check("exact three-gap history",r.subject_history_authentication.prior_histories.length===33&&r.subject_history_authentication.planned_current_source_first_invocations===30&&r.subject_history_authentication.planned_qualification_gap_reverifications===3&&r.subject_history_authentication.raw_objects_adopted_from_native195===0);
  const historyMap=new Map(r.subject_history_authentication.prior_histories.map(x=>[x.module,x]));
  const allowed=new Set(["propext","Classical.choice","Quot.sound"]);
  let completed=0,prints=0;
  for(let i=0;i<m.subjects.length;i++){
    const expected=m.subjects[i],row=r.subjects[i],name=expected.module;
    check("ordered source "+i,row.module===name&&row.source_git_blob===expected.source.git_blob&&row.prior_status===expected.prior_status);
    const history=historyMap.get(name);
    check("historical source "+name,!!history&&pinSame(history.current_source,expected.source)&&history.prior_status===expected.prior_status&&history.verification_kind===expected.verification_kind&&same(history.original_native195_record,expected.original_native195_record));
    const unmet=m.imports[name].filter(x=>expectedSubjects.has(x)&&!passed.has(x)).sort();
    if(row.status==="BLOCKED_BY_FAILED_SUBJECT"){
      check("blocked dependency and no invocation "+name,same(row.unmet_dependencies,unmet)&&unmet.length>0&&!row.execution&&!row.object);
      blocked.push(row);continue;
    }
    completed++;
    check("invoked only after dependencies "+name,unmet.length===0&&pinSame(row.source,expected.source)&&row.verification_kind===expected.verification_kind);
    const process=row.execution,stdout=retained(name,"stdout"),stderr=retained(name,"stderr");
    check("original output pins "+name,!!stdout&&!!stderr&&pinSame(stdout.pin,process.stdout)&&pinSame(stderr.pin,process.stderr));
    check("fixed process limits "+name,process.wall_limit_seconds===1200&&process.address_space_limit_bytes===6442450944&&Number.isFinite(process.elapsed_seconds)&&process.elapsed_seconds>=0&&process.elapsed_seconds<=1200);
    check("one exact source command "+name,process.command.length===5&&process.command[1]==="-j1"&&process.command[2]==="-o"&&process.command[3].endsWith("/new-lib/"+name.replaceAll(".","/")+".olean")&&process.command[4]===name.replaceAll(".","/")+".lean");
    const parsed=[...stdout.raw.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gm)].map(x=>({declaration:x[1],axioms:x[2]===undefined?[]:x[2].split(",").map(y=>y.trim()).filter(Boolean)}));
    if(row.status==="OFFICIAL_COMPILE_FAILED"){
      check("failed outputs never adopted "+name,(process.returncode!==0||process.termination!==null)&&!row.object&&!retained(name,"original_object_envelope"));
      rejected.push({module:name,source:row.source,original_status:row.status,execution:process,stdout:stdout.pin,stderr:stderr.pin,rejected_printed_axioms:parsed});continue;
    }
    check("exact success status "+name,row.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"&&process.returncode===0&&process.termination===null);
    check("complete exact axiom output "+name,same(parsed,row.axioms)&&parsed.length===expected.axiom_commands.length&&parsed.every((x,n)=>(x.declaration===expected.axiom_commands[n]||x.declaration.endsWith("."+expected.axiom_commands[n]))&&x.axioms.every(a=>allowed.has(a))));
    check("no error or sorry in passing stdout "+name,!/sorryAx|(?:^|\n).*?: error:/.test(stdout.raw));
    const saved=retained(name,"original_object_envelope"),envelope=JSON.parse(saved.raw);
    check("original envelope API "+name,envelope.schema==="p196-cp114-original-official-object-v1"&&envelope.encoding==="gzip+base64"&&envelope.module===name&&envelope.old_object_recompiled===false&&envelope.canonical_acceptance===false&&envelope.inherited_research_distribution_qualification_preserved===true);
    check("envelope source process and raw pin "+name,pinSame(envelope.source,expected.source)&&pinSame(envelope.original_object,row.object)&&pinSame(row.object,row.retained_original_object)&&same(envelope.execution,process));
    check("bounded envelope and raw object "+name,saved.pin.bytes<=8388608&&row.object.bytes>0&&row.object.bytes<=67108864&&typeof envelope.data==="string"&&envelope.data.length===4*Math.ceil(envelope.compressed_bytes/3)&&/^[A-Za-z0-9+/]*={0,2}$/.test(envelope.data));
    const compressedBytes=H.decode(envelope.data),compressed=H.pinBytes(compressedBytes);
    check("compressed original identity "+name,compressed.bytes===envelope.compressed_bytes&&compressed.sha256===envelope.compressed_sha256&&H.encode(compressedBytes)===envelope.data&&compressedBytes[0]===31&&compressedBytes[1]===139&&compressedBytes[2]===8);
    passed.add(name);prints+=parsed.length;
    successes.push({module:name,source:row.source,original_status:row.status,prior_status:row.prior_status,verification_kind:row.verification_kind,source_changed:row.source_changed,original_execution:process,printed_axioms:parsed,stdout:stdout.pin,stderr:stderr.pin,raw_object:row.object,envelope:saved.pin,compressed,original_result:c.result_pin,raw_identity_verification:"REQUIRED_BEFORE_INSTALLATION_NOT_RUN_IN_THIS_INTAKE",installed:false,canonical_acceptance:false,ledger_adoption:false});
  }
  check("complete original split",successes.length===14&&rejected.length===6&&blocked.length===13&&completed===20&&prints===15);
  check("exact success set",same([...passed].sort(),r.successful_subjects)&&same([...new Set([...passed,...m.selected_official_modules])].sort(),r.verified_original_cohort));
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-through36-light-original-evidence-authentication-v1",status:failed.length?"REJECTED_CHECKS_PRESERVED":"ORIGINAL_COMPILE_AXIOM_GLOBAL_AND_COMPRESSED_TRANSPORT_RECORDS_AUTHENTICATED_RAW_INSTALLATION_PENDING",run_id:52068797408,run_attempt:1,job_id:160998588408,head:r.activation.commit,result:c.result_pin,restoration:c.restoration_pin,controller:c.controller_pin,original_log:c.log_pin,original_log_transport:c.log_transport_pin,checks,summary:{checks:checks.length,passed:checks.length-failed.length,failed:failed.length,successful_sources:successes.length,failed_sources:rejected.length,blocked_sources:blocked.length,completed_invocations:completed,accepted_prints:prints},successes,rejected,blocked,original_toolchain:r.toolchain,original_foundation:r.foundation,original_dependency_authentication:{recent:r.authenticated_recent_originals,std2:r.authenticated_std2_original,qualified_forward:r.qualified_forward_original,selected_official:r.reused_official_originals,subject_history:r.subject_history_authentication,shared_import_root:r.shared_import_root},qualification_notes:["The nested forest7_originals record is the unchanged pre-install authentication snapshot: its raw_installations=0 and raw_verification_completed=false are preserved. The actual restoration evidence is all ten per-object raw_verification_completed=true flags, including the four Forest7 objects, plus the exact153 restored count; the reviewed controller sets each flag only after decode_object and copy_original succeed.","Qualified ActualPrefixForward remains QUALIFIED_LOCAL_DIAGNOSTIC_ONLY. The official current toolchain does not reclassify inherited research dependencies.","All14 new compressed transports are authenticated to their original source/process/raw-object pins. Raw gzip decompression and installation are pending and mandatory before future reuse.","The three old Native195 qualification-gap histories remain unchanged. Their new current Native33 process records have complete current global receipts; no older raw object was adopted."],raw_gzip_decompressions:0,new_compiler_invocations_in_this_authentication:0,original_job_log_requests:1,artifact_requests:0,canonical_acceptance:false,ledger_changed:false};
}