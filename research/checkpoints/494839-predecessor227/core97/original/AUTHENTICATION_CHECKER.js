function authenticateCore97FirstNativeFailure(x,H) {
  const checks=[];
  const norm=v=>v===null||typeof v!=="object"?v:Array.isArray(v)?v.map(norm):Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])]));
  const equal=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
  const check=(name,pass,observed)=>checks.push({name,pass:!!pass,...(observed===undefined?{}:{observed})});
  const r=x.result,m=x.manifest,cfg=x.cfg,t=x.terminal,id=x.identity;
  check("terminal run identity and failed conclusion",t.run.id===id.run_id&&t.run.head_sha===id.head&&t.run.run_attempt===1&&t.run.status==="completed"&&t.run.conclusion==="failure");
  check("one matching completed job",t.jobs.length===1&&t.jobs[0].id===id.job_id&&t.jobs[0].run_id===id.run_id&&t.jobs[0].status==="completed");
  check("hosted38 succeeded before verification failure",t.jobs[0].steps.find(s=>s.number===3)?.conclusion==="success"&&t.jobs[0].steps.find(s=>s.number===4)?.conclusion==="failure");
  check("original evidence retention succeeded",t.jobs[0].steps.find(s=>s.number===5)?.conclusion==="success");
  check("single original request and parser session",id.original_log_requests===1&&id.parser_invocations===1);
  check("single scan result grouping and two materializations",x.parser.session===1&&x.parser.scan_calls===1&&x.parser.final_result_calls===1&&x.parser.groups_calls===1&&x.parser.materialize_calls===2);
  check("activation ready candidate stage exact",equal(r.activation,{commit:id.head,parent:"16a8b2bfa5e8be4d5b9db7eb91806d799d0fd087",ready_only_inverse:true,run_attempt:1,run_id:String(id.run_id),stage:"66fe323ed1299072813e463b4cb549abd921e347",stage_tree:"bd75367475b314ecc73ed4e1b8a010a018623796",workflow_hash_only_inverse:true}));
  check("exact original result schema",r.schema==="p196-remaining97-core-two-source-verification-result-v1");
  check("failure preserved with exactly two subjects",r.status==="SUBJECT_FAILURES_PRESERVED"&&r.official_subjects===2&&r.subjects.length===2);
  check("one source invocation no accepted new subject",r.native_invocations===1&&equal(r.successful_subjects,[])&&equal(r.verified_original_cohort,[]));
  check("no old source proof or object-key recomputation",r.old_source_compiles===0&&r.old_proof_replays===0&&r.old_kernel_object_keys_recomputed===0);
  check("no original artifact acquisition or canonical ledger adoption",r.original_actions_artifact_downloads===0&&r.canonical_acceptance===false&&r.ledger_changed===false);
  check("frozen 2/45/47/4 and38 scope",m.scope.subjects===2&&m.scope.original_dependencies===45&&m.scope.total_modules===47&&m.scope.new_source_axiom_commands===4&&cfg.required_synthetic_tests===38&&equal(cfg.scope,m.scope));
  check("frozen resource limits",m.limits.per_subject_wall_seconds===1200&&m.limits.per_subject_address_space_bytes===6442450944&&m.limits.per_subject_file_bytes===67108864&&m.limits.per_subject_log_bytes===33554432);
  check("controller completed within its fixed wall bound",Number.isFinite(r.controller_elapsed_seconds)&&r.controller_elapsed_seconds>0&&r.controller_elapsed_seconds<5400,r.controller_elapsed_seconds);
  const f=r.subjects[0],blocked=r.subjects[1],proc=f.execution;
  for(let i=0;i<2;i++){
    const s=m.subjects[i],row=r.subjects[i];
    check("source identity "+s.module,row.module===s.module&&row.source_git_blob===s.source.git_blob&&equal(H.pin(x.sources[i]),s.source));
    check("original prior status "+s.module,row.prior_status===s.prior_status);
    const prints=[...x.sources[i].matchAll(/^#print axioms (.+)$/gm)].map(z=>z[1].trim());
    check("full source print count "+s.module,prints.length===s.axiom_commands.length);
  }
  check("Defs original compile failed",f.status==="OFFICIAL_COMPILE_FAILED"&&f.source_changed===false&&equal(f.source,m.subjects[0].source));
  check("failed process rc1 not wall or log terminated",proc.returncode===1&&proc.termination===null);
  const base="/home/runner/work/_temp/p196-remaining97-core-two-source-work";
  const relative=m.subjects[0].module.replaceAll(".","/")+".lean";
  check("one exact Lean -j1 source command",equal(proc.command,[base+"/toolchain/lean-4.19.0-linux/bin/lean","-j1","-o",base+"/new-lib/"+relative.slice(0,-5)+".olean",relative]));
  check("failed process limits and elapsed",proc.wall_limit_seconds===1200&&proc.address_space_limit_bytes===6442450944&&proc.elapsed_seconds>0&&proc.elapsed_seconds<1200);
  check("failed process cost values finite",["elapsed_seconds","user_seconds","system_seconds","peak_rss_kib"].every(k=>Number.isFinite(proc[k])&&proc[k]>=0),{elapsed_seconds:proc.elapsed_seconds,user_seconds:proc.user_seconds,system_seconds:proc.system_seconds,peak_rss_kib:proc.peak_rss_kib});
  check("Consumer blocked by only Defs",blocked.status==="BLOCKED_BY_FAILED_SUBJECT"&&equal(blocked.unmet_dependencies,[f.module]));
  check("blocked source never acquired process output or object",["execution","object","retained_original_object","axioms","retained_log_copies","partial_object"].every(k=>!(k in blocked)));
  check("failed source has no accepted or partial object",["object","retained_original_object","axioms","partial_object"].every(k=>!(k in f)));
  check("only two declared log groups no artifact-only original",x.groups.groups.length===2&&x.groups.artifact_only.length===0&&x.outputs.length===2);
  for(const o of x.outputs){
    check("materialized text identity "+o.kind,equal(H.pin(o.raw),o.pin)&&equal(o.pin,proc[o.kind])&&o.module===f.module);
    check("exact retained descriptor "+o.kind,equal(f.retained_log_copies.find(v=>v.kind===o.kind)?.whole,o.pin)&&f.retained_log_copies.find(v=>v.kind===o.kind)?.log_emitted===true);
  }
  const stdout=x.outputs.find(o=>o.kind==="stdout").raw,stderr=x.outputs.find(o=>o.kind==="stderr").raw;
  check("empty original stderr",stderr==="");
  const diagnostics=[...stdout.matchAll(/\.lean:(\d+):(\d+): error: ([^\n]+)/g)].map(z=>({line:Number(z[1]),column:Number(z[2]),message:z[3]}));
  check("nine line124 type mismatches retained",diagnostics.filter(d=>d.line===124&&d.message==="application type mismatch").length===9);
  check("two unchanged8M heartbeat diagnostics retained",diagnostics.filter(d=>d.message.includes("8000000")).length===2&&diagnostics.some(d=>d.line===126));
  const prints=[...stdout.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g)].map(z=>({declaration:z[1],axioms:z[2]===undefined?[]:z[2].split(",").map(s=>s.trim()).filter(Boolean)}));
  check("two printed failed-module diagnostics in original order",equal(prints.map(p=>p.declaration),m.subjects[0].axiom_commands));
  check("failed theorem sorryAx explicitly rejected",prints[1]?.axioms.includes("sorryAx")&&!r.successful_subjects.includes(f.module));
  const foundation=r.foundation,bundle=m.foundation_bundle;
  check("37 complete foundation records exact",foundation.selected.length===37&&equal(foundation.selected,bundle.selected));
  check("foundation archive origin unchanged",foundation.retained_commit===bundle.retained_commit&&foundation.original_run_id===bundle.original_run_id&&foundation.archive_bytes===bundle.archive.zip_bytes&&foundation.archive_sha256===bundle.archive.zip_sha256);
  check("foundation inner stream exact",foundation.inner.bytes===bundle.inner.bytes&&foundation.inner.sha256===bundle.inner.sha256);
  check("foundation scan counts exact",foundation.inspection.selected_object_files===37&&foundation.inspection.inner_members_seen===bundle.cache_regular_members&&foundation.inspection.all_regular_members===bundle.cache_regular_members&&foundation.inspection.declared_regular_bytes===bundle.cache_regular_bytes&&foundation.inspection.unselected_payload_hashes_computed===0);
  check("foundation decompression succeeded",foundation.decompression.returncode===0&&foundation.decompression.termination===null);
  check("foundation no proof replay reclassification or ledger access",foundation.old_source_compiles===0&&foundation.old_proof_replays===0&&foundation.old_kernel_object_keys_recomputed===0&&foundation.original_actions_artifact_downloads===0&&foundation.old_acceptance_reclassified===false&&foundation.ledger_read_or_installed===false&&foundation.new_scoped_inner_streams===1);
  for(const row of bundle.selected)check("foundation complete original row "+row.module,equal(foundation.selected.find(z=>z.module===row.module),row));
  check("restored counts 45/5/2/1/0",r.restored_original_count===45&&r.restored_recent_original_success_count===5&&r.restored_legacy_qualified_original_count===2&&r.restored_late_original_success_count===1&&r.restored_prior_official_success_count===0);
  const recent=r.recent_originals;
  check("exact five current recent originals",recent.selected_originals===5&&recent.objects.length===5&&equal(recent.objects.map(z=>z.module).sort(),m.current_recent_selection.current_modules.slice().sort()));
  check("all selected recent raw identities before installation",recent.status==="ALL_FIVE_SELECTED_ORIGINAL_RAW_IDENTITIES_EXACT_BEFORE_INSTALL"&&recent.raw_decode_and_identity_verification==="EXACT_BEFORE_INSTALL"&&recent.source_or_native_invocations===0);
  check("historical Local2 only metadata never installed",recent.historical_only_payloads_restored===false&&equal(recent.historical_only_modules,["P196.W20ScalarT240.Terminal22Selected16Live118ObstructionFinite","P196.W20ScalarT240.Terminal22Selected16Live118ObstructionActual"]));
  for(const row of recent.objects){
    const original=m.original_objects.find(z=>z.module===row.module);
    for(const k of ["source","object","transport"])check("current original "+k+" "+row.module,equal(row[k],original?.[k]));
    check("raw identity exact "+row.module,row.raw_decode_and_identity_verification==="EXACT_BEFORE_INSTALL");
  }
  const late=r.late_original,lateRow=m.original_objects.find(z=>z.module==="P196.W20ScalarT240.LatePrefixTransport");
  for(const k of ["module","source","object","transport"])check("Late retained "+k+" exact",equal(late[k],lateRow[k]));
  check("Late raw identity and unchanged historical qualification",late.raw_decode_and_identity_verification==="EXACT_BEFORE_INSTALL"&&late.inherited_forward_qualification==="QUALIFIED_LOCAL_DIAGNOSTIC_ONLY"&&late.old_source_compiles===0&&late.old_proof_replays===0);
  const of=r.official_forward_original;
  check("official Forward approved provenance exact",equal(of.binding,m.forward_official_provenance_binding)&&equal(of.independent_release,m.forward_official_provenance_review));
  check("official Forward raw verified and historical row retained",of.status==="OFFICIAL_PRODUCER_AND_IDENTICAL_RAW_OBJECT_VERIFIED_BEFORE_INSTALL"&&equal(of.historical_row,m.historical_forward_original_row)&&of.original.raw_decode_and_identity_verification==="EXACT_BEFORE_INSTALL"&&of.automatic_downstream_adoption===false&&of.canonical_acceptance===false&&of.ledger_adoption===false);
  check("two legacy qualified originals only",r.legacy_qualified_originals.length===2);
  for(const row of r.legacy_qualified_originals){
    check("legacy complete unchanged row "+row.module,equal(row.basis_record,m.original_objects.find(z=>z.module===row.module)));
    check("legacy raw exact without qualification upgrade "+row.module,row.raw_decode_and_identity_verification==="EXACT_BEFORE_INSTALL"&&row.qualification_changed===false&&row.official_producer_inferred===false);
  }
  const shared=r.shared_import_root,allOriginals=[...bundle.selected,...m.original_objects].map(z=>z.module);
  check("shared import root exact45 plus2 targets",shared.original_imports===45&&shared.new_subject_destinations===2&&shared.links.length===47&&new Set(shared.links.map(z=>z.module)).size===47);
  check("shared root does not recompile mutate or reread object payloads",shared.old_source_compiles===0&&shared.old_proof_replays===0&&shared.original_payloads_modified===0&&shared.original_payloads_read===0);
  for(const row of shared.links){
    const path=row.module.replaceAll(".","/")+".olean",old=allOriginals.includes(row.module);
    check("exact import link "+row.module,row.import_path===base+"/import-lib/"+path&&row.resolved_path===base+(old?"/original-lib/":"/new-lib/")+path&&row.kind===(old?"retained-original":"new-subject-output")&&(old||m.subjects.some(z=>z.module===row.module)));
  }
  const tc=r.toolchain;
  check("official immutable Lean4.19 asset identity",tc.asset_id===cfg.toolchain.asset_id&&tc.bytes===cfg.toolchain.asset_bytes&&tc.url===cfg.toolchain.url&&tc.authentication==="official GitHub immutable asset ID and HTTPS release transport");
  check("observed official distribution hash retained",/^[0-9a-f]{64}$/.test(tc.observed_archive_sha256)&&tc.upstream_asset_digest===null,tc.observed_archive_sha256);
  check("official compiler version exact4.19",tc.version==="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)\n"&&tc.version_process.returncode===0&&tc.version_process.termination===null);
  check("retained compiler executable and version stdout pins",tc.executable.bytes===8880&&tc.executable.git_blob==="1d71eb1937c09bbb698499dfa83dc5cdd5900c7d"&&tc.executable.sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&equal(H.pin(tc.version),tc.version_process.stdout));
  check("toolchain decompression and unpack within bound",tc.decompression.returncode===0&&tc.decompression.termination===null&&tc.unpacked_members===5066&&tc.unpacked_bytes===1672908404&&tc.unpacked_bytes<=4294967296);
  check("historical dependencies not reclassified by toolchain",tc.historical_research_dependencies_reauthenticated_as_compiled===false);
  check("empty old official selection preserved",equal(r.reused_official_originals.objects,[])&&equal(r.reused_official_originals.selected_modules,[])&&r.reused_official_originals.new_compile_count===0&&r.reused_official_originals.proof_replay_count===0);
  const failures=checks.filter(c=>!c.pass);
  return {checks,checks_total:checks.length,checks_passed:checks.length-failures.length,failures,diagnostics,printed_diagnostics:prints,status:failures.length?"AUTHENTICATION_REVIEW_REQUIRED":"AUTHENTICATED_ORIGINAL_DEFS_FAILURE_AND_BLOCKED_CONSUMER",native_outcome:{invoked:1,failed:1,blocked:1,accepted:0},accepted_new_objects:[],failed_sorryAx_output_accepted:false};
}
