function authenticateCore97ProofRepairSuccess(x,H) {
  const checks=[];
  const norm=v=>v===null||typeof v!=="object"?v:Array.isArray(v)?v.map(norm):Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])]));
  const equal=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
  const check=(name,pass,observed)=>checks.push({name,pass:!!pass,...(observed===undefined?{}:{observed})});
  const r=x.result,m=x.manifest,cfg=x.cfg,t=x.terminal,id=x.identity;
  const modules=m.subjects.map(s=>s.module),base="/home/runner/work/_temp/p196-remaining97-core-two-source-work";
  check("terminal exact run head attempt and success",t.run.id===id.run_id&&t.run.head_sha===id.head&&t.run.run_attempt===1&&t.run.status==="completed"&&t.run.conclusion==="success");
  check("one exact completed successful job",t.jobs.length===1&&t.jobs[0].id===id.job_id&&t.jobs[0].run_id===id.run_id&&t.jobs[0].status==="completed"&&t.jobs[0].conclusion==="success");
  check("hosted38 verification and complete retention succeeded",[3,4,5].every(n=>t.jobs[0].steps.find(s=>s.number===n)?.conclusion==="success"));
  check("one original request and one parser session",id.original_log_requests===1&&id.parser_invocations===1);
  check("one scan final result grouping and six unique materializations",x.parser.status==="COMPLETED"&&x.parser.session===1&&x.parser.scan_calls===1&&x.parser.final_result_calls===1&&x.parser.groups_calls===1&&x.parser.materialize_calls===6&&x.parser.materialization_states.every(s=>s.status==="COMPLETE"));
  check("exact activation candidate and source-stage identity",equal(r.activation,{commit:id.head,parent:x.activation.sole_parent,ready_only_inverse:true,run_attempt:1,run_id:String(id.run_id),stage:cfg.source_stage_commit,stage_tree:cfg.source_stage_tree,workflow_hash_only_inverse:true}));
  check("current original result schema and successful status",r.schema==="p196-remaining97-core-two-source-verification-result-v1"&&r.status==="REMAINING97_CORE_TWO_OFFICIAL_VERIFICATION_PASS");
  check("exactly two invoked successful current subjects",r.official_subjects===2&&r.native_invocations===2&&r.subjects.length===2&&equal(r.successful_subjects,modules.slice().sort())&&equal(r.verified_original_cohort,modules.slice().sort()));
  check("no old source proof or object-key recomputation",r.old_source_compiles===0&&r.old_proof_replays===0&&r.old_kernel_object_keys_recomputed===0);
  check("no original artifact acquisition canonical acceptance or ledger adoption",r.original_actions_artifact_downloads===0&&r.canonical_acceptance===false&&r.ledger_changed===false);
  check("frozen 2/45/47/4 scope and38 cases",m.scope.subjects===2&&m.scope.original_dependencies===45&&m.scope.total_modules===47&&m.scope.new_source_axiom_commands===4&&cfg.required_synthetic_tests===38&&equal(cfg.scope,m.scope));
  check("unchanged subject resource limits",m.limits.per_subject_wall_seconds===1200&&m.limits.per_subject_address_space_bytes===6442450944&&m.limits.per_subject_file_bytes===67108864&&m.limits.per_subject_log_bytes===33554432);
  check("bounded controller completion",Number.isFinite(r.controller_elapsed_seconds)&&r.controller_elapsed_seconds>0&&r.controller_elapsed_seconds<5400,r.controller_elapsed_seconds);
  check("six complete retained groups and no artifact-only originals",x.groups.groups.length===6&&x.groups.artifact_only.length===0&&x.outputs.length===6);
  check("two compressed transport decodes and no raw gzip decode",x.transport.status==="COMPLETE"&&x.transport.base64_decodes===2&&x.transport.raw_gzip_decodes===0&&x.compressed.length===2);
  const audits=[];
  for(let i=0;i<2;i++){
    const s=m.subjects[i],row=r.subjects[i],proc=row.execution,env=x.envelopes[i],compressed=x.compressed[i];
    check("exact source identity "+s.module,row.module===s.module&&row.source_git_blob===s.source.git_blob&&equal(row.source,s.source)&&equal(H.pin(x.sources[i]),s.source));
    check("exact previous failed or blocked status "+s.module,row.prior_status===s.prior_status&&s.prior_status===(i===0?"OFFICIAL_COMPILE_FAILED":"BLOCKED_BY_FAILED_SUBJECT"));
    check("correct source-change flag "+s.module,row.source_changed===(s.source.git_blob!==x.previous_sources[i].source.git_blob));
    check("compile and axiom status pass "+s.module,row.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"&&!("audit_error" in row)&&!("partial_object" in row));
    check("successful process return and termination "+s.module,proc.returncode===0&&proc.termination===null);
    const relative=s.module.replaceAll(".","/")+".lean";
    check("exact sole Lean source command "+s.module,equal(proc.command,[base+"/toolchain/lean-4.19.0-linux/bin/lean","-j1","-o",base+"/new-lib/"+relative.slice(0,-5)+".olean",relative]));
    check("process fixed limits and bounded elapsed "+s.module,proc.wall_limit_seconds===1200&&proc.address_space_limit_bytes===6442450944&&proc.elapsed_seconds>0&&proc.elapsed_seconds<1200);
    check("finite process cost records "+s.module,["elapsed_seconds","user_seconds","system_seconds","peak_rss_kib"].every(k=>Number.isFinite(proc[k])&&proc[k]>=0)&&proc.peak_rss_kib*1024<=6442450944,{elapsed_seconds:proc.elapsed_seconds,user_seconds:proc.user_seconds,system_seconds:proc.system_seconds,peak_rss_kib:proc.peak_rss_kib});
    const outputs=x.outputs.filter(o=>o.module===s.module);
    check("three retained kinds owned by subject "+s.module,equal(outputs.map(o=>o.kind),["stdout","stderr","original_object_envelope"]));
    for(const o of outputs){
      check("materialized complete text pin "+s.module+" "+o.kind,equal(H.pin(o.raw),o.pin));
      const descriptor=row.retained_log_copies.find(z=>z.kind===o.kind);
      check("exact original retained descriptor "+s.module+" "+o.kind,descriptor?.module===s.module&&descriptor?.log_emitted===true&&descriptor?.status==="EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE"&&equal(descriptor.whole,o.pin));
      if(o.kind!=="original_object_envelope")check("process complete log pin "+s.module+" "+o.kind,equal(o.pin,proc[o.kind]));
    }
    const stdout=outputs.find(o=>o.kind==="stdout").raw,stderr=outputs.find(o=>o.kind==="stderr").raw;
    check("empty original stderr "+s.module,stderr==="");
    const commands=[...x.sources[i].matchAll(/^#print axioms (.+)$/gm)].map(z=>z[1].trim()).map(n=>n.startsWith(s.namespace+".")?n:s.namespace+"."+n);
    check("exact full source audit selectors "+s.module,equal(commands,s.axiom_commands));
    const printed=[...stdout.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g)].map(z=>({declaration:z[1],axioms:z[2]===undefined?[]:z[2].split(",").map(v=>v.trim()).filter(Boolean)}));
    check("exact printed audit order and result equality "+s.module,equal(printed.map(z=>z.declaration),s.axiom_commands)&&equal(printed,row.axioms));
    check("allowed axioms and no failed diagnostic "+s.module,printed.every(z=>z.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a)))&&!stdout.includes("sorryAx")&&!/\.lean:\d+:\d+: error:/.test(stdout));
    audits.push(...printed);
    check("raw object identity reported and retained "+s.module,equal(row.object,row.retained_original_object)&&row.object.bytes>0&&row.object.bytes<=67108864&&/^[0-9a-f]{40}$/.test(row.object.git_blob)&&/^[0-9a-f]{64}$/.test(row.object.sha256));
    check("original envelope exact source process raw identity "+s.module,env.schema==="p196-cp114-original-official-object-v1"&&env.module===s.module&&equal(env.source,s.source)&&equal(env.execution,proc)&&equal(env.original_object,row.object));
    check("original envelope qualification preserved "+s.module,env.canonical_acceptance===false&&env.old_object_recompiled===false&&env.inherited_research_distribution_qualification_preserved===true);
    check("exact compressed transport identity "+s.module,env.encoding==="gzip+base64"&&env.compressed_bytes===compressed.compressed.bytes&&env.compressed_sha256===compressed.compressed.sha256&&equal(compressed.raw_object,row.object)&&compressed.module===s.module&&equal(compressed.source,s.source)&&compressed.base64===env.data);
    check("raw object reuse remains gated "+s.module,compressed.raw_decode_and_identity_verification==="MANDATORY_PENDING_BEFORE_INSTALL");
  }
  check("all four expected audit declarations",audits.length===4);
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
  check("same authenticated immutable distribution as prior observation",tc.observed_archive_sha256===x.prior_result.toolchain.observed_archive_sha256&&equal(tc.executable,x.prior_result.toolchain.executable));
  check("complete original failed history preserved",m.prior_core97_native_failure.run_id===52171389610&&m.prior_core97_native_failure.original_consumed===true&&m.prior_core97_native_failure.accepted_new_objects===0);
  const failures=checks.filter(c=>!c.pass);
  return {checks,checks_total:checks.length,checks_passed:checks.length-failures.length,failures,status:failures.length?"AUTHENTICATION_REVIEW_REQUIRED":"AUTHENTICATED_ORIGINAL_TWO_SOURCE_OFFICIAL_PASS",native_outcome:{invoked:2,passed:2,failed:0,blocked:0},printed_axioms:audits,accepted_source_results:r.subjects.map(s=>({module:s.module,source:s.source,execution:s.execution,printed_axioms:s.axioms,reported_raw_object:s.object,raw_decode_and_identity_verification:"MANDATORY_PENDING_BEFORE_INSTALL"})),raw_gzip_decodes:0,canonical_acceptance:false,ledger_adoption:false};
}
