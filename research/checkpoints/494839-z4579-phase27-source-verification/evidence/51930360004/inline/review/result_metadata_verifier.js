function authenticateNative218ResultMetadata(result, manifest, config, sourcePins) {
  const checks = [], rows = [];
  const stable = x => Array.isArray(x) ? "["+x.map(stable).join(",")+"]" :
    x && typeof x === "object" ? "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}" : JSON.stringify(x);
  const equal = (a,b) => stable(a) === stable(b);
  function check(id, ok) { checks.push({id,pass:!!ok}); if(!ok) throw Error("metadata check: "+id); }
  function pin(x, id, maximum) {
    check(id, !!x && Number.isSafeInteger(x.bytes) && x.bytes>=0 && x.bytes<=maximum &&
      /^[a-f0-9]{40}$/.test(x.git_blob) && /^[a-f0-9]{64}$/.test(x.sha256));
  }
  const prefix="/home/runner/work/_temp/p196-z4579-phase27-source-work";
  const expectedScope={subjects:218,original_dependencies:232,accepted191_dependencies:112,
    other_original_dependencies:120,total_modules:450,new_source_axiom_commands:424,
    old_source_compiles:0,old_proof_replays:0,old_object_keys_recomputed:0,
    diagnostic_object_adoption:0,ledger_adoption:false,canonical_acceptance:false};
  check("scope",equal(manifest.scope,expectedScope)&&equal(config.scope,expectedScope));
  check("configuration",config.ready===true&&config.required_synthetic_tests===37&&
    equal(config.restoration,sourcePins.restoration)&&equal(config.controller,sourcePins.controller));
  check("result identity",result.schema==="p196-z4579-phase27-source-verification-result-v1"&&
    result.status==="SUBJECT_FAILURES_PRESERVED"&&result.official_subjects===218);
  const act=result.activation;
  check("activation",act.commit==="0cb3e542951f624aca802c853393e52693504dbe"&&
    act.parent==="8910f0f3dca75ee1c881464e5f4e903938f8520f"&&act.run_id==="51930360004"&&
    act.run_attempt===1&&act.stage===config.source_stage_commit&&act.stage_tree===config.source_stage_tree&&
    act.ready_only_inverse===true&&act.workflow_hash_only_inverse===true);
  check("no old execution or adoption",result.old_source_compiles===0&&result.old_proof_replays===0&&
    result.old_kernel_object_keys_recomputed===0&&result.original_actions_artifact_downloads===0&&
    result.canonical_acceptance===false&&result.ledger_changed===false&&result.original_labeled_local_outcome==="UNKNOWN");
  const subjects=manifest.subjects, names=subjects.map(s=>s.module), subjectSet=new Set(names);
  check("subject counts and order",subjects.length===218&&subjectSet.size===218&&result.subjects.length===218&&
    equal(result.subjects.map(r=>r.module),names));
  check("graph count",Object.keys(manifest.imports).length===450);
  check("planned prints",subjects.reduce((n,s)=>n+s.axiom_commands.length,0)===424);
  const foundation=manifest.foundation_bundle.selected, originals=manifest.original_objects;
  const originalNames=[...foundation,...originals].map(x=>x.module), originalSet=new Set(originalNames);
  check("original partition",foundation.length===112&&originals.length===120&&originalSet.size===232&&
    originalNames.every(n=>!subjectSet.has(n)));
  check("reported restoration total",result.restored_original_count===232&&result.restored_prior_official_success_count===6);
  check("foundation selection exact",equal(result.foundation.selected,foundation)&&result.foundation.inspection.selected_object_files===112);
  check("foundation retained origin",result.foundation.retained_commit===manifest.foundation_bundle.retained_commit&&
    result.foundation.original_run_id===manifest.foundation_bundle.original_run_id&&
    result.foundation.archive_bytes===manifest.foundation_bundle.archive.zip_bytes&&
    result.foundation.archive_sha256===manifest.foundation_bundle.archive.zip_sha256&&
    result.foundation.inner.bytes===manifest.foundation_bundle.inner.bytes&&
    result.foundation.inner.sha256===manifest.foundation_bundle.inner.sha256);
  check("foundation unchanged qualifications",result.foundation.ledger_read_or_installed===false&&
    result.foundation.old_acceptance_reclassified===false&&result.foundation.old_source_compiles===0&&
    result.foundation.old_proof_replays===0&&result.foundation.old_kernel_object_keys_recomputed===0&&
    result.foundation.original_actions_artifact_downloads===0&&result.foundation.new_scoped_inner_streams===1&&
    result.foundation.inspection.unselected_payload_hashes_computed===0);
  const shared=result.shared_import_root;
  check("shared import totals",shared.original_imports===232&&shared.new_subject_destinations===218&&
    shared.links.length===450&&shared.original_payloads_modified===0&&shared.original_payloads_read===0&&
    shared.old_source_compiles===0&&shared.old_proof_replays===0&&shared.shared_root===prefix+"/import-lib");
  check("shared import module set",equal(shared.links.map(x=>x.module).sort(),[...originalNames,...names].sort()));
  for(const link of shared.links) {
    const rel=link.module.replaceAll(".","/")+".olean", old=originalSet.has(link.module);
    check("link:"+link.module,link.import_path===prefix+"/import-lib/"+rel&&
      link.resolved_path===prefix+(old?"/original-lib/":"/new-lib/")+rel&&
      link.kind===(old?"retained-original":"new-subject-output"));
  }
  const six=result.authenticated_six_official_originals, prior=result.authenticated_prior_official_originals;
  check("six original historical binding",six.status==="EXACT_SIX_OFFICIAL_ORIGINALS_AUTHENTICATED"&&
    equal(six.completed_metadata,manifest.completed_official_originals_pin)&&
    equal(six.current_result,manifest.completed_official_originals.result)&&
    equal(six.current_authentication,manifest.completed_official_originals.authentication)&&
    equal(six.custody,manifest.completed_official_originals.custody)&&equal(six.historical_four,prior)&&
    six.complete_original_zip_retained===false&&six.declared_zip_parts===20&&six.retained_zip_parts===6&&
    six.reader_conclusion==="cancelled");
  check("six historical no execution",six.new_compile_count===0&&six.proof_replay_count===0&&
    six.canonical_acceptance===false&&six.ledger_changed===false);
  check("prior four binding",prior.status==="EXACT_FOUR_OFFICIAL_ORIGINALS_AUTHENTICATED"&&
    equal(prior.current_result,manifest.prior_official.result)&&
    equal(prior.current_authentication,manifest.prior_official.authentication)&&
    prior.new_compile_count===0&&prior.proof_replay_count===0&&prior.canonical_acceptance===false&&prior.ledger_changed===false);
  const reuse=result.reused_official_originals;
  check("selected six",reuse.status==="SIX_SELECTED_OFFICIAL_ORIGINALS_AUTHENTICATED"&&
    equal(reuse.selected_modules,manifest.selected_official_modules)&&reuse.objects.length===6&&
    equal(reuse.objects.map(x=>x.module),manifest.selected_official_modules)&&
    reuse.new_compile_count===0&&reuse.proof_replay_count===0&&reuse.canonical_acceptance===false&&reuse.ledger_changed===false);
  for(const row of reuse.objects) {
    const expected=originals.find(x=>x.module===row.module);
    check("retained source/object/cost:"+row.module,!!expected&&equal(row.source,expected.source)&&
      equal(row.object,expected.object)&&equal(row.original_execution,expected.original_execution)&&
      equal(row.printed_axioms,expected.printed_axioms)&&row.recompiled===false&&row.proof_replayed===false);
  }
  const tc=result.toolchain;
  check("toolchain",tc.asset_id===config.toolchain.asset_id&&tc.bytes===config.toolchain.asset_bytes&&
    tc.url===config.toolchain.url&&tc.version==="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)\n"&&
    /^[a-f0-9]{64}$/.test(tc.observed_archive_sha256)&&
    tc.historical_research_dependencies_reauthenticated_as_compiled===false&&tc.version_process.returncode===0&&tc.decompression.returncode===0);
  const passed=new Set(), failed=[], blocked=[], allowed=new Set(["propext","Classical.choice","Quot.sound"]);
  let invocations=0, prints=0, objectBytes=0, inlineStd=0, inlineObjects=0, inlineCopies=0, artifactOnly=0;
  for(let i=0;i<subjects.length;i++) {
    const expected=subjects[i], row=result.subjects[i], id=row.module;
    check("source pin:"+id,row.source_git_blob===expected.source.git_blob);
    const unmet=manifest.imports[id].filter(x=>subjectSet.has(x)&&!passed.has(x)).sort();
    if(row.status==="BLOCKED_BY_FAILED_SUBJECT") {
      check("blocked exact prerequisites:"+id,unmet.length>0&&equal(row.unmet_dependencies,unmet)&&
        !Object.hasOwn(row,"execution")&&!Object.hasOwn(row,"object")&&!Object.hasOwn(row,"axioms")&&!Object.hasOwn(row,"retained_log_copies"));
      blocked.push(id); rows.push({module:id,status:row.status,source:expected.source,unmet_dependencies:unmet}); continue;
    }
    check("invoked eligible:"+id,unmet.length===0&&equal(row.source,expected.source)&&
      row.prior_status===expected.prior_status&&row.prior_status==="NOT_INVOKED"&&row.source_changed===false);
    const exec=row.execution, rel=id.replaceAll(".","/");
    check("exact command and limits:"+id,!!exec&&equal(exec.command,[
      prefix+"/toolchain/lean-4.19.0-linux/bin/lean","-j1","-o",prefix+"/new-lib/"+rel+".olean",rel+".lean"])&&
      exec.address_space_limit_bytes===6442450944&&exec.wall_limit_seconds===1200);
    check("finite original costs:"+id,["elapsed_seconds","peak_rss_kib","user_seconds","system_seconds"].every(k=>
      typeof exec[k]==="number"&&Number.isFinite(exec[k])&&exec[k]>=0));
    pin(exec.stdout,"stdout pin:"+id,33554432);pin(exec.stderr,"stderr pin:"+id,33554432);
    invocations++;
    if(row.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS") {
      check("success process:"+id,exec.returncode===0&&exec.termination===null);
      pin(row.object,"original object identity:"+id,67108864);
      check("original object identity retained:"+id,row.object.bytes>0&&equal(row.object,row.retained_original_object));
      check("axiom declaration identities:"+id,Array.isArray(row.axioms)&&equal(row.axioms.map(x=>x.declaration),expected.axiom_commands));
      check("axiom allowance:"+id,row.axioms.every(x=>Array.isArray(x.axioms)&&x.axioms.every(a=>allowed.has(a))));
      passed.add(id);prints+=row.axioms.length;objectBytes+=row.object.bytes;
    } else {
      check("failed process:"+id,row.status==="OFFICIAL_COMPILE_FAILED"&&(exec.returncode!==0||exec.termination!==null)&&!row.object);
      failed.push(id);
    }
    check("retained stdio descriptors:"+id,Array.isArray(row.retained_log_copies)&&
      equal(row.retained_log_copies.filter(x=>x.kind!=="original_object_envelope").map(x=>x.kind),["stdout","stderr"]));
    for(const copy of row.retained_log_copies) {
      check("retained ownership:"+id+":"+copy.kind,copy.module===id&&["stdout","stderr","original_object_envelope"].includes(copy.kind));
      if(copy.log_emitted===true) {
        pin(copy.whole,"inline whole:"+id+":"+copy.kind,copy.kind==="original_object_envelope"?8388608:2097152);
        check("inline description:"+id+":"+copy.kind,copy.status==="EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE"&&
          copy.schema==="p196-z4579-phase27-retained-text-parts-v1"&&copy.part_byte_limit===262144&&
          copy.parts===Math.max(1,Math.ceil(copy.whole.bytes/262144))&&copy.part_pins.length===copy.parts);
        check("stdio declared identity:"+id+":"+copy.kind,copy.kind==="original_object_envelope"||equal(copy.whole,exec[copy.kind]));
        inlineCopies++;if(copy.kind==="original_object_envelope")inlineObjects+=copy.whole.bytes;else inlineStd+=copy.whole.bytes;
      } else {
        check("artifact-only qualification:"+id+":"+copy.kind,copy.log_emitted===false&&
          copy.status==="COMPLETE_FILE_RETAINED_IN_ARTIFACT_ONLY"&&copy.kind==="original_object_envelope"&&
          Number.isSafeInteger(copy.bytes)&&copy.bytes>0&&copy.bytes<=100663296&&copy.log_byte_limit===8388608&&
          (Object.hasOwn(copy,"reason") ?
            copy.reason==="AGGREGATE_INLINE_COPY_LIMIT"&&copy.bytes<=copy.log_byte_limit&&
            copy.aggregate_bucket==="original_object_envelope"&&copy.aggregate_limit_bytes===2097152&&
            Number.isSafeInteger(copy.aggregate_emitted_bytes)&&copy.aggregate_emitted_bytes>=0&&
            copy.aggregate_emitted_bytes<=copy.aggregate_limit_bytes&&
            copy.bytes>copy.aggregate_limit_bytes-copy.aggregate_emitted_bytes :
            copy.bytes>copy.log_byte_limit));
        artifactOnly++;
      }
    }
    rows.push({module:id,status:row.status,source:expected.source,execution:exec,object_identity:row.object||null,
      axioms:row.axioms||null,original_object_payload:"NOT_AUTHENTICATED_BY_METADATA_COMPARISON"});
  }
  check("original outcome totals",passed.size===158&&failed.length===5&&blocked.length===55&&
    invocations===163&&result.native_invocations===163&&equal(result.successful_subjects,[...passed].sort()));
  check("verified original cohort",equal(result.verified_original_cohort,[...passed,...manifest.selected_official_modules].sort()));
  check("aggregate retained limits",equal(result.aggregate_inline_copy.limits_bytes,{stdio:4194304,original_object_envelope:2097152})&&
    equal(result.aggregate_inline_copy.emitted_bytes,{stdio:inlineStd,original_object_envelope:inlineObjects})&&
    inlineStd<=4194304&&inlineObjects<=2097152&&result.aggregate_inline_copy.complete_files_retained_in_artifact===true);
  return {schema:"p196-native218-original-result-metadata-comparison-v1",
    status:"PASS_REPORTED_OUTCOME_METADATA_PAYLOAD_CHECKS_SEPARATE",source_pins:sourcePins,
    checks,check_count:checks.length,failures:0,counts:{subjects:218,successes:passed.size,compile_failures:failed.length,
      blocked:blocked.length,invocations,observed_success_prints:prints,planned_prints:424,reported_success_object_bytes:objectBytes,
      inline_copies:inlineCopies,artifact_only_object_envelopes:artifactOnly,inline_stdio_bytes:inlineStd,inline_object_envelope_bytes:inlineObjects},
    subjects:rows,failed,blocked,qualification:"This comparison authenticates the original RESULT against the frozen metadata and exact controller contract. It does not decode retained parts, inflate gzip, install objects, rerun a compiler, or promote canonical acceptance. Object identities remain reported original identities until exact payload custody is separately verified.",
    execution:{original_log_requests:0,original_artifact_requests:0,payload_materializations:0,gzip_inflations:0,compiler_invocations:0}};
}