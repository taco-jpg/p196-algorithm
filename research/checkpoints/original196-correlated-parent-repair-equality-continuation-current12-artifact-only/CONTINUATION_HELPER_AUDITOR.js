(function auditWeightedContinuation(input, hash) {
  const rows = [];
  const norm = x => Array.isArray(x) ? x.map(norm) : x && typeof x === "object"
    ? Object.fromEntries(Object.keys(x).sort().map(k => [k, norm(x[k])])) : x;
  const same = (a,b) => JSON.stringify(norm(a)) === JSON.stringify(norm(b));
  const check = (label, ok) => rows.push({label, pass:ok===true});
  const eq = (label,a,b) => check(label,same(a,b));
  const p=input.policy, v=input.values, old=v.original_source_catalog,
    original=v.original_manifest, providers=v.original_provider_catalog,
    s=v.terminal_summary, tm=v.terminal_metadata, a=v.original_admission_custody,
    ad=v.adoption, frames=v.frame_index, r=v.original_entered_parent_receipt,
    cat=input.catalog, delta=v.selected_parent_delta;
  const oldRun="53160735309", oldJob=164620486901, oldHead="e218b90ab69c51bb6c71b3feb2716908f6959c33";
  for(const [name,id] of Object.entries(p.pins))
    eq("complete original text identity "+name,hash(input.texts[name]),id);
  check("fourteen mandatory original texts",Object.keys(p.pins).length===14);
  eq("current catalog full identity",hash(input.catalogText),p.current_source_catalog);
  eq("policy embedded exactly",JSON.parse(input.helper.match(/expected_policy = json.loads\(r'''([\s\S]*?)'''\)/)[1]),p);
  eq("current source order",cat.sources.map(t=>t.source_identity.git_blob),[
    "d27f9d79fb4526557efda01c6de45736e71461f2","4574ec3d8d3a86efc5210b19c3714c761f57d780"]);
  eq("original source order",old.sources.map(t=>t.source_identity.git_blob),[
    "358afe43829f10bb0a64179c2eb3875e44a39f61","4574ec3d8d3a86efc5210b19c3714c761f57d780"]);
  for(const [key,expected] of Object.entries({
    current_context_count:12,current_donor_count:0,current_required_count:12,current_unused_count:0,
    continued_target_indices:[2],fresh_target_indices:[1],maximum_continuation_claims_per_source:1,
    maximum_total_compiler_entries_per_source:1,recursive_continuation:false,old_run_retry:false,
    old_global_file_overwrites:0
  }))eq("current policy "+key,p[key],expected);
  eq("original frozen status",original.status,"ROOT_FROZEN_FOR_ONE_EXECUTION");
  for(const [k,pin] of [["controller_identity","original_controller"],["source_catalog","original_source_catalog"],["provider_catalog","original_provider_catalog"]])
    eq("original manifest "+k,original[k],p.pins[pin]);
  eq("same literal current provider catalog",p.current_copy_base,p.pins.original_provider_catalog);
  eq("twelve original pairs",providers.accepted_pairs.length,12);
  for(const k of ["compiled_proof_providers","donors","native_inline_providers"])eq("zero additional provider category "+k,providers[k],[]);
  eq("copied provider count",providers.count,12);
  eq("original manifest provider count",original.provider_policy.count,12);
  for(let i=0;i<2;i++) {
    const x=old.sources[i], y=cat.sources[i];
    eq("original full source "+i,hash(x.full_source_utf8),x.source_identity);
    eq("current full source "+i,hash(y.full_source_utf8),y.source_identity);
    for(const k of ["module","imports","exact_ordered_audit_names","exact_ordered_imported_audit_names","verification_scope","proof_claim"])
      eq("literal source interface "+i+"/"+k,x[k],y[k]);
  }
  eq("unchanged child source",old.sources[1].full_source_utf8,cat.sources[1].full_source_utf8);
  eq("exact parent delta before identity",delta.original,old.sources[0].source_identity);
  eq("exact parent delta selected identity",delta.selected,cat.sources[0].source_identity);
  eq("one unique before span",old.sources[0].full_source_utf8.split(delta.before).length-1,1);
  eq("one unique after span",cat.sources[0].full_source_utf8.split(delta.after).length-1,1);
  eq("exact parent forward delta",old.sources[0].full_source_utf8.replace(delta.before,delta.after),cat.sources[0].full_source_utf8);
  eq("exact parent inverse delta",cat.sources[0].full_source_utf8.replace(delta.after,delta.before),old.sources[0].full_source_utf8);
  const parent=cat.sources[0], contract=p.source_contracts[0];
  const plan=[{kind:"PLANNED_EARLIER_FRESH_TARGET",module:parent.module,source:parent.source_identity,
    target_index:1,ordered_audits:parent.exact_ordered_audit_names,verification_scope:parent.verification_scope,
    required_status:"REQUIRE_FULL_PASS",object_resolution:"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"}];
  eq("same-run fresh plan in contract",contract.current_dependency_plan,plan);
  eq("same-run fresh plan in overlay",p.selected_parent_overlay.current_dependency_plan,plan);
  eq("no copied-parent assumption",p.selected_parent_overlay.copied_parent_assumption,false);
  check("no planned parent object exists in descriptor",!("object" in plan[0]));
  check("neither selected subject is a copied provider",cat.sources.every(t=>!providers.accepted_pairs.some(z=>z.module===t.module)));
  const oc=input.texts.original_controller;
  for(const [name,span] of Object.entries(p.original_entry_invariant_functions)) {
    const b=oc.slice(span.start_utf8,span.end_utf8);
    eq("complete original control span "+name,hash(b),span.identity);
    check("definition begins named span "+name,b.startsWith("def "+name+"("));
  }
  for(const str of ["        check_target(index, target, lean, checker, env)\n","        run_cohort(lean, checker, env)\n","        await_root_bindings()\n"])
    eq("unique original call "+str.trim(),oc.split(str).length-1,1);
  for(const k of ["run","jobs","artifacts"])
    eq("complete terminal response "+k,JSON.parse(tm[k].response.structuredContent.content),tm[k].data);
  eq("terminal run id type",typeof tm.run.data.id,"number");
  eq("terminal run identity",tm.run.data.id,Number(oldRun));
  eq("terminal job",tm.jobs.data.jobs[0].id,oldJob);
  eq("terminal head",tm.run.data.head_sha,oldHead);
  eq("one terminal job",tm.jobs.data.jobs.length,1);
  eq("terminal conclusion",tm.run.data.conclusion,"failure");
  eq("six terminal artifacts",tm.artifacts.data.artifacts.length,6);
  eq("original admission numeric custody run",a.run,Number(oldRun));
  eq("original custody numeric run type",typeof a.run,"number");
  const owner=JSON.parse(a.readback.structuredContent.content);
  eq("complete owner body",owner.body,a.body);
  eq("original owner id",owner.id,p.original_owner_anchor);
  eq("actual owner update success",a.original_update.isError,false);
  eq("actual owner update result",a.original_update.structuredContent,{id:p.original_owner_anchor});
  eq("both original create custody identities",a.creation_custodies,[p.pins.original_parent_custody,p.pins.original_child_custody]);
  const admission=a.admission, begin=p.original_admission_begin,end=p.original_admission_end;
  eq("original seven admission keys",Object.keys(admission).sort(),["schema","repository","run_id","run_attempt","head","manifest","entries"].sort());
  eq("original admission string run type",typeof admission.run_id,"string");
  eq("original admission run",admission.run_id,oldRun);
  eq("original admission manifest",admission.manifest,p.pins.original_manifest);
  check("raw admission single owner occurrence",owner.body.split(a.raw_admission).length-1===1);
  check("raw admission exact delimiters",a.raw_admission.startsWith(begin+"\n")&&a.raw_admission.endsWith("\n"+end));
  eq("raw admission complete parsed equality",JSON.parse(a.raw_admission.slice(begin.length,-end.length)),admission);
  eq("original status partition",s.targets.map(x=>x.status),["COMPILE_OR_INLINE_AUDIT_REJECTED","UNENTERED_BLOCKED"]);
  eq("original invocation partition",s.targets.map(x=>x.invocations),[1,0]);
  eq("original remaining providers",s.usable_provider_count,12);
  eq("no original accepted selected audits",s.verified_public_theorem_audits,0);
  eq("original summary string run",s.run_id,oldRun);
  for(const k of ["accepted_provider_compiles","accepted_provider_replays","source_entry_claims_for_blocked_targets","repository_api_mutations","repository_checkpoint_operations"])
    eq("original zero "+k,s[k],0);
  eq("adoption original numeric run",ad.run_id,Number(oldRun));
  eq("adoption type",typeof ad.run_id,"number");
  eq("adoption original job",ad.job_id,oldJob);
  eq("adoption original endpoint reads",ad.original_log_reads,1);
  for(const [k,pin] of [["terminal","terminal_metadata"],["frames","frame_index"],["summary","terminal_summary"],["receipt","original_entered_parent_receipt"]])
    eq("adoption full original "+k,ad[k],p.pins[pin]);
  eq("all twelve original adoption assertions",ad.assertions.length===12&&ad.assertions.every(c=>c.passed===true),true);
  eq("held consumer original evidence",ad.held_consumer.original_custody,p.pins.original_child_custody);
  eq("held consumer still historical zero",ad.held_consumer.invocations,0);
  eq("held consumer cannot recreate original",ad.held_consumer.recreate_original,false);
  eq("original held-consumer historical continuation",ad.held_consumer.sole_continuation,"NOT_YET_GRANTED");
  eq("adopted repair selected source",ad.repair.source,parent.source_identity);
  eq("adopted repair exact delta",ad.repair.delta,p.pins.selected_parent_delta);
  eq("original frame count",frames.frames.length,23);
  eq("original unique frame count",new Set(frames.frames.map(x=>x.identity.git_blob)).size,19);
  eq("original source entry frames",frames.frames.filter(f=>f.label.startsWith("source-entry/")).map(f=>f.label),
    ["source-entry/"+old.sources[0].source_identity.git_blob+".json"]);
  for(const f of frames.frames) {
    eq("frame identity/header-original "+f.label,f.header.original,f.identity);
    eq("frame identity/header-published "+f.label,f.header.published,f.identity);
    eq("frame identity/end "+f.label,f.end.published,f.identity);
    check("frame exact/unredacted "+f.label,f.header.exact===true&&f.header.redactions===0);
  }
  const initial=Object.fromEntries(providers.accepted_pairs.map(x=>[x.module,x]));
  const selections=Object.fromEntries(old.sources.map((x,i)=>[x.module,[i+1,x]]));
  const origins=[];
  for(let i=0;i<2;i++) {
    const t=old.sources[i],c=v[i?"original_child_custody":"original_parent_custody"],args=c.arguments,
      b=JSON.parse(args.content),id=hash(args.content),path=p.global_entry_prefix+"/"+t.source_identity.git_blob+".json";
    eq("original create-only exact argument keys "+i,Object.keys(args).sort(),["repository_full_name","branch","path","message","content"].sort());
    eq("original supported tool "+i,c.tool,"mcp__codex_apps__github_create_file");
    eq("original create success "+i,c.original_response.isError,false);
    eq("original source identity "+i,c.source_git_blob,t.source_identity.git_blob);
    eq("original content readback "+i,c.file_readback.structuredContent.content,args.content);
    eq("original content readback sha "+i,c.file_readback.structuredContent.sha,id.git_blob);
    eq("original content encoding "+i,c.file_readback.structuredContent.encoding,"utf-8");
    const commit=JSON.parse(c.full_creation_commit_response.structuredContent.content);
    eq("complete original commit "+i,commit,c.full_creation_commit);
    eq("actual success commit "+i,commit.sha,c.original_response.structuredContent.commit_sha);
    eq("sole original added file "+i,commit.files.map(f=>({filename:f.filename,status:f.status,sha:f.sha})),[{filename:path,status:"added",sha:id.git_blob}]);
    eq("original parent "+i,commit.parents.map(z=>z.sha),[p.original_creation_parents[t.source_identity.git_blob]]);
    eq("original absence observed same creation parent "+i,c.absence_head,commit.parents[0].sha);
    const dependency=t.imports.filter(x=>x.startsWith("P196.")).map(m=>{
      if(initial[m])return{kind:"COPIED_EXACT_PROVIDER",module:m,source:initial[m].source,object:initial[m].object};
      const [j,z]=selections[m];check("original selected parent precedes child "+i,j<i+1);
      return{kind:"PLANNED_EARLIER_FRESH_TARGET",module:m,source:z.source_identity,target_index:j,
        ordered_audits:z.exact_ordered_audit_names,verification_scope:z.verification_scope,
        required_status:"REQUIRE_FULL_PASS",object_resolution:"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"};
    });
    const expected={
      schema:p.original_binding_schema,status:"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",
      repository:"taco-jpg/p196-algorithm",branch:"main",run_id:oldRun,run_attempt:1,head:oldHead,
      workflow_id:p.original_workflow_id,workflow_path:p.original_workflow_path,job_id:oldJob,job_name:p.original_job_name,
      owner_anchor:p.original_owner_anchor,claim_marker:p.original_claim_marker,manifest:p.pins.original_manifest,
      controller:p.pins.original_controller,source_catalog:p.pins.original_source_catalog,provider_catalog:p.pins.original_provider_catalog,
      module:t.module,source:t.source_identity,ordered_audits:t.exact_ordered_audit_names,
      verification_scope:t.verification_scope,proof_claim:t.proof_claim,max_original_compiler_entries:1,
      probe_artifact:18410586355,initial_context_artifact:18409634986,direct_project_dependency_plan:dependency,
      fresh_dependency_policy:"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",
      excluded_prior_sources:original.excluded_prior_source_ids,prior_http403_not_resolved_or_retried:true,
      root_create_only_file_required:true,global_entry_path:path
    };
    for(const k of Object.keys(expected))eq("original31 binding "+i+"/"+k,b[k],expected[k]);
    eq("original31 key set "+i,Object.keys(b).sort(),Object.keys(expected).sort());
    const admitted={source_git_blob:t.source_identity.git_blob,tool:"mcp__codex_apps__github_create_file",
      request:{repository_full_name:"taco-jpg/p196-algorithm",branch:"main",path,content_identity:id,sha_argument_supplied:false},
      response_disposition:"ORIGINAL_SUCCESS_RESULT_COLLECTED",response:c.original_response.structuredContent};
    eq("complete original admitted entry "+i,admission.entries[i],admitted);
    eq("original summary binding "+i,s.root_bindings[t.source_identity.git_blob],commit.sha);
    origins.push({source:t.source_identity,module:t.module,path,binding:b,binding_identity:id,args,
      response_capture:c.original_response,commit,admission_entry:admitted});
  }
  eq("rejected parent complete source",r.exact_source_utf8,old.sources[0].full_source_utf8);
  eq("rejected parent original source",r.source,old.sources[0].source_identity);
  eq("rejected parent only compile",Object.keys(r.stages),["compile"]);
  eq("rejected parent strict failure",r.stages.compile.exit_code,1);
  eq("rejected parent audit fails",r.inline_axiom_audit.passed,false);
  check("rejected parent has no object",r.object===undefined||r.object===null);
  eq("parent original entry preserved",r.original_entry,s.targets[0].original_entry);
  eq("parent entry original binding",r.original_entry.binding,origins[0].binding);
  const entryFrame=frames.frames.find(f=>f.label.startsWith("source-entry/"));
  eq("parent entry exact serialized bytes",hash(JSON.stringify(r.original_entry,null,2)+"\n"),entryFrame.identity);
  const carriers=[s.audit_probe.carrier,s.initial_context_carrier,r.compile_carrier,r.final_carrier,s.final_evidence_carrier];
  eq("five unique immutable carriers",new Set(carriers.map(c=>c.artifact_id)).size,5);
  for(const c of carriers) {
    const found=tm.artifacts.data.artifacts.filter(x=>x.id===c.artifact_id);
    eq("carrier uniqueness "+c.artifact_id,found.length,1);
    const x=found[0];
    eq("carrier full same-run id "+c.artifact_id,c.run,oldRun);
    eq("carrier full same head "+c.artifact_id,c.head,oldHead);
    eq("carrier immutable "+c.artifact_id,c.immutable_overwrite,false);
    eq("carrier transport exit "+c.artifact_id,c.transport.exit_code,0);
    eq("carrier transport timeout "+c.artifact_id,c.transport.wall_timeout,false);
    eq("carrier metadata name "+c.artifact_id,x.name,c.artifact_name);
    eq("carrier metadata bytes "+c.artifact_id,x.size_in_bytes,c.outer_archive.bytes);
    eq("carrier metadata sha "+c.artifact_id,x.digest,"sha256:"+c.outer_archive.sha256);
    eq("carrier metadata run/head "+c.artifact_id,[x.workflow_run.id,x.workflow_run.head_sha],[Number(oldRun),oldHead]);
  }
  const fall=tm.artifacts.data.artifacts.filter(x=>!carriers.some(c=>c.artifact_id===x.id));
  eq("sole original fallback",fall.map(x=>x.id),[18410516813]);
  eq("exact original child zero row",s.targets[1],contract.original_summary_row);
  eq("child absent original entry",s.targets[1].original_entry,null);
  eq("child null verification",s.targets[1].verification_status,null);
  check("child no object/stage receipt",["stages","object","object_versions","compile_carrier","final_carrier"].every(k=>!(k in s.targets[1])));
  eq("child exact saved file bytes",input.texts.original_binding,origins[1].args.content);
  eq("child preserved original full bytes",contract.original_binding_full_utf8,origins[1].args.content);
  eq("child exact original plan",origins[1].binding.direct_project_dependency_plan,contract.original_dependency_plan);
  const o=origins[1],commit=o.commit,file=commit.files[0];
  const authority={
    schema:"FFBA_PRESERVED_ACTUAL17_BLOCKED_ZERO_ENTRY_AUTHORITY_V1",
    source:contract.source,module:contract.module,ordered_audits:cat.sources[1].exact_ordered_audit_names,
    original_run_id:oldRun,original_job_id:oldJob,original_head:oldHead,
    original_binding_path:contract.original_global_path,original_binding_identity:contract.original_binding_identity,
    original_binding_commit:contract.original_binding_commit,original_binding:o.binding,
    original_create_file_arguments:o.args,original_create_file_response:o.response_capture,
    original_single_added_file_commit:{sha:commit.sha,parents:commit.parents.map(x=>x.sha),
      file:{filename:file.filename,status:file.status,sha:file.sha}},
    original_commit_verification_provenance:{kind:"ORIGINAL_COMPLETE_CREATE_FILE_COMMIT_CAPTURE",
      container:p.pins.original_child_custody,original_create_file_success_container:p.pins.original_child_custody},
    original_owner_admission:admission,original_summary_record:contract.original_summary_record,
    original_summary_row:s.targets[1],original_native_entries:0,zero_entry_evidence:p.pins,
    zero_entry_control_flow:"EXACT_PINNED_BLOCKER_BRANCH_SKIPS_SOLE_CHECK_TARGET_CALL_AND_NEVER_OVERWRITES_ENTERED_OUTCOMES",
    original_binding_run_id_preserved_as_string:true,original_failure_status_preserved:true,
    current_dependency_plan:plan,recursive_continuation:false
  };
  eq("exact25 authority fields",Object.keys(authority).length,25);
  const prior=input.priorDefinitions;
  check("same-run resolution before local intent",
    prior.reserve_original.indexOf("resolved = resolve_direct_dependencies(target)")<prior.reserve_original.indexOf('with path.open("xb")'));
  check("same-run resolution before every process",
    prior.revalidate_continuation_before_process.includes("resolved = resolve_direct_dependencies(target)"));
  check("same-run full PASS resolver retained",
    ["record.get(\"status\") != PASS","record.get(\"verification_status\") != PASS",
     "record.get(\"source_commit\") != HEAD","same-run durable FULL PASS",
     '"official_checker"', '"imported_axiom_audit"'].every(x=>prior.resolve_direct_dependencies.includes(x)));
  check("helper does not resolve parent during preflight",!input.helper.includes("resolved = resolve_direct_dependencies("));
  check("helper creates no process or repository mutation",
    !/\b(?:Popen|exec_command|create_file|update_ref)\s*\(/.test(input.helper));
  check("helper does not fetch old log or object",!input.helper.includes('blob(policy["original_log"]')&&!input.helper.includes('blob(parent["object"]'));
  return {schema:"WEIGHTED4574_HELPER_STATIC_DATA_AUDIT_V1",mode:"PURE_JS_STATIC_AND_HELD_JSON_ONLY_NO_PYTHON_OR_NATIVE_EXECUTION",
    comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),
    rows,authority,authority_keys:Object.keys(authority),original_bindings:origins.map(x=>({identity:x.binding_identity,commit:x.commit.sha})),
    gates:{parent:"SAME_RUN_FRESH_D27_FULL_PASS_BEFORE_LOCAL_INTENT_AND_EACH_CHILD_POPEN",
      helper_preflight:"PLAN_ONLY_NO_PARENT_OBJECT_OR_PASS_PREASSUMED",return_fields:25}};
})