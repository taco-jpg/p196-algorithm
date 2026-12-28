function validateCopy370(files, priorFiles, H) {
 const rows=[],stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const equal=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const identityCache={};
 const check=(name,pass)=>rows.push({name,pass:!!pass}),j=p=>JSON.parse(files[p]),id=p=>identityCache[p]||(identityCache[p]=H.id(files[p]));
 const spec=j("copy656_spec.json"),core=j("core707.json"),oldcore=j("history/core705.json");
 const intake=j("root_authority/original656_root_intake.json"),plan=j("original656_target_plan.json"),batch=j("root_authority/original656_batch_projection.json");
 const selected=j("selected370_pairs.json"),prior=j("prior_selected368_pairs.json"),catalog=j("original656_provider_catalog.json"),closure=j("accepted370_closure.json");
 const acceptance=j("original656_acceptance_projection.json"),originalClosure=j("root_authority/original656_original_closure.json"),artifact=j("retained_artifact_metadata.json");
 const run=j("root_authority/original656_run_metadata.json"),provider=j("root_authority/original656_provider_projection.json"),runtime=j("root_authority/original656_runtime_projection.json");
 const cons=j("consumer_contract.json"),source=files["copy_original656_selected370.py"],input=j("INPUT_MANIFEST.json");
 const tupleKeys=["module","imports","source_sha256","object_sha256"],tuple=r=>Object.fromEntries(tupleKeys.map(k=>[k,r[k]]));
 const constants={ARTIFACT_ID:18009727194,ARTIFACT_BYTES:1367945465,ARTIFACT_SHA:"0c8232d613bbeae8d0a6c82503677fab67664a2e56e8f6506043999a6e2196b2",CORE_SHA:id("core707.json").sha256,SPEC_SHA:id("copy656_spec.json").sha256,DOWNLOADER_SHA:id("historical_inventory_downloader.py").sha256,RUNTIME_BYTES:560416578,RUNTIME_SHA:"52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38",PAIR_BYTES:306291128,MAX_TOTAL:866707706,MAIN_ROOT:"p196_native656_middle_fifteen/lean",PRIOR_ROOT:"p196_native656_middle_fifteen/lean",RUNTIME_SUFFIX:"p196_native656_original655_copy368/runtime/P196_Completion36_Runtime_51818078399.zip",ORIGINAL_HEAD:"3c09676e102f22ff36ebe6e4494a036949665c58"};
 for(const[k,v]of Object.entries(constants))check("current Python constant "+k,source.includes(k+" = "+JSON.stringify(v)+"\n"));
 for(const[p,pin]of Object.entries(spec.input_pins)){check("spec input exists "+p,typeof files[p]==="string");if(typeof files[p]==="string")check("spec input complete identity "+p,equal(id(p),pin));}
 for(const[p,pin]of Object.entries(input.files)){check("input manifest exists "+p,typeof files[p]==="string");if(typeof files[p]==="string"){check("input manifest complete identity "+p,equal(id(p),{bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob}));check("input manifest mode "+p,pin.mode==="100644");}}
 check("exact37 pinned data and40 executable inputs",Object.keys(spec.input_pins).length===37&&Object.keys(input.files).length===40);
 check("input wrapper schema",input.schema==="p196-original656-selected370-provider-input-manifest/v1"&&input.self_excluded===true&&equal(input.frozen_base,spec.authority));
 check("input paths exact",equal(Object.keys(input.files).sort(),[...Object.keys(spec.input_pins),"copy656_spec.json","copy_original656_selected370.py","consumer_contract.json"].sort()));
 check("raw original console excluded",!Object.keys(input.files).some(p=>p.includes("saved_decoded_console")||/original656_(raw|log)\.(json|txt)$/.test(p)));
 check("current core schema",core.schema==="p196-current-native-accepted-core707/v1"&&core.accepted_count===707&&core.pairs.length===707&&spec.authority.accepted_count===707);
 check("complete old705 core",oldcore.accepted_count===705&&oldcore.pairs.length===705&&files["history/core705.json"]===priorFiles["core705.json"]);
 for(let i=0;i<705;i++)check("unchanged accepted tuple "+(i+1),equal(core.pairs[i],oldcore.pairs[i]));
 check("previous core pin",core.previous_accepted_count===705&&core.previous_core_sha256===id("history/core705.json").sha256);
 check("complete Root86 intake schema",intake.schema==="p196-root-native656-strict-original-intake/v1"&&intake.status==="PASS_TWO_TARGET_PREFIX_ACCEPTED_FAILED_THIRD_EXCLUDED"&&intake.checks_count===86&&intake.passed===86&&equal(intake.failed,[]));
 const names=j("root_authority/expected_intake_check_names.json");
 check("exact86 distinct Root check names",equal(names,intake.checks.map(r=>r.name))&&names.length===86&&new Set(names).size===86);
 for(const row of intake.checks)check("adopted Root86 result "+row.name,row.pass===true);
 check("intake counts",intake.accepted_before===705&&intake.accepted_after===707&&equal(intake.admitted.map(r=>r.ordinal),[706,707]));
 check("core separate intake and console pins",core.root_original_intake_sha256===id("root_authority/original656_root_intake.json").sha256&&core.new_original_batch_receipt_sha256===core.root_original_intake_sha256&&core.new_original_console_projection_sha256===id("root_authority/original656_batch_projection.json").sha256);
 check("core exact partial prefix scope",core.new_original_batch_receipt_scope==="EXACT_TWO_SUCCESS_PREFIX_OF25_THIRD_FAILED_22_UNATTEMPTED"&&core.new_original_success_prefix_count===2&&core.new_original_batch_complete===false&&core.new_original_run_id===52195112493);
 const publication=j("root_authority/publication_commit.json"),state=j("root_authority/ROOT_STATE_176.json");
 check("frozen actual Root176 commit/tree",publication.sha===spec.authority.accepted_publication&&publication.tree.sha===spec.authority.accepted_tree&&publication.sha==="68de8fb62c74579d21880de3c8ec83126dc1a29e"&&publication.tree.sha==="e2f5ee02aecfe1a26082cfd98e6d24bbedb14640");
 check("Root176 accepted707",state.accepted_count===707&&state.originals_closed_through===656);
 check("exact terminal original656 run",run.id===52195112493&&run.run_attempt===1&&run.head_sha===constants.ORIGINAL_HEAD&&run.head_branch==="ci/ffba-middle-fifteen-native656-20261223"&&run.status==="completed"&&run.conclusion==="failure");
 const ro=intake.original;
 check("Root original endpoint permanently closed",ro.run===52195112493&&ro.job===161403654054&&ro.attempt===1&&ro.endpoint_calls===1&&ro.endpoint_closed_forever===true);
 check("complete permanent closure schema",originalClosure.schema==="p196-root-original656-endpoint-closure/v1"&&originalClosure.status==="CLOSED_FOREVER"&&originalClosure.endpoint_calls===1&&originalClosure.run_id===ro.run&&originalClosure.job_id===ro.job&&originalClosure.attempt===1&&originalClosure.original_656_must_never_be_reacquired===true&&originalClosure.all_original_endpoints_through_656_closed===true);
 check("closure exact core/intake",equal(originalClosure.strict_intake,id("root_authority/original656_root_intake.json"))&&equal(originalClosure.accepted_core707,id("core707.json")));
 check("closure raw/log/intent",equal(originalClosure.raw,ro.raw)&&equal(originalClosure.decoded_log,ro.log)&&equal(ro.intent,id("root_authority/original656_intent.json")));
 check("closure console projection",equal(originalClosure.console_projection,id("root_authority/original656_batch_projection.json"))&&originalClosure.console_projection_is_not_artifact_file===true);
 check("artifact identity",equal(artifact,intake.artifact)&&equal(artifact,acceptance.original_artifact)&&artifact.id===18009727194&&artifact.size_in_bytes===1367945465&&artifact.digest==="sha256:"+constants.ARTIFACT_SHA&&artifact.expired===false);
 check("artifact actual run/head",artifact.workflow_run.id===run.id&&artifact.workflow_run.head_sha===run.head_sha&&equal(spec.artifact,{id:artifact.id,size_in_bytes:artifact.size_in_bytes,sha256:constants.ARTIFACT_SHA,workflow_run:artifact.workflow_run}));
 const artifactList=j("root_authority/original656_artifact_metadata_list.json");
 check("exact sole artifact metadata entry",Object.keys(artifactList).length===1&&artifactList.artifacts.length===1&&equal(artifactList.artifacts[0],artifact));
 check("batch exact schema/status",batch.schema==="p196-native656-ordered-target-original/v1"&&batch.status==="FAILED_OR_INCOMPLETE_BATCH_PREFIX_EVIDENCE_RETAINED");
 check("batch exact old705/368 scope",batch.accepted_catalog_unchanged===705&&batch.selected_accepted_pairs===368&&batch.provider_union_pairs===368&&batch.builder_call_attempts===3&&batch.automatic_catalog_append===false);
 check("batch exact unchanged flags",batch.all368_and25_sources_tools_and_verified_prefix_unchanged===true&&batch.all368_provider_pairs_runtime_zip_and_receipts_unchanged===true);
 check("batch core/plan/catalog/closure",batch.core_sha256===id("history/core705.json").sha256&&batch.plan_sha256===id("original656_target_plan.json").sha256&&batch.provider_catalog_sha256===id("original656_provider_catalog.json").sha256&&batch.closure_sha256===plan.authority.closure_sha256);
 check("declared artifact result separate",intake.console_projection_is_not_artifact_result===true&&intake.declared_artifact_result_sha256===batch.original_result_sha256&&originalClosure.declared_artifact_original_result_sha256===batch.original_result_sha256&&core.new_original_result_declared_sha256===batch.original_result_sha256&&id("root_authority/original656_batch_projection.json").sha256!==batch.original_result_sha256);
 check("acceptance projection exact header",acceptance.schema==="p196-original656-accepted707-provider-metadata-projection/v1"&&acceptance.status==="ACCEPTED_EXACT_TWO_ORIGINAL_PREFIX_MODULES_ONLY"&&acceptance.previous_accepted_count===705&&acceptance.accepted_count===707&&equal(acceptance.accepted_ordinals,[706,707])&&acceptance.whole_batch_passed===false&&acceptance.whole_batch_acceptance===false);
 check("acceptance exact intake/pairs",equal(acceptance.root_intake,id("root_authority/original656_root_intake.json"))&&equal(acceptance.new_pairs,core.pairs.slice(705))&&acceptance.accepted_prefix_unchanged===true&&acceptance.original_endpoint_state==="CLOSED_AFTER_ONE_ACQUISITION");
 check("acceptance run/job/head",acceptance.run===ro.run&&acceptance.job===ro.job&&acceptance.attempt===1&&acceptance.original_candidate===run.head_sha);
 check("complete two successful target bodies",equal(acceptance.successful_targets,batch.completed_targets)&&batch.completed_targets.length===2&&equal(j("root_authority/original656_accepted_prefix_metadata.json"),batch.completed_targets));

 const newJob={GITHUB_RUN_ID:"52195112493",GITHUB_RUN_ATTEMPT:"1",GITHUB_SHA:constants.ORIGINAL_HEAD,GITHUB_REF_NAME:"ci/ffba-middle-fifteen-native656-20261223"};
 for(let i=0;i<2;i++){
  const a=intake.admitted[i],t=plan.targets[i],o=batch.completed_targets[i],p=core.pairs[705+i],summary=acceptance.accepted_success_summaries[i],receiptPath="root_authority/original656_success"+(i+1)+"_builder_receipt.json",r=j(receiptPath);
  check("admitted ordinal "+i,a.ordinal===706+i&&summary.ordinal===706+i&&o.position===i+1);
  check("admitted complete core tuple "+i,equal(tuple(a),p)&&equal(tuple(o),Object.fromEntries(Object.entries(p).filter(([k])=>k!=="imports"))));
  check("admitted exact source identity "+i,a.module===t.module&&a.module===o.module&&a.source_git_blob===t.source_git_blob&&a.source_bytes===t.source_bytes&&a.source_sha256===t.source_sha256&&o.source_sha256===t.source_sha256);
  check("admitted exact object identity "+i,a.object_bytes===o.object_bytes&&a.object_sha256===o.object_sha256&&p.object_sha256===o.object_sha256);
  check("admitted body/audit counts "+i,a.theorem_bodies===t.theorem_body_count&&a.public_audits===t.expected_audits.length&&equal(t.expected_audits,o.expected_audits));
  check("admitted exact builder complete body "+i,equal(a.original_builder_result,r)&&equal(o.original_builder_result,r));
  check("admitted exact insertion-order receipt bytes "+i,id(receiptPath).sha256===o.original_builder_receipt.sha256&&equal(a.original_builder_receipt,o.original_builder_receipt));
  check("admitted exact original job "+i,equal(o.new_job,newJob)&&o.accepted_catalog_unchanged===705&&o.selected_accepted_pairs===368&&o.automatic_retry===false&&o.accepted_inputs_sources_tools_predecessors_unchanged===true);
  check("admitted complete summary "+i,summary.module===a.module&&summary.source_bytes===a.source_bytes&&summary.source_sha256===a.source_sha256&&summary.object_bytes===a.object_bytes&&summary.object_sha256===a.object_sha256&&equal(summary.audits,o.expected_audits)&&equal(summary.original_builder_receipt,o.original_builder_receipt));
  check("admitted original success flags "+i,r.passed===true&&r.source_unchanged===true&&r.axiom_audit_passed===true&&r.olean_sha256===a.object_sha256);
  check("admitted original two steps "+i,equal(r.steps.map(s=>s.name),["compile","official_kernel_replay"])&&r.steps.every(s=>s.exit_code===0));
  check("admitted original source/object paths "+i,r.source==="/home/runner/work/_temp/"+constants.MAIN_ROOT+"/"+a.module.replaceAll(".","/")+".lean"&&o.object_path===r.source.slice(0,-5)+".olean"&&equal(r.steps[0].command.slice(-3),["-o",o.object_path,r.source]));
  check("admitted original audit names "+i,equal(Object.keys(r.axioms).sort(),o.expected_audits.slice().sort())&&equal(r.axioms,o.axioms)&&equal(a.axioms,o.axioms));
  for(const [name,axs]of Object.entries(r.axioms))check("admitted allowed audit "+name,axs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))&&!axs.includes("sorryAx"));
 }
 const failed=batch.active_target,fr=j("root_authority/original656_failed3_builder_receipt.json");
 check("failed original third identity",failed.position===3&&failed.module===plan.targets[2].module&&failed.source_sha256===plan.targets[2].source_sha256&&equal(acceptance.failed_target,failed));
 check("flat Root failed source",intake.first_failure.position===3&&intake.first_failure.module===failed.module&&intake.first_failure.source_sha256===failed.source_sha256&&intake.first_failure.source_git_blob===plan.targets[2].source_git_blob&&intake.first_failure.accepted===false);
 check("failed complete original receipt",equal(fr,failed.original_builder_result)&&id("root_authority/original656_failed3_builder_receipt.json").sha256===failed.original_builder_receipt.sha256&&fr.passed===false);
 check("failed original compile only",fr.steps.length===1&&fr.steps[0].name==="compile"&&fr.steps[0].exit_code===1&&fr.steps[0].log_sha256===intake.first_failure.original_compile_log_sha256);
 check("exact original attempted prefix",equal(batch.builder_targets,plan.targets.slice(0,3).map(t=>t.module))&&batch.builder_call_attempts===3);
 check("exact original22 unattempted modules",equal(acceptance.unattempted_targets,plan.targets.slice(3).map(t=>t.module))&&equal(intake.unattempted.map(t=>t.module),acceptance.unattempted_targets)&&intake.unattempted.length===22);
 for(let i=0;i<22;i++)check("literal unattempted original source "+(i+4),intake.unattempted[i].position===i+4&&intake.unattempted[i].source_sha256===plan.targets[i+3].source_sha256);
 check("closure exact original positions",equal(originalClosure.accepted_positions,[1,2])&&originalClosure.failed_position===3&&equal(originalClosure.unattempted_positions,Array.from({length:22},(_,i)=>i+4)));
 check("original25 source/audit scope",plan.accepted_catalog_unchanged===705&&plan.targets.length===25&&plan.targets.reduce((a,t)=>a+t.expected_audits.length,0)===163);
 check("original common staging paths",plan.paths.new_target_work_child==="p196_native656_middle_fifteen"&&equal(plan.paths.provider_work_children,{original655:"p196_native656_original655_copy368"})&&plan.paths.accepted_staging==="lean");
 const harness=files["evidence/original_run_new_targets.py.txt"],workflow=files["evidence/original_workflow.yml.txt"];
 const once=(s,x)=>s.split(x).length===2;
 for(const x of ['        root = work / "lean"\n','                copy_new(Path(origins[row["module"]][kind + "_path"]), root / relative)\n','        report["staged_pairs_before"] = inspect_pairs(root, pairs)\n','        require(actual_staged == expected_staged and len(actual_staged) == 736,\n'])check("literal executed staging fragment "+x.trim(),once(harness,x));
 for(const child of ["p196_native656_middle_fifteen","p196_native656_original655_copy368"])check("literal original retained work root "+child,workflow.includes("            $"+"{{ runner.temp }}/"+child+"\n"));
 check("literal original upload controls",workflow.includes("          compression-level: 0\n")&&workflow.includes("          include-hidden-files: true\n"));
 check("old368 provider catalog scope",catalog.union_pairs===368&&catalog.selected_pairs===368&&catalog.current_tuple_authority===705&&equal(catalog.excluded_superset_modules,[])&&equal(Object.keys(catalog.providers),["original655"]));
 check("old368 literal selected metadata",equal(prior,catalog.providers.original655.slice().sort((a,b)=>a.ordinal-b.ordinal))&&prior.length===368&&equal(prior,JSON.parse(priorFiles["selected368_pairs.json"])));
 check("old368 exact bytes",prior.reduce((n,r)=>n+r.source.bytes+r.object.bytes,0)===304976251&&plan.provider_catalog.selected_bytes===304976251);
 check("old368 exact plan binding",plan.provider_catalog.sha256===id("original656_provider_catalog.json").sha256&&plan.provider_catalog.pairs===368&&plan.provider_catalog.selected_pairs===368&&equal(plan.provider_catalog.provider_ids,["original655"]));
 check("new370 closure schema source/data",closure.schema==="p196-current707-accepted-closure370/v1"&&source.includes('closure["schema"] == "'+closure.schema+'"'));
 check("new370 scope",closure.accepted_pairs===370&&closure.current_authority===707&&closure.maximum_ordinal===707&&selected.length===370&&spec.selected_pairs===370&&spec.selected_source_object_members===740&&spec.opened_member_body_limit===741);
 check("new370 closure complete tuples",equal(selected.map(r=>({ordinal:r.ordinal,...tuple(r)})),closure.pairs));
 const priorMap=new Map(prior.map(r=>[r.module,r])),newMap=new Map(batch.completed_targets.map(r=>[r.module,r])),namesSeen=new Set(),emitted=new Set(),suffixes=new Set(),groups={};let total=0,previous=0;
 for(const r of selected){
  const tag=r.ordinal+" "+r.module,coreRow=core.pairs[r.ordinal-1],isNew=newMap.has(r.module),origin=isNew?newMap.get(r.module):priorMap.get(r.module),t=isNew?plan.targets[origin.position-1]:null;
  check("selected ordinal/order "+tag,Number.isInteger(r.ordinal)&&previous<r.ordinal&&r.ordinal<=707);previous=r.ordinal;
  check("selected unique module "+tag,!namesSeen.has(r.module));namesSeen.add(r.module);
  check("selected current complete tuple "+tag,equal(tuple(r),coreRow));
  check("selected current ordinal module "+tag,coreRow.module===r.module);
  check("selected provenance "+tag,r.provenance===(isNew?"ORIGINAL656_ACCEPTED_SELECTED_PREFIX":"ORIGINAL656_SELECTED368_STAGED_INPUT"));
  check("selected original root "+tag,r.original_location===constants.MAIN_ROOT);
  check("selected retained source origin "+tag,isNew?(r.ordinal===705+origin.position&&r.source_sha256===t.source_sha256&&equal(r.imports,t.direct_imports)):(origin!==undefined&&equal({ordinal:r.ordinal,...tuple(r)},{ordinal:origin.ordinal,...tuple(origin)})));
  check("selected accepted import order "+tag,r.imports.every(dep=>!dep.startsWith("P196.")||emitted.has(dep)));emitted.add(r.module);
  groups[r.provenance]=(groups[r.provenance]||0)+1;
  for(const[k,ext]of [["source",".lean"],["object",".olean"]]){
   const v=r[k],rel=r.module.replaceAll(".","/")+ext,suffix=constants.MAIN_ROOT+"/"+rel,bytes=isNew?(k==="source"?t.source_bytes:origin.object_bytes):origin[k].bytes;
   check("selected "+k+" canonical relative "+tag,v.relative===rel&&!rel.startsWith("/")&&!rel.split("/").some(s=>s==="."||s===".."||s===""));
   check("selected "+k+" exact suffix "+tag,v.archive_suffix===suffix);
   check("selected "+k+" original absolute path "+tag,v.original_absolute_path==="/home/runner/work/_temp/"+suffix);
   check("selected "+k+" original byte size "+tag,v.bytes===bytes&&bytes>0&&bytes<=67108864);
   check("selected "+k+" exact digest "+tag,v.sha256===r[k+"_sha256"]&&/^[0-9a-f]{64}$/.test(v.sha256));
   check("selected "+k+" destination only mode "+tag,v.mode==="0444"&&v.mode_semantics==="COPIED_DESTINATION_ONLY_NOT_AN_ARCHIVE_MODE_PIN");
   check("selected "+k+" unobserved raw member "+tag,v.full_archive_member===null&&v.crc32===null&&v.archive_mode===null);
   check("selected "+k+" unique suffix "+tag,!suffixes.has(suffix));suffixes.add(suffix);total+=v.bytes;
  }
 }
 check("exact old368 plus new2 modules",equal([...namesSeen].sort(),[...prior.map(r=>r.module),...core.pairs.slice(705).map(r=>r.module)].sort()));
 check("no failed/unattempted module selected",!namesSeen.has(failed.module)&&acceptance.unattempted_targets.every(m=>!namesSeen.has(m)));
 check("exact new two groups",equal(groups,spec.selected_groups)&&equal(groups,{ORIGINAL656_SELECTED368_STAGED_INPUT:368,ORIGINAL656_ACCEPTED_SELECTED_PREFIX:2}));
 check("exact current370 bytes",total===306291128&&spec.selected_pair_bytes===total&&spec.selected_total_bytes===total+560416578&&suffixes.size===740);
 check("exact new admitted selection",equal(spec.original.selected_success_ordinals,[706,707])&&equal(acceptance.selected_new_ordinals,[706,707])&&equal(spec.original.unselected_accepted_ordinals,[])&&equal(acceptance.unselected_admitted_ordinals,[]));

 const sr=spec.auxiliary_runtime_archive,pg=plan.providers[0],g=spec.guards;
 check("saved runtime original suffix exact",sr.archive_suffix===constants.RUNTIME_SUFFIX&&sr.original_absolute_path==="/home/runner/work/_temp/"+constants.RUNTIME_SUFFIX&&sr.relative==="runtime/P196_Completion36_Runtime_51818078399.zip");
 check("saved runtime exact historical byte identity",sr.bytes===560416578&&sr.sha256===constants.RUNTIME_SHA&&sr.original_artifact_id===17860608186&&sr.original_run_id===51818078399);
 check("saved runtime destination mode only",sr.mode==="0444"&&sr.mode_semantics==="COPIED_DESTINATION_ONLY_NOT_AN_ARCHIVE_MODE_PIN"&&sr.full_archive_member===null&&sr.archive_mode===null&&sr.crc32===null);
 check("saved runtime old plan joins",equal(plan.providers.map(r=>r.id),["original655"])&&pg.runtime_archive.bytes===sr.bytes&&pg.runtime_archive.sha256===sr.sha256&&pg.runtime_archive.relative===sr.relative&&sr.archive_suffix===plan.paths.provider_work_children.original655+"/"+pg.runtime_archive.relative);
 for(const[k,v]of Object.entries(pg.receipt_expected))check("saved original provider field "+k,typeof provider[k]===typeof v&&equal(provider[k],v));
 for(const k of pg.zero_counters)check("saved original provider zero "+k,Number.isInteger(provider[k])&&provider[k]===0);
 check("saved original provider job",equal(provider.new_job,newJob));
 check("saved original runtime receipt exact",runtime.status==="PASS_EXISTING_RUNTIME_RESTORED_WITHOUT_TOOL_EXECUTION"&&runtime.runtime_archive_path===sr.original_absolute_path&&runtime.zip_bytes===sr.bytes&&runtime.zip_sha256===sr.sha256);
 check("saved original runtime/provider digest join",runtime.provider_receipt_sha256===id("root_authority/original656_provider_projection.json").sha256);
 check("saved original runtime transport join",runtime.transport_artifact_id===pg.receipt_expected.artifact_id&&runtime.transport_artifact_sha256===pg.receipt_expected.actual_zip_sha256);
 check("saved runtime no new tools/downloads",runtime.download_attempts===0&&runtime.compiler_calls===0&&runtime.checker_calls===0);
 check("new provider runtime spec/consumer literal",equal(cons.runtime_archive,sr)&&cons.runtime_destination==="<fresh_work>/"+sr.relative);
 check("complete explicit bounds",g.max_archive_members===10000&&g.max_archive_expanded_bytes===constants.ARTIFACT_BYTES&&g.max_accepted_source_or_object_member_bytes===67108864&&g.runtime_archive_exact_size_exception===sr.bytes&&g.transport_disk_free_minimum_bytes===constants.ARTIFACT_BYTES+constants.MAX_TOTAL+64*1048576);
 for(const k of ["all_archive_member_names_canonical_and_unique","all_archive_member_types_regular_or_directory","fresh_work","no_overwrite","no_symlink_ancestry","partial_evidence_retained","single_posix_root"])check("retained enabled guard "+k,g[k]===true);
 for(const k of ["encrypted_members_allowed","original_proof_or_intake_reexecution"])check("retained disabled operation "+k,g[k]===false);
 check("one enclosing artifact download",g.download_attempts===1&&source.split("module.download_artifact(").length===2&&source.includes('receipt["download_attempts"] = 1'));
 check("explicit bounds authority",spec.explicit_transport_bound_delta.new_expanded_bytes===constants.ARTIFACT_BYTES&&spec.explicit_transport_bound_delta.prior_expanded_bytes===1346209992&&spec.explicit_transport_bound_delta.new_bound_equals_exact_enclosing_artifact_bytes===true&&spec.explicit_transport_bound_delta.executed_upload_compression_level===0);
 check("all raw member identity unobserved",spec.member_identity.mode==="UNIQUE_CANONICAL_REVIEWED_WORK_SUFFIXES_WITH_ONE_COMMON_ARCHIVE_PREFIX"&&spec.member_identity.full_zip_prefix_observed===false&&spec.member_identity.crc32_observed===false&&spec.member_identity.archive_modes_observed===false);
 const expectedReceipt={schema:"p196-original656-selected370-byte-copy-receipt/v1",status:"PASS_BYTE_COPY_ORIGINAL656_SELECTED370_AND_RUNTIME_ONLY",provider_authority_count:707,artifact_id:18009727194,artifact_run_id:52195112493,artifact_head:constants.ORIGINAL_HEAD,expected_zip_bytes:constants.ARTIFACT_BYTES,expected_zip_sha256:constants.ARTIFACT_SHA,actual_zip_sha256:constants.ARTIFACT_SHA,core707_sha256:constants.CORE_SHA,copy_spec_sha256:constants.SPEC_SHA,historical_downloader_sha256:constants.DOWNLOADER_SHA,download_attempts:1,download_status:"DOWNLOADED_EXACT_ZIP",copied_pairs:370,copied_source_files:370,copied_object_files:370,copied_runtime_archives:1,selected_pair_bytes:306291128,selected_bytes:866707706,opened_archive_member_bodies:741,archive_prefix_previously_observed:false,new_acceptance_claim:false,original656_gate_or_intake_reexecuted:false,ready_for_new_proof_gate:false,prior_authority_reused_without_reassessment:true};
 check("consumer complete expected receipt",equal(cons.receipt_expected,expectedReceipt));
 check("consumer exact current names",cons.schema==="p196-original656-provider-consumer-interface/v1"&&cons.script==="copy_original656_selected370.py"&&cons.specification==="copy656_spec.json"&&cons.receipt_file==="copy656_receipt.json"&&cons.members_file==="selected370_members.json"&&cons.members_sha256_field==="selected370_manifest_sha256"&&cons.downloaded_enclosing_zip_relative==="P196_Original656_52195112493.zip");
 check("consumer exact source/spec identity",equal(cons.script_identity,id("copy_original656_selected370.py"))&&equal(cons.specification_identity,id("copy656_spec.json")));
 check("consumer nested emitted pair hashes",cons.pair_hashes_are_nested===true&&cons.flat_source_object_hashes_in_emitted_pair===false);
 check("consumer zero counter contract",equal(cons.zero_counters,["compiler_calls","checker_calls","installer_calls","runtime_builds","old_intake_calls","acceptance_assessments","accepted_replays","original_evidence_mutations","original_log_reads"]));
 for(const key of cons.zero_counters)check("source explicit zero counter "+key,source.includes('"'+key+'": 0'));
 for(const s of ['"schema": "p196-original656-selected370-byte-copy-receipt/v1"','"status": "PASS_BYTE_COPY_ORIGINAL656_SELECTED370_AND_RUNTIME_ONLY"','"provider_authority_count": 707','"artifact_run_id": 52195112493','"core707_sha256": CORE_SHA','"original656_gate_or_intake_reexecuted": False','require(len(resolved) == 741','require(len(copied) == 370','receipt["opened_archive_member_bodies"] <= 741','receipt["opened_archive_member_bodies"] == 741','(work / "selected370_members.json")','(work / "copy656_receipt.json")','(work / "selected370_members.partial.json")','"selected370_manifest_sha256": sha(manifest)','"copied_source_files": 370, "copied_object_files": 370','return copy656(packet, work)'])check("source exact consumer interface "+s,source.includes(s));
 const parser=eval("("+files["validation/complete_function_parser.js"].trim()+")"),beforeFuncs=parser(files["history/copy_original655_selected368.py"]),afterFuncs=parser(source);
 check("complete twelve-function inventory",beforeFuncs.length===12&&afterFuncs.length===12&&equal(afterFuncs.map(r=>r.name),["require","sha","encoded","file_sha","canonical_local","member_name","read_pinned_json","safe_error","verify_inputs","copy_selected_member","copy656","main"]));
 for(let i=0;i<8;i++)check("literal complete inherited utility "+beforeFuncs[i].name,beforeFuncs[i].complete_definition===afterFuncs[i].complete_definition);
 check("complete selected-member cap-only delta",beforeFuncs[9].complete_definition.replace("<= 737","<= 741")===afterFuncs[9].complete_definition);
 check("complete main entry-only delta",beforeFuncs[11].complete_definition.replace("return copy655(packet, work)","return copy656(packet, work)")===afterFuncs[11].complete_definition);
 for(const fragment of ['with archive.open(info, "r") as source, destination.open("xb") as out:','receipt["selected_bytes"] <= MAX_TOTAL','receipt["selected_pair_bytes"] <= PAIR_BYTES','destination.chmod(0o444)','require(file_sha(destination) == expected["sha256"]','require(download.stat().st_size == ARTIFACT_BYTES','require(expanded <= MAX_ARCHIVE_EXPANDED','require(len(matches) == 1','require(current_prefix == prefix','require(suffix not in resolved','require(file_sha(download) == ARTIFACT_SHA','except BaseException as error:','receipt.update({"status": "FAILED_COPY_PARTIAL_EVIDENCE_RETAINED"','print(json.dumps(receipt, sort_keys=True), flush=True)'])check("retained complete copying guard "+fragment,source.includes(fragment));
 check("unselected bodies cannot be read",source.split("archive.open(").length===2&&source.split("copy_selected_member(").length===4&&!source.includes("extractall("));
 check("no subprocess/compiler/import execution addition",!source.includes("subprocess")&&!source.includes("os.system")&&source.split("exec_module(").length===2&&source.includes('"p196_existing_artifact_downloader", helper'));
 check("complete exact immutable downloader",files["historical_inventory_downloader.py"]===priorFiles["historical_inventory_downloader.py"]&&id("historical_inventory_downloader.py").sha256===constants.DOWNLOADER_SHA);
 check("explicit unexecuted source status",spec.status==="INACTIVE_METADATA_ONLY_NOT_EXECUTED"&&cons.status==="INACTIVE_NOT_EXECUTED");

 const patchText=(text,edits,reverse)=>{let out=text;for(const e of [...edits].reverse()){const at=reverse?e.after_offset:e.before_offset,from=reverse?e.after:e.before,to=reverse?e.before:e.after;if(out.slice(at,at+from.length)!==from)throw Error("delta interval mismatch");out=out.slice(0,at)+to+out.slice(at+from.length);}return out;};
 for(const[name,bp,ap]of [["SOURCE_DELTA","history/copy_original655_selected368.py","copy_original656_selected370.py"],["SPEC_DELTA","history/copy655_spec.json","copy656_spec.json"],["CONSUMER_DELTA","history/consumer368_contract.json","consumer_contract.json"],["UNSEALED_SCHEMA_CORRECTION","history/unsealed_copy370_closure_label.py","copy_original656_selected370.py"]]){
  const d=j("deltas/"+name+".json"),edits=d.edits||d.text_edits;
  check(name+" exact complete before identity",equal(d.before,id(bp)));check(name+" exact complete after identity",equal(d.after,id(ap)));
  check(name+" complete forward",patchText(files[bp],edits,false)===files[ap]);check(name+" complete inverse",patchText(files[ap],edits,true)===files[bp]);
  for(let i=0;i<edits.length;i++){const e=edits[i];check(name+" before interval "+i,files[bp].slice(e.before_offset,e.before_offset+e.before.length)===e.before);check(name+" after interval "+i,files[ap].slice(e.after_offset,e.after_offset+e.after.length)===e.after);}
 }
 const functions=j("deltas/COMPLETE_FUNCTIONS.json");
 for(let i=0;i<12;i++){const r=functions[i];check("bound whole before function "+r.before_name,r.before===beforeFuncs[i].complete_definition&&equal(r.before_identity,H.id(r.before)));check("bound whole after function "+r.after_name,r.after===afterFuncs[i].complete_definition&&equal(r.after_identity,H.id(r.after)));check("correct function literal classification "+r.after_name,r.literal===(r.before===r.after));}
 const preserved=j("history/Copy368_COMPLETE_FILE_MANIFEST.json");
 check("complete old138 file manifest is literal",files["history/Copy368_COMPLETE_FILE_MANIFEST.json"]===priorFiles["MANIFEST.json"]&&Object.keys(priorFiles).length===138&&Object.keys(preserved.files).length===137);
 for(const[path,pin]of Object.entries(preserved.files)){check("preserved old full file identity "+path,typeof priorFiles[path]==="string"&&equal(H.id(priorFiles[path]),{bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob})&&pin.mode==="100644");}
 const keep=j("history/Copy368_preservation.json");
 check("complete old author transport identity",equal(keep.index,id("history/Copy368_COMPLETE_AUTHOR_TRANSPORT.json"))&&keep.complete_old_author_file_count===138&&keep.full_old_author_not_embedded_again===true&&keep.no_prior_review_repeated===true);
 check("old current-source-authority reuse boundary",keep.old_source.sha256===id("history/copy_original655_selected368.py").sha256&&keep.old_spec.sha256===id("history/copy655_spec.json").sha256&&keep.old_consumer.sha256===id("history/consumer368_contract.json").sha256);
 return {schema:"p196-copy370-author-static-validation/v1",status:rows.every(r=>r.pass)?"PASS":"FAIL",checks:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass),rows,execution:{python:false,provider:false,native:false,original_endpoint:false,accepted_proof_replay:false}};
}
