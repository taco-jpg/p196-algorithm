function validateCopy347(files,H) {
 const rows=[], identities={};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const c=(id,pass,detail=null)=>{rows.push({id,pass:!!pass,...(detail===null?{}:{detail})});};
 const j=p=>JSON.parse(files[p]);
 const id=p=>identities[p]||(identities[p]=H.id(files[p]));
 const pin=(p,w)=>{const a=id(p);c("pin:"+p,same(a,{bytes:w.bytes,sha256:w.sha256,git_blob:w.git_blob}));};
 const spec=j("copy648_spec.json"),core=j("core680.json"),priorCore=j("history/core679.json"),selected=j("selected347_pairs.json"),prior=j("prior_selected346_pairs.json"),closure=j("accepted347_closure.json"),plan=j("original648_target_plan.json"),catalog=j("original648_provider_catalog.json"),root=j("root_authority/original648_root_intake.json"),batch=j("root_authority/original648_batch_projection.json"),acceptance=j("original648_acceptance_projection.json"),consumer=j("consumer_contract.json"),artifact=j("retained_artifact_metadata.json"),source=files["copy_original648_selected347.py"],previous=files["history/copy_original647_selected346.py"];
 c("schema",spec.schema==="p196-original648-selected347-byte-provider-spec/v1");
 c("inactive",spec.status==="INACTIVE_METADATA_ONLY_NOT_EXECUTED"&&consumer.status==="INACTIVE_NOT_EXECUTED");
 for(const [p,w] of Object.entries(spec.input_pins)){c("input-exists:"+p,typeof files[p]==="string");pin(p,w);}
 c("raw-console-author-only",!Object.keys(spec.input_pins).some(p=>/saved.*console|\.log$/.test(p))&&spec.original.raw_saved_console_scope==="AUTHOR_EVIDENCE_ONLY_EXCLUDED_FROM_PROVIDER_INPUT_PINS");
 c("all680",core.accepted_count===680&&core.pairs.length===680);
 c("all679",priorCore.accepted_count===679&&priorCore.pairs.length===679);
 core.pairs.slice(0,679).forEach((r,i)=>c("prior-position:"+(i+1),same(r,priorCore.pairs[i])));
 const authority=new Map(core.pairs.map((r,i)=>[r.module,{ordinal:i+1,...r}]));
 c("unique-authority",authority.size===680);
 c("current-core",id("core680.json").git_blob==="a1f4f86006bbf4e989fd8ccf421cfb1d5ceb88fc"&&id("core680.json").sha256==="abd236c8565a3ee1ff0bdcb9fbde1f71467027e842bf88bc6b70a5ee1e8ae074");
 c("previous-core",id("history/core679.json").git_blob==="c8f02fe09d1c24187fed3a2ba1a1fb0178415563");
 c("authority-spec",same(spec.authority,{accepted_count:680,core_sha256:id("core680.json").sha256,accepted_publication:"1b8727d0fb035df803b0e82ff47a999d9481b21f",accepted_tree:"73add2403963252e472a911a6acfe4a1f0ab7e5a"}));
 const pub=j("root_authority/publication_commit.json");
 c("published-base",pub.sha===spec.authority.accepted_publication&&pub.tree.sha===spec.authority.accepted_tree);
 c("published-sole-parent",pub.parents.length===1&&pub.parents[0].sha==="60263549ea926053c87f8391bb79c899e2ece317");
 c("root29",root.schema==="p196-root-original648-intake/v1"&&root.status==="PASS_ONE_NEW_COMPILED_KERNEL_CHECKED_PREFIX"&&root.checks===29&&root.passed===29&&root.failed===0);
 const checkNames=j("root_authority/expected_intake_check_names.json");
 c("root29-name-order",same(root.rows.map(r=>r.id),checkNames)&&checkNames.length===29&&new Set(checkNames).size===29);
 root.rows.forEach((r,i)=>c("root-adopted-outcome:"+i,r.pass===true));
 c("root-admitted",root.previous_accepted===679&&root.admitted_ordinal===680&&same(root.admitted_tuple,core.pairs[679]));
 c("root-original-closed",root.original_endpoint==="CLOSED_AFTER_ONE_ACQUISITION"&&root.whole_batch_success===false);
 c("root-run-job-head",root.run===52137135251&&root.job===161217276358&&root.candidate==="22bfe7cd2f5785ba5cc9331abb017590193f8d36");
 c("core-lineage",core.previous_accepted_count===679&&core.previous_core_sha256===id("history/core679.json").sha256);
 c("core-intake-binding",core.root_original_intake_sha256===id("root_authority/original648_root_intake.json").sha256);
 c("core-prefix-only",core.new_original_batch_complete===false&&core.new_original_success_prefix_count===1&&core.new_original_run_id===52137135251);
 c("batch-scope",batch.schema==="p196-native648-ordered-target-original/v1"&&batch.status==="FAILED_OR_INCOMPLETE_BATCH_PREFIX_EVIDENCE_RETAINED"&&batch.accepted_catalog_unchanged===679&&batch.selected_accepted_pairs===346&&batch.provider_union_pairs===346);
 c("batch-input-postbindings",batch.all346_and46_sources_tools_and_verified_prefix_unchanged===true&&batch.all346_provider_pairs_runtime_zip_and_receipts_unchanged===true&&batch.automatic_catalog_append===false&&batch.builder_call_attempts===2);
 c("projection-digest",core.new_original_batch_receipt_scope==="SAVED_TERMINAL_CONSOLE_PROJECTION"&&core.new_original_batch_receipt_sha256===id("root_authority/original648_batch_projection.json").sha256);
 c("artifact-result-digest-distinct",core.new_original_result_declared_sha256===batch.original_result_sha256&&batch.original_result_sha256!==id("root_authority/original648_batch_projection.json").sha256&&spec.original.artifact_result_body_acquired===false);
 c("batch-old-core",batch.core_sha256===id("history/core679.json").sha256);
 c("acceptance-schema",acceptance.schema==="p196-original648-accepted680-provider-metadata-projection/v1"&&acceptance.status==="ACCEPTED_EXACT_ONE_ORIGINAL_PREFIX_MODULE_ONLY");
 c("acceptance-intake",same(acceptance.root_intake,id("root_authority/original648_root_intake.json")));
 c("acceptance-counts",acceptance.previous_accepted_count===679&&acceptance.accepted_count===680&&same(acceptance.accepted_ordinals,[680])&&acceptance.whole_batch_passed===false&&acceptance.whole_batch_acceptance===false);
 c("acceptance-new-tuples",same(acceptance.new_pairs,core.pairs.slice(679))&&acceptance.accepted_prefix_unchanged===true);
 c("acceptance-original",acceptance.run===root.run&&acceptance.job===root.job&&acceptance.original_candidate===root.candidate&&acceptance.attempt===1&&acceptance.original_endpoint_state===root.original_endpoint);
 c("artifact-three-bindings",same(artifact,root.artifact)&&same(artifact,acceptance.original_artifact)&&same(artifact,j("root_authority/original648_artifact_metadata_response.json").artifacts[0]));
 c("artifact-exact",artifact.id===17987247822&&artifact.size_in_bytes===1212935364&&artifact.digest==="sha256:fd931ac26b46506993aedfd66006e9d9be659038b06a21d927ef66b6bcd1a3eb");
 c("artifact-saved-run",artifact.workflow_run.id===root.run&&artifact.workflow_run.head_sha===root.candidate&&artifact.workflow_run.head_branch==="ci/ffba-middle-fifteen-native648-20261223");
 c("artifact-spec",same(spec.artifact,{id:artifact.id,size_in_bytes:artifact.size_in_bytes,sha256:artifact.digest.slice(7),workflow_run:artifact.workflow_run}));
 c("plan46",plan.accepted_catalog_unchanged===679&&plan.targets.length===46&&plan.targets.reduce((n,t)=>n+t.expected_audits.length,0)===299);
 c("batch-plan",batch.plan_sha256===id("original648_target_plan.json").sha256&&batch.provider_catalog_sha256===id("original648_provider_catalog.json").sha256&&batch.closure_sha256===plan.authority.closure_sha256);
 c("actual-staging-root",plan.paths.new_target_work_child==="p196_native648_middle_fifteen"&&plan.paths.accepted_staging==="lean"&&same(plan.paths.provider_work_children,{original647:"p196_native648_original647_copy346"}));
 const workflow=files["evidence/original_workflow.yml.txt"],harness=files["evidence/original_run_new_targets.py.txt"];
 for(const r of ["p196_native648_middle_fifteen","p196_native648_original647_copy346"])c("actual-retention:"+r,workflow.includes("            $"+"{{ runner.temp }}/"+r+"\n"));
 c("actual-compression-retention",workflow.includes("          compression-level: 0\n")&&workflow.includes("          include-hidden-files: true\n"));
 for(const s of ['        root = work / "lean"\n','                copy_new(Path(origins[row["module"]][kind + "_path"]), root / relative)\n','        report["staged_pairs_before"] = inspect_pairs(root, pairs)\n','        require(actual_staged == expected_staged and len(actual_staged) == 692,\n'])c("actual-staging-fragment:"+s.trim(),harness.split(s).length===2);
 c("catalog346",catalog.union_pairs===346&&catalog.selected_pairs===346&&catalog.current_tuple_authority===679&&same(catalog.excluded_superset_modules,[])&&same(Object.keys(catalog.providers),["original647"]));
 c("prior346",prior.length===346&&same(prior,[...catalog.providers.original647].sort((a,b)=>a.ordinal-b.ordinal))&&prior.reduce((n,r)=>n+r.source.bytes+r.object.bytes,0)===277097924);
 c("plan-provider",plan.provider_catalog.sha256===id("original648_provider_catalog.json").sha256&&plan.provider_catalog.pairs===346&&plan.provider_catalog.selected_pairs===346&&plan.provider_catalog.selected_bytes===277097924&&same(plan.provider_catalog.provider_ids,["original647"]));
 const originals=acceptance.successful_targets,success=originals[0],summary=acceptance.accepted_success_summaries[0],first=plan.targets[0],newTuple=core.pairs[679];
 c("sole-original-success",originals.length===1&&same(originals,batch.completed_targets)&&success.position===1&&success.module===first.module&&success.module===newTuple.module);
 c("exact-admission-source",root.source_actual===first.source_git_blob&&root.object_bytes===success.object_bytes&&newTuple.source_sha256===success.source_sha256&&newTuple.object_sha256===success.object_sha256);
 c("accepted-prefix-metadata",same(j("root_authority/original648_accepted_prefix_metadata.json"),originals));
 c("success-wrapper",same(j("root_authority/original648_success_target_wrapper.json"),success));
 c("original-builder-byte-identity",id("root_authority/original648_success_builder_receipt.json").sha256===success.original_builder_receipt.sha256&&id("root_authority/original648_success_builder_receipt.json").bytes===3377);
 c("original-builder-object",same(j("root_authority/original648_success_builder_receipt.json"),success.original_builder_result));
 c("receipt-defining-serializer",files["evidence/original_trusted_build.py.txt"].includes("json.dump(value, f, indent=2)")&&!files["evidence/original_trusted_build.py.txt"].includes("sort_keys"));
 c("original-success-postbindings",success.accepted_catalog_unchanged===679&&success.selected_accepted_pairs===346&&success.accepted_inputs_sources_tools_predecessors_unchanged===true&&success.automatic_retry===false);
 c("original-success-source-audits",success.source_sha256===first.source_sha256&&same(success.expected_audits,first.expected_audits));
 c("original-success-job",same(success.new_job,{GITHUB_RUN_ID:"52137135251",GITHUB_RUN_ATTEMPT:"1",GITHUB_SHA:root.candidate,GITHUB_REF_NAME:"ci/ffba-middle-fifteen-native648-20261223"}));
 c("admitted-summary",summary.ordinal===680&&summary.module===success.module&&summary.source_bytes===first.source_bytes&&summary.source_sha256===success.source_sha256&&summary.object_bytes===success.object_bytes&&summary.object_sha256===success.object_sha256&&same(summary.audits,success.expected_audits)&&same(summary.original_builder_receipt,success.original_builder_receipt));
 const failed=acceptance.failed_target;
 c("failed-second-preserved",same(failed,batch.active_target)&&failed.position===2&&failed.module===root.failed_module&&failed.module===plan.targets[1].module&&failed.source_sha256===plan.targets[1].source_sha256&&failed.status==="FAILED_OR_INCOMPLETE_ORIGINAL_EVIDENCE_RETAINED");
 c("failed-no-acceptance",failed.original_builder_result.passed===false&&failed.original_builder_result.steps.length===1&&failed.original_builder_result.steps[0].name==="compile"&&failed.original_builder_result.steps[0].exit_code===1);
 c("original-attempt-order",same(batch.builder_targets,plan.targets.slice(0,2).map(t=>t.module)));
 c("unattempted44",same(acceptance.unattempted_targets,plan.targets.slice(2).map(t=>t.module))&&root.unattempted_targets===44);
 c("fixed-selection-counts",selected.length===347&&spec.selected_pairs===347&&spec.selected_source_object_members===694&&spec.selected_pair_bytes===278963820&&spec.selected_total_bytes===839380398&&spec.opened_member_body_limit===695);
 c("closure-schema",closure.schema==="p196-native649-current680-accepted-closure/v1"&&closure.current_authority===680&&closure.maximum_ordinal===680&&closure.accepted_pairs===347&&closure.pairs.length===347);
 c("closure-rows",same(selected.map(r=>({ordinal:r.ordinal,module:r.module,imports:r.imports,source_sha256:r.source_sha256,object_sha256:r.object_sha256})),closure.pairs));
 c("archive-observations-unclaimed",spec.member_identity.mode==="UNIQUE_CANONICAL_REVIEWED_WORK_SUFFIXES_WITH_ONE_COMMON_ARCHIVE_PREFIX"&&spec.member_identity.full_zip_prefix_observed===false&&spec.member_identity.crc32_observed===false&&spec.member_identity.archive_modes_observed===false);
 const g=spec.guards;
 c("whole-archive-limits",g.max_archive_members===10000&&g.max_archive_expanded_bytes===1212935364&&g.max_accepted_source_or_object_member_bytes===67108864&&g.runtime_archive_exact_size_exception===560416578);
 c("transport-disk",g.transport_disk_free_minimum_bytes===1212935364+839380398+64*1024*1024);
 c("guard-shape",g.all_archive_member_names_canonical_and_unique===true&&g.all_archive_member_types_regular_or_directory===true&&g.encrypted_members_allowed===false&&g.fresh_work===true&&g.no_symlink_ancestry===true&&g.no_overwrite===true&&g.partial_evidence_retained===true&&g.original_proof_or_intake_reexecution===false);
 const priorBy=new Map(prior.map(r=>[r.module,r])),all=new Set(),dest=new Set(),suffixes=new Set(),groups={};
 let previousOrdinal=0,total=0;
 function canonicalPath(p){return typeof p==="string"&&p.length>0&&!p.startsWith("/")&&!p.includes("\\")&&!p.includes("\0")&&p.split("/").every(x=>x&&x!=="."&&x!=="..");}
 for(const row of selected){
  const tag=String(row.ordinal),a=authority.get(row.module),isNew=row.ordinal===680,origin=isNew?success:priorBy.get(row.module),base="p196_native648_middle_fifteen/lean";
  c("selected-order:"+tag,Number.isInteger(row.ordinal)&&row.ordinal>previousOrdinal&&row.ordinal<=680&&!all.has(row.module)&&a?.ordinal===row.ordinal);previousOrdinal=row.ordinal;all.add(row.module);
  for(const k of ["module","imports","source_sha256","object_sha256"])c("selected-current:"+tag+":"+k,same(row[k],a?.[k]));
  c("selected-route:"+tag,row.original_location===base&&row.provenance===(isNew?"ORIGINAL648_ACCEPTED_SUCCESS_PREFIX":"ORIGINAL648_SELECTED346_STAGED_INPUT"));
  groups[row.provenance]=(groups[row.provenance]||0)+1;
  if(isNew){
   c("new680-plan-imports",same(first.direct_imports,row.imports)&&first.source_sha256===row.source_sha256&&success.object_sha256===row.object_sha256);
   const br=success.original_builder_result,cmd=br.steps[0].command;
   c("new680-byte-paths",br.passed===true&&br.source_unchanged===true&&cmd[cmd.length-3]==="-o"&&cmd[cmd.length-1]==="/home/runner/work/_temp/"+base+"/"+row.module.replaceAll(".","/")+".lean"&&cmd[cmd.length-2]===cmd[cmd.length-1].slice(0,-5)+".olean"&&success.object_path===cmd[cmd.length-2]);
  } else for(const k of ["ordinal","module","imports","source_sha256","object_sha256"])c("literal-prior346:"+tag+":"+k,same(row[k],origin?.[k]));
  for(const [kind,ext] of [["source",".lean"],["object",".olean"]]){
   const m=row[kind],relative=row.module.replaceAll(".","/")+ext,size=isNew?(kind==="source"?first.source_bytes:success.object_bytes):origin?.[kind].bytes;
   c("relative:"+tag+":"+kind,m.relative===relative&&canonicalPath(relative)&&!dest.has(relative));dest.add(relative);
   c("suffix:"+tag+":"+kind,m.archive_suffix===base+"/"+relative&&m.original_absolute_path==="/home/runner/work/_temp/"+base+"/"+relative&&canonicalPath(m.archive_suffix)&&!suffixes.has(m.archive_suffix));suffixes.add(m.archive_suffix);
   c("bytes:"+tag+":"+kind,m.bytes===size&&Number.isInteger(size)&&size>0&&size<=67108864);
   c("digest:"+tag+":"+kind,m.sha256===row[kind+"_sha256"]&&/^[0-9a-f]{64}$/.test(m.sha256));
   c("mode:"+tag+":"+kind,m.mode==="0444"&&m.mode_semantics==="COPIED_DESTINATION_ONLY_NOT_AN_ARCHIVE_MODE_PIN");
   c("unobserved:"+tag+":"+kind,m.full_archive_member===null&&m.crc32===null&&m.archive_mode===null);
   total+=size;
  }
 }
 c("exact-provenance-groups",same(groups,{ORIGINAL648_SELECTED346_STAGED_INPUT:346,ORIGINAL648_ACCEPTED_SUCCESS_PREFIX:1})&&same(groups,spec.selected_groups));
 c("exact-old346-plus680",all.size===347&&prior.every(r=>all.has(r.module))&&all.has(newTuple.module)&&!all.has(failed.module)&&!acceptance.unattempted_targets.some(x=>all.has(x)));
 c("proof-byte-total",total===278963820&&dest.size===694&&suffixes.size===694);
 const seen=new Set();
 for(const row of selected){for(const dep of row.imports)if(dep.startsWith("P196."))c("accepted-import-order:"+row.ordinal+":"+dep,seen.has(dep));seen.add(row.module);}
 c("161-and154-retained",selected.some(r=>r.ordinal===161&&r.module==="P196.UniformCapLeftTailDynamics.ShiftedPrefixCarryLifts")&&selected.some(r=>r.ordinal===154&&r.module==="P196.UniformCapLeftTailDynamics.ShiftedZeroPrefix"));
 const runtime=spec.auxiliary_runtime_archive,rs="p196_native648_original647_copy346/runtime/P196_Completion36_Runtime_51818078399.zip";
 c("runtime-complete",runtime.archive_suffix===rs&&runtime.original_absolute_path==="/home/runner/work/_temp/"+rs&&runtime.relative==="runtime/P196_Completion36_Runtime_51818078399.zip"&&runtime.bytes===560416578&&runtime.sha256==="52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38"&&runtime.mode==="0444");
 c("runtime-unobserved",runtime.full_archive_member===null&&runtime.crc32===null&&runtime.archive_mode===null&&runtime.mode_semantics==="COPIED_DESTINATION_ONLY_NOT_AN_ARCHIVE_MODE_PIN");
 c("runtime-historical-identity",runtime.original_artifact_id===17860608186&&runtime.original_run_id===51818078399);
 c("runtime-plan",same(plan.providers.map(r=>r.id),["original647"])&&plan.providers[0].runtime_archive.relative===runtime.relative&&plan.providers[0].runtime_archive.bytes===runtime.bytes&&plan.providers[0].runtime_archive.sha256===runtime.sha256&&runtime.archive_suffix===plan.paths.provider_work_children.original647+"/"+runtime.relative);
 const savedProvider=j("root_authority/original648_provider_projection.json"),savedRuntime=j("root_authority/original648_runtime_projection.json");
 for(const [k,v]of Object.entries(plan.providers[0].receipt_expected))c("saved-provider:"+k,typeof savedProvider[k]===typeof v&&same(savedProvider[k],v));
 for(const k of plan.providers[0].zero_counters)c("saved-provider-zero:"+k,Number.isInteger(savedProvider[k])&&savedProvider[k]===0);
 c("saved-provider-job",same(savedProvider.new_job,success.new_job));
 c("saved-runtime",savedRuntime.status==="PASS_EXISTING_RUNTIME_RESTORED_WITHOUT_TOOL_EXECUTION"&&savedRuntime.runtime_archive_path===runtime.original_absolute_path&&savedRuntime.zip_bytes===560416578&&savedRuntime.zip_sha256===runtime.sha256&&savedRuntime.download_attempts===0&&savedRuntime.compiler_calls===0&&savedRuntime.checker_calls===0);
 c("total-selected-bytes",total+runtime.bytes===839380398);
 const targets=j("scope/remaining45_targets_metadata.json").targets,pending=new Map(targets.map(t=>[t.module,t])),reached=new Set(),pseen=new Set();
 function walk(mod){if(reached.has(mod))return;const a=authority.get(mod);c("reachable-known:"+mod,!!a);if(!a)return;reached.add(mod);for(const dep of a.imports)if(dep.startsWith("P196."))walk(dep);}
 for(const t of targets){c("pending-not-accepted:"+t.position,!authority.has(t.module));for(const dep of t.direct_imports){if(pending.has(dep))c("pending-order:"+t.position+":"+dep,pseen.has(dep));else if(dep.startsWith("P196."))walk(dep);}pseen.add(t.module);}
 c("exact-recursive-closure",reached.size===347&&selected.every(r=>reached.has(r.module)));
 c("remaining45-scope",targets.length===45&&targets.reduce((n,t)=>n+t.theorem_body_count,0)===493&&targets.reduce((n,t)=>n+t.expected_audits.length,0)===294&&targets.reduce((n,t)=>n+t.source_bytes,0)===1136271);
 targets.forEach((t,i)=>{c("remaining-module-order:"+i,t.module===plan.targets[i+1].module&&same(t.direct_imports,plan.targets[i+1].direct_imports));if(i>0)c("remaining44-literal-source:"+i,t.source_sha256===plan.targets[i+1].source_sha256&&t.source_bytes===plan.targets[i+1].source_bytes&&t.source_git_blob===plan.targets[i+1].source_git_blob);c("remaining-audits:"+i,same(t.expected_audits,plan.targets[i+1].expected_audits));});
 c("Ten-repair-imports",same(files["scope/Ten_repair_source.lean"].split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7).trim()),targets[0].direct_imports));
 c("Ten-repair-bound",same(id("scope/Ten_repair_source.lean"),{bytes:targets[0].source_bytes,sha256:targets[0].source_sha256,git_blob:targets[0].source_git_blob})&&j("scope/Ten_Cap99_report.json").subject.git_blob===targets[0].source_git_blob);
 function inverseCheck(path,beforePath,afterPath){
  const d=j(path),b=files[beforePath],a=files[afterPath];c("delta-before:"+path,same(d.before,id(beforePath)));c("delta-after:"+path,same(d.after,id(afterPath)));
  let forward=b,inverse=a;
  for(const [i,e]of [...(d.edits||d.text_edits)].entries()){c("delta-old-interval:"+path+":"+i,b.slice(e.before_offset,e.before_offset+e.before.length)===e.before);c("delta-new-interval:"+path+":"+i,a.slice(e.after_offset,e.after_offset+e.after.length)===e.after);}
  for(const e of [...(d.edits||d.text_edits)].reverse()){forward=forward.slice(0,e.before_offset)+e.after+forward.slice(e.before_offset+e.before.length);inverse=inverse.slice(0,e.after_offset)+e.before+inverse.slice(e.after_offset+e.after.length);}
  c("whole-forward:"+path,forward===a);c("whole-inverse:"+path,inverse===b);
 }
 inverseCheck("source_delta.json","history/copy_original647_selected346.py","copy_original648_selected347.py");
 inverseCheck("specification_delta.json","history/copy647_spec.json","copy648_spec.json");
 inverseCheck("consumer_delta.json","history/Copy346_consumer.json","consumer_contract.json");
 function funcs(s){const matches=[...s.matchAll(/^def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)],out={};matches.forEach((m,i)=>{const end=i+1<matches.length?matches[i+1].index:s.indexOf('if __name__ == "__main__":',m.index);out[m[1]]=s.slice(m.index,end<0?s.length:end);});return out;}
 const oldFunctions=funcs(previous),newFunctions=funcs(source);
 c("12-functions",Object.keys(oldFunctions).length===12&&Object.keys(newFunctions).length===12);
 for(const name of ["require","sha","encoded","file_sha","canonical_local","member_name","read_pinned_json","safe_error"])c("literal-utility:"+name,newFunctions[name]===oldFunctions[name]);
 c("member-helper-only-cap",newFunctions.copy_selected_member.replace('<= 695, "Selected body-open cap"','<= 693, "Selected body-open cap"')===oldFunctions.copy_selected_member);
 c("main-only-entry",newFunctions.main.replace("return copy648(packet, work)","return copy647(packet, work)")===oldFunctions.main);
 c("current-spec-sha",source.includes('SPEC_SHA = "'+id("copy648_spec.json").sha256+'"'));
 c("current-core-sha",source.includes('CORE_SHA = "'+id("core680.json").sha256+'"'));
 c("literal-downloader",id("historical_inventory_downloader.py").sha256==="904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb");
 const driver=newFunctions.copy648;
 const positions=['spec, selected, helper = verify_inputs(packet)','receipt["transport_disk_free_before"]','token = os.environ.get','module_spec.loader.exec_module(module)','status = module.download_artifact('].map(s=>driver.indexOf(s));
 c("input-checks-before-network",positions.every((v,i)=>v>=0&&(i===0||v>positions[i-1])));
 c("single-download-entry",(source.match(/module\.download_artifact\(/g)||[]).length===1);
 c("zip-filename",driver.includes('download = work / "P196_Original648_52137135251.zip"'));
 c("only-selected-body-open",(source.match(/archive\.open\(/g)||[]).length===1&&!/\b(?:extractall|extract|subprocess|eval|exec)\s*\(/.test(source));
 for(const fragment of ['require(len(infos) <= 10000','member_name(info.filename)','require(not (info.flag_bits & 1)','stat.S_IFMT(info.external_attr >> 16)','require(info.filename not in names','expanded += info.file_size','require(expanded <= MAX_ARCHIVE_EXPANDED','require(len(matches) == 1','require(current_prefix == prefix','require(len(resolved) == 695','file_sha(download) == ARTIFACT_SHA'])c("retained-archive-guard:"+fragment,driver.includes(fragment));
 c("fresh-disjoint-work",newFunctions.main.includes('require(not work.exists() and work.parent.is_dir()')&&newFunctions.main.includes('packet not in work.parents and work not in packet.parents')&&newFunctions.main.includes('work.mkdir(mode=0o700)'));
 for(const key of consumer.zero_counters)c("zero-counter-literal:"+key,(source.match(new RegExp('"'+key+'": 0\\b','g'))||[]).length===1&&!new RegExp('receipt\\["'+key+'"\\]\\s*(?:\\+=|-=|\\*=|/=|=(?!=))').test(source));
 c("consumer-code-pin",same(consumer.script_identity,id("copy_original648_selected347.py"))&&same(consumer.specification_identity,id("copy648_spec.json")));
 c("consumer-files",consumer.script==="copy_original648_selected347.py"&&consumer.specification==="copy648_spec.json"&&consumer.receipt_file==="copy648_receipt.json"&&consumer.members_file==="selected347_members.json"&&consumer.members_sha256_field==="selected347_manifest_sha256");
 c("consumer-cardinality",consumer.receipt_expected.copied_pairs===347&&consumer.receipt_expected.copied_source_files===347&&consumer.receipt_expected.copied_object_files===347&&consumer.receipt_expected.selected_pair_bytes===278963820&&consumer.receipt_expected.selected_bytes===839380398&&consumer.receipt_expected.opened_archive_member_bodies===695);
 c("consumer-authority",consumer.receipt_expected.provider_authority_count===680&&consumer.receipt_expected.core680_sha256===id("core680.json").sha256&&consumer.receipt_expected.copy_spec_sha256===id("copy648_spec.json").sha256);
 c("consumer-artifact",consumer.receipt_expected.artifact_id===17987247822&&consumer.receipt_expected.artifact_run_id===52137135251&&consumer.receipt_expected.artifact_head===root.candidate&&consumer.receipt_expected.expected_zip_bytes===1212935364&&consumer.receipt_expected.expected_zip_sha256===spec.artifact.sha256&&consumer.receipt_expected.actual_zip_sha256===spec.artifact.sha256);
 c("consumer-no-acceptance",consumer.receipt_expected.new_acceptance_claim===false&&consumer.receipt_expected.ready_for_new_proof_gate===false&&consumer.receipt_expected.original648_gate_or_intake_reexecuted===false);
 c("consumer-runtime",same(consumer.runtime_archive,runtime)&&consumer.pair_hashes_are_nested===true&&consumer.flat_source_object_hashes_in_emitted_pair===false);
 c("consumer-failure",consumer.failure.caught_status==="FAILED_COPY_PARTIAL_EVIDENCE_RETAINED"&&consumer.failure.return_code===2&&consumer.failure.partial_manifest==="selected347_members.partial.json"&&consumer.failure.partial_files_retained===true);
 c("failure-driver",driver.includes('except BaseException as error:')&&driver.includes('(work / "selected347_members.partial.json").write_bytes(encoded(copied))')&&driver.includes('(work / "copy648_receipt.json").write_bytes(encoded(receipt))'));
 c("current-source-identity-names",!source.includes("ORIGINAL648_SELECTED345")&&!source.includes("P196_Original648_52127067577")&&source.includes("ORIGINAL648_SELECTED346_STAGED_INPUT"));
 const guard=j("transport_bound_authorization.json").native_guards;
 c("native-resources-literal",same(guard,{rlimit_as_bytes:8589934592,rlimit_cpu_seconds:1200,subprocess_wall_timeout_seconds:1200,max_heartbeats:4000000,cpus:1,unchanged:true}));
 return {schema:"p196-copy347-current-author-static-validation/v1",status:rows.every(r=>r.pass)?"PASS":"FAIL",checks:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,rows,limits:"Pure JavaScript identity, data, inverse and source-text validation. No Python AST/subject/provider/compiler/checker/archive/original endpoint/ref execution. Prior peer and intake counts are not added."};
}
