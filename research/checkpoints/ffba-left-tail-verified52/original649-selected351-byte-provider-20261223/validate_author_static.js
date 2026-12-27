function validateCopy351(files,H) {
 const rows=[],identities={},canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const c=(id,pass,detail=null)=>rows.push({id,pass:!!pass,...(detail===null?{}:{detail})});
 const j=p=>JSON.parse(files[p]),id=p=>identities[p]||(identities[p]=H.id(files[p]));
 const pin=(p,w)=>c("pin:"+p,same(id(p),{bytes:w.bytes,sha256:w.sha256,git_blob:w.git_blob}));
 const spec=j("copy649_spec.json"),core=j("core684.json"),priorCore=j("history/core680.json"),selected=j("selected351_pairs.json"),prior=j("prior_selected347_pairs.json"),closure=j("accepted351_closure.json"),plan=j("original649_target_plan.json"),catalog=j("original649_provider_catalog.json"),root=j("root_authority/original649_root_intake.json"),batch=j("root_authority/original649_batch_projection.json"),acceptance=j("original649_acceptance_projection.json"),consumer=j("consumer_contract.json"),artifact=j("retained_artifact_metadata.json"),source=files["copy_original649_selected351.py"],previous=files["history/copy_original648_selected347.py"];
 c("schema",spec.schema==="p196-original649-selected351-byte-provider-spec/v1");
 c("inactive",spec.status==="INACTIVE_METADATA_ONLY_NOT_EXECUTED"&&consumer.status==="INACTIVE_NOT_EXECUTED");
 for(const [p,w]of Object.entries(spec.input_pins)){c("input-exists:"+p,typeof files[p]==="string");pin(p,w);}
 c("raw-console-author-only",!Object.keys(spec.input_pins).some(p=>/saved.*console|\.log$/.test(p))&&spec.original.raw_saved_console_scope==="AUTHOR_EVIDENCE_ONLY_EXCLUDED_FROM_PROVIDER_INPUT_PINS");
 c("all684",core.accepted_count===684&&core.pairs.length===684);
 c("all680",priorCore.accepted_count===680&&priorCore.pairs.length===680);
 core.pairs.slice(0,680).forEach((r,i)=>c("prior-position:"+(i+1),same(r,priorCore.pairs[i])));
 const authority=new Map(core.pairs.map((r,i)=>[r.module,{ordinal:i+1,...r}]));
 c("unique-authority",authority.size===684);
 c("current-core",id("core684.json").git_blob==="65ed66b018e5ee57600411f362fed24187d68bf5"&&id("core684.json").sha256==="63da406ae70fd757d342bcb34b289c130b06819a5d5977902b857eef07325920");
 c("previous-core",id("history/core680.json").git_blob==="a1f4f86006bbf4e989fd8ccf421cfb1d5ceb88fc");
 c("authority-spec",same(spec.authority,{accepted_count:684,core_sha256:id("core684.json").sha256,accepted_publication:"236a85270454c8641df380040fe6d8ddaf8f0a79",accepted_tree:"02720ca63a4f9a85cd4818eb141bdb8ab2d9820e"}));
 const pub=j("root_authority/publication_commit.json");
 c("published-base",pub.sha===spec.authority.accepted_publication&&pub.tree.sha===spec.authority.accepted_tree);
 c("published-sole-parent",pub.parents.length===1&&pub.parents[0].sha==="f5c6a097b144d96a12b9b91a9961a6d97688cc93");
 c("root91",root.schema==="p196-root-original649-intake/v1"&&root.status==="PASS_FOUR_NEW_COMPILED_KERNEL_CHECKED_PREFIX"&&root.checks===91&&root.passed===91&&root.failed===0);
 const checkNames=j("root_authority/expected_intake_check_names.json");
 c("root91-name-order",same(root.rows.map(r=>r.id),checkNames)&&checkNames.length===91&&new Set(checkNames).size===91);
 root.rows.forEach((r,i)=>c("root-adopted-outcome:"+i,r.pass===true));
 c("root-admitted",root.previous_accepted===680&&root.admitted_count===4&&same(root.admitted.map(x=>x.ordinal),[681,682,683,684])&&same(root.admitted.map(x=>x.tuple),core.pairs.slice(680)));
 c("root-original-closed",root.original_endpoint==="CLOSED_AFTER_ONE_ACQUISITION"&&root.whole_batch_success===false);
 c("root-run-job-head",root.run===52146874917&&root.job===161248466365&&root.candidate==="61dea6fa3ac03fcddb709689cb3efe51a3584380");
 c("core-lineage",core.previous_accepted_count===680&&core.previous_core_sha256===id("history/core680.json").sha256);
 c("core-intake-binding",core.root_original_intake_sha256===id("root_authority/original649_root_intake.json").sha256);
 c("core-prefix-only",core.new_original_batch_complete===false&&core.new_original_success_prefix_count===4&&core.new_original_run_id===52146874917);
 c("batch-scope",batch.schema==="p196-native649-ordered-target-original/v1"&&batch.status==="FAILED_OR_INCOMPLETE_BATCH_PREFIX_EVIDENCE_RETAINED"&&batch.accepted_catalog_unchanged===680&&batch.selected_accepted_pairs===347&&batch.provider_union_pairs===347);
 c("batch-input-postbindings",batch.all347_and45_sources_tools_and_verified_prefix_unchanged===true&&batch.all347_provider_pairs_runtime_zip_and_receipts_unchanged===true&&batch.automatic_catalog_append===false&&batch.builder_call_attempts===5);
 c("projection-digest",core.new_original_batch_receipt_scope==="SAVED_TERMINAL_CONSOLE_PROJECTION"&&core.new_original_batch_receipt_sha256===id("root_authority/original649_batch_projection.json").sha256);
 c("artifact-result-digest-distinct",core.new_original_result_declared_sha256===batch.original_result_sha256&&batch.original_result_sha256!==id("root_authority/original649_batch_projection.json").sha256&&spec.original.artifact_result_body_acquired===false);
 c("batch-old-core",batch.core_sha256===id("history/core680.json").sha256);
 c("acceptance-schema",acceptance.schema==="p196-original649-accepted684-provider-metadata-projection/v1"&&acceptance.status==="ACCEPTED_EXACT_FOUR_ORIGINAL_PREFIX_MODULES_ONLY");
 c("acceptance-intake",same(acceptance.root_intake,id("root_authority/original649_root_intake.json")));
 c("acceptance-counts",acceptance.previous_accepted_count===680&&acceptance.accepted_count===684&&same(acceptance.accepted_ordinals,[681,682,683,684])&&acceptance.whole_batch_passed===false&&acceptance.whole_batch_acceptance===false);
 c("acceptance-new-tuples",same(acceptance.new_pairs,core.pairs.slice(680))&&acceptance.accepted_prefix_unchanged===true);
 c("acceptance-original",acceptance.run===root.run&&acceptance.job===root.job&&acceptance.original_candidate===root.candidate&&acceptance.attempt===1&&acceptance.original_endpoint_state===root.original_endpoint);
 c("artifact-three-bindings",same(artifact,root.artifact)&&same(artifact,acceptance.original_artifact)&&same(artifact,j("root_authority/original649_artifact_metadata_response.json").artifacts[0]));
 c("artifact-exact",artifact.id===17991270946&&artifact.size_in_bytes===1238610005&&artifact.digest==="sha256:833101cd629e3e4aa1cd90b7f125c31794960b46f30a0d899315bf5d925a045c");
 c("artifact-saved-run",artifact.workflow_run.id===root.run&&artifact.workflow_run.head_sha===root.candidate&&artifact.workflow_run.head_branch==="ci/ffba-middle-fifteen-native649-20261223");
 c("artifact-spec",same(spec.artifact,{id:artifact.id,size_in_bytes:artifact.size_in_bytes,sha256:artifact.digest.slice(7),workflow_run:artifact.workflow_run}));
 c("plan45",plan.accepted_catalog_unchanged===680&&plan.targets.length===45&&plan.targets.reduce((n,t)=>n+t.theorem_body_count,0)===493&&plan.targets.reduce((n,t)=>n+t.expected_audits.length,0)===294&&plan.targets.reduce((n,t)=>n+t.source_bytes,0)===1136271);
 c("batch-plan",batch.plan_sha256===id("original649_target_plan.json").sha256&&batch.provider_catalog_sha256===id("original649_provider_catalog.json").sha256&&batch.closure_sha256===plan.authority.closure_sha256);
 c("actual-staging-root",plan.paths.new_target_work_child==="p196_native649_middle_fifteen"&&plan.paths.accepted_staging==="lean"&&same(plan.paths.provider_work_children,{original648:"p196_native649_original648_copy347"}));
 const workflow=files["evidence/original_workflow.yml.txt"],harness=files["evidence/original_run_new_targets.py.txt"];
 for(const r of ["p196_native649_middle_fifteen","p196_native649_original648_copy347"])c("actual-retention:"+r,workflow.includes("            $"+"{{ runner.temp }}/"+r+"\n"));
 c("actual-compression-retention",workflow.includes("          compression-level: 0\n")&&workflow.includes("          include-hidden-files: true\n"));
 for(const s of ['        root = work / "lean"\n','                copy_new(Path(origins[row["module"]][kind + "_path"]), root / relative)\n','        report["staged_pairs_before"] = inspect_pairs(root, pairs)\n','        require(actual_staged == expected_staged and len(actual_staged) == 694,\n'])c("actual-staging-fragment:"+s.trim(),harness.split(s).length===2);
 c("catalog347",catalog.union_pairs===347&&catalog.selected_pairs===347&&catalog.current_tuple_authority===680&&same(catalog.excluded_superset_modules,[])&&same(Object.keys(catalog.providers),["original648"]));
 c("prior347",prior.length===347&&same(prior,[...catalog.providers.original648].sort((a,b)=>a.ordinal-b.ordinal))&&prior.reduce((n,r)=>n+r.source.bytes+r.object.bytes,0)===278963820);
 c("plan-provider",plan.provider_catalog.sha256===id("original649_provider_catalog.json").sha256&&plan.provider_catalog.pairs===347&&plan.provider_catalog.selected_pairs===347&&plan.provider_catalog.selected_bytes===278963820&&same(plan.provider_catalog.provider_ids,["original648"]));
 const originals=acceptance.successful_targets;
 c("four-original-successes",originals.length===4&&same(originals,batch.completed_targets)&&same(originals.map(x=>x.position),[1,2,3,4])&&same(originals.map(x=>x.module),plan.targets.slice(0,4).map(x=>x.module))&&same(originals.map(x=>x.module),core.pairs.slice(680).map(x=>x.module)));
 c("accepted-prefix-metadata",same(j("root_authority/original649_accepted_prefix_metadata.json"),originals));
 c("receipt-defining-serializer",files["evidence/original_trusted_build.py.txt"].includes("json.dump(value, f, indent=2)")&&!files["evidence/original_trusted_build.py.txt"].includes("sort_keys"));
 for(let k=0;k<4;k++){
  const success=originals[k],summary=acceptance.accepted_success_summaries[k],first=plan.targets[k],newTuple=core.pairs[680+k],admitted=root.admitted[k],tag=String(k+1),receipt="root_authority/original649_success"+tag+"_builder_receipt.json";
  c("exact-admission-source:"+tag,admitted.source_actual===first.source_git_blob&&admitted.source_bytes===first.source_bytes&&admitted.object_bytes===success.object_bytes&&newTuple.source_sha256===success.source_sha256&&newTuple.object_sha256===success.object_sha256&&same(admitted.audits,success.expected_audits)&&same(admitted.original_receipt,success.original_builder_receipt));
  c("original-builder-byte-identity:"+tag,id(receipt).sha256===success.original_builder_receipt.sha256&&same(j(receipt),success.original_builder_result));
  c("original-success-postbindings:"+tag,success.accepted_catalog_unchanged===680&&success.selected_accepted_pairs===347&&success.accepted_inputs_sources_tools_predecessors_unchanged===true&&success.automatic_retry===false);
  c("original-success-source-audits:"+tag,success.source_sha256===first.source_sha256&&same(success.expected_audits,first.expected_audits));
  c("original-success-job:"+tag,same(success.new_job,{GITHUB_RUN_ID:"52146874917",GITHUB_RUN_ATTEMPT:"1",GITHUB_SHA:root.candidate,GITHUB_REF_NAME:"ci/ffba-middle-fifteen-native649-20261223"}));
  c("admitted-summary:"+tag,summary.ordinal===681+k&&summary.module===success.module&&summary.source_bytes===first.source_bytes&&summary.source_sha256===success.source_sha256&&summary.object_bytes===success.object_bytes&&summary.object_sha256===success.object_sha256&&same(summary.audits,success.expected_audits)&&same(summary.original_builder_receipt,success.original_builder_receipt));
 }
 const failed=acceptance.failed_target;
 c("failed-fifth-preserved",same(failed,batch.active_target)&&failed.position===5&&failed.module===root.failed_module&&failed.module===plan.targets[4].module&&failed.source_sha256===plan.targets[4].source_sha256&&failed.status==="FAILED_OR_INCOMPLETE_ORIGINAL_EVIDENCE_RETAINED");
 c("failed-no-acceptance",failed.original_builder_result.passed===false&&failed.original_builder_result.steps.length===1&&failed.original_builder_result.steps[0].name==="compile"&&failed.original_builder_result.steps[0].exit_code===1);
 c("failed-builder-receipt",same(j("root_authority/original649_failed5_builder_receipt.json"),failed.original_builder_result)&&id("root_authority/original649_failed5_builder_receipt.json").sha256===failed.original_builder_receipt.sha256);
 c("original-attempt-order",same(batch.builder_targets,plan.targets.slice(0,5).map(t=>t.module)));
 c("unattempted40",same(acceptance.unattempted_targets,plan.targets.slice(5).map(t=>t.module))&&root.unattempted_targets===40);
 c("fixed-selection-counts",selected.length===351&&spec.selected_pairs===351&&spec.selected_source_object_members===702&&spec.selected_pair_bytes===284616411&&spec.selected_total_bytes===845032989&&spec.opened_member_body_limit===703);
 c("closure-schema",closure.schema==="p196-native650-current684-accepted-closure/v1"&&closure.current_authority===684&&closure.maximum_ordinal===684&&closure.accepted_pairs===351&&closure.pairs.length===351);
 c("closure-rows",same(selected.map(r=>({ordinal:r.ordinal,module:r.module,imports:r.imports,source_sha256:r.source_sha256,object_sha256:r.object_sha256})),closure.pairs));
 c("archive-observations-unclaimed",spec.member_identity.mode==="UNIQUE_CANONICAL_REVIEWED_WORK_SUFFIXES_WITH_ONE_COMMON_ARCHIVE_PREFIX"&&spec.member_identity.full_zip_prefix_observed===false&&spec.member_identity.crc32_observed===false&&spec.member_identity.archive_modes_observed===false);
 const g=spec.guards;
 c("whole-archive-limits",g.max_archive_members===10000&&g.max_archive_expanded_bytes===1238610005&&g.max_accepted_source_or_object_member_bytes===67108864&&g.runtime_archive_exact_size_exception===560416578);
 c("transport-disk",g.transport_disk_free_minimum_bytes===1238610005+845032989+64*1024*1024);
 c("guard-shape",g.all_archive_member_names_canonical_and_unique===true&&g.all_archive_member_types_regular_or_directory===true&&g.encrypted_members_allowed===false&&g.fresh_work===true&&g.no_symlink_ancestry===true&&g.no_overwrite===true&&g.partial_evidence_retained===true&&g.original_proof_or_intake_reexecution===false);
 const priorBy=new Map(prior.map(r=>[r.module,r])),successBy=new Map(originals.map((r,i)=>[r.module,{wrapper:r,plan:plan.targets[i],ordinal:681+i}])),all=new Set(),dest=new Set(),suffixes=new Set(),groups={};
 let previousOrdinal=0,total=0;
 function canonicalPath(p){return typeof p==="string"&&p.length>0&&!p.startsWith("/")&&!p.includes("\\")&&!p.includes("\0")&&p.split("/").every(x=>x&&x!=="."&&x!=="..");}
 for(const row of selected){
  const tag=String(row.ordinal),a=authority.get(row.module),newEntry=successBy.get(row.module),isNew=!!newEntry,origin=isNew?newEntry.wrapper:priorBy.get(row.module),base="p196_native649_middle_fifteen/lean";
  c("selected-order:"+tag,Number.isInteger(row.ordinal)&&row.ordinal>previousOrdinal&&row.ordinal<=684&&!all.has(row.module)&&a?.ordinal===row.ordinal);previousOrdinal=row.ordinal;all.add(row.module);
  for(const k of ["module","imports","source_sha256","object_sha256"])c("selected-current:"+tag+":"+k,same(row[k],a?.[k]));
  c("selected-route:"+tag,row.original_location===base&&row.provenance===(isNew?"ORIGINAL649_ACCEPTED_SUCCESS_PREFIX":"ORIGINAL649_SELECTED347_STAGED_INPUT"));
  groups[row.provenance]=(groups[row.provenance]||0)+1;
  if(isNew){
   const first=newEntry.plan,success=origin;
   c("new-plan-imports:"+tag,row.ordinal===newEntry.ordinal&&same(first.direct_imports,row.imports)&&first.source_sha256===row.source_sha256&&success.object_sha256===row.object_sha256);
   const br=success.original_builder_result,cmd=br.steps[0].command;
   c("new-byte-paths:"+tag,br.passed===true&&br.source_unchanged===true&&cmd[cmd.length-3]==="-o"&&cmd[cmd.length-1]==="/home/runner/work/_temp/"+base+"/"+row.module.replaceAll(".","/")+".lean"&&cmd[cmd.length-2]===cmd[cmd.length-1].slice(0,-5)+".olean"&&success.object_path===cmd[cmd.length-2]);
  } else for(const k of ["ordinal","module","imports","source_sha256","object_sha256"])c("literal-prior347:"+tag+":"+k,same(row[k],origin?.[k]));
  for(const [kind,ext]of[["source",".lean"],["object",".olean"]]){
   const m=row[kind],relative=row.module.replaceAll(".","/")+ext,size=isNew?(kind==="source"?newEntry.plan.source_bytes:origin.object_bytes):origin?.[kind].bytes;
   c("relative:"+tag+":"+kind,m.relative===relative&&canonicalPath(relative)&&!dest.has(relative));dest.add(relative);
   c("suffix:"+tag+":"+kind,m.archive_suffix===base+"/"+relative&&m.original_absolute_path==="/home/runner/work/_temp/"+base+"/"+relative&&canonicalPath(m.archive_suffix)&&!suffixes.has(m.archive_suffix));suffixes.add(m.archive_suffix);
   c("bytes:"+tag+":"+kind,m.bytes===size&&Number.isInteger(size)&&size>0&&size<=67108864);
   c("digest:"+tag+":"+kind,m.sha256===row[kind+"_sha256"]&&/^[0-9a-f]{64}$/.test(m.sha256));
   c("mode:"+tag+":"+kind,m.mode==="0444"&&m.mode_semantics==="COPIED_DESTINATION_ONLY_NOT_AN_ARCHIVE_MODE_PIN");
   c("unobserved:"+tag+":"+kind,m.full_archive_member===null&&m.crc32===null&&m.archive_mode===null);
   total+=size;
  }
 }
 c("exact-provenance-groups",same(groups,{ORIGINAL649_SELECTED347_STAGED_INPUT:347,ORIGINAL649_ACCEPTED_SUCCESS_PREFIX:4})&&same(groups,spec.selected_groups));
 c("exact-old347-plus-four",all.size===351&&prior.every(r=>all.has(r.module))&&originals.every(r=>all.has(r.module))&&!all.has(failed.module)&&!acceptance.unattempted_targets.some(x=>all.has(x)));
 c("proof-byte-total",total===284616411&&dest.size===702&&suffixes.size===702);
 const seen=new Set();
 for(const row of selected){for(const dep of row.imports)if(dep.startsWith("P196."))c("accepted-import-order:"+row.ordinal+":"+dep,seen.has(dep));seen.add(row.module);}
 c("161-and154-retained",selected.some(r=>r.ordinal===161&&r.module==="P196.UniformCapLeftTailDynamics.ShiftedPrefixCarryLifts")&&selected.some(r=>r.ordinal===154&&r.module==="P196.UniformCapLeftTailDynamics.ShiftedZeroPrefix"));
 const runtime=spec.auxiliary_runtime_archive,rs="p196_native649_original648_copy347/runtime/P196_Completion36_Runtime_51818078399.zip";
 const sourceConstant=name=>{const m=source.match(new RegExp("^"+name+" = (.+)$","m"));return m?JSON.parse(m[1]):undefined;};
 const exactConstants={ARTIFACT_ID:artifact.id,ARTIFACT_BYTES:artifact.size_in_bytes,ARTIFACT_SHA:spec.artifact.sha256,CORE_SHA:id("core684.json").sha256,SPEC_SHA:id("copy649_spec.json").sha256,PAIR_BYTES:spec.selected_pair_bytes,MAX_TOTAL:spec.selected_total_bytes,MAIN_ROOT:plan.paths.new_target_work_child+"/lean",PRIOR_ROOT:plan.paths.new_target_work_child+"/lean",RUNTIME_SUFFIX:runtime.archive_suffix,ORIGINAL_HEAD:root.candidate,RUNTIME_BYTES:runtime.bytes,RUNTIME_SHA:runtime.sha256,DOWNLOADER_SHA:id("historical_inventory_downloader.py").sha256};
 for(const [name,value]of Object.entries(exactConstants))c("source-constant-metadata:"+name,sourceConstant(name)===value);
 c("source-plan-provider-root",source.includes('plan["paths"]["provider_work_children"] == {\n                "original648": "'+plan.paths.provider_work_children.original648+'"}'));
 c("source-workflow-retained-root",source.includes('for root in ("'+plan.paths.new_target_work_child+'", "'+plan.paths.provider_work_children.original648+'"):'));
 c("source-no-stale-copy346-root",!source.includes("p196_native649_original648_copy346"));
 c("source-runtime-consumer-root",sourceConstant("RUNTIME_SUFFIX")===consumer.runtime_archive.archive_suffix&&consumer.runtime_archive.archive_suffix===plan.paths.provider_work_children.original648+"/"+runtime.relative);
 c("source-expanded-bound",source.includes("MAX_ARCHIVE_EXPANDED = ARTIFACT_BYTES"));

 c("runtime-complete",runtime.archive_suffix===rs&&runtime.original_absolute_path==="/home/runner/work/_temp/"+rs&&runtime.relative==="runtime/P196_Completion36_Runtime_51818078399.zip"&&runtime.bytes===560416578&&runtime.sha256==="52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38"&&runtime.mode==="0444");
 c("runtime-unobserved",runtime.full_archive_member===null&&runtime.crc32===null&&runtime.archive_mode===null&&runtime.mode_semantics==="COPIED_DESTINATION_ONLY_NOT_AN_ARCHIVE_MODE_PIN");
 c("runtime-historical-identity",runtime.original_artifact_id===17860608186&&runtime.original_run_id===51818078399);
 c("runtime-plan",same(plan.providers.map(r=>r.id),["original648"])&&plan.providers[0].runtime_archive.relative===runtime.relative&&plan.providers[0].runtime_archive.bytes===runtime.bytes&&plan.providers[0].runtime_archive.sha256===runtime.sha256&&runtime.archive_suffix===plan.paths.provider_work_children.original648+"/"+runtime.relative);
 const savedProvider=j("root_authority/original649_provider_projection.json"),savedRuntime=j("root_authority/original649_runtime_projection.json");
 for(const [k,v]of Object.entries(plan.providers[0].receipt_expected))c("saved-provider:"+k,typeof savedProvider[k]===typeof v&&same(savedProvider[k],v));
 for(const k of plan.providers[0].zero_counters)c("saved-provider-zero:"+k,Number.isInteger(savedProvider[k])&&savedProvider[k]===0);
 c("saved-provider-job",same(savedProvider.new_job,originals[0].new_job));
 c("saved-runtime",savedRuntime.status==="PASS_EXISTING_RUNTIME_RESTORED_WITHOUT_TOOL_EXECUTION"&&savedRuntime.runtime_archive_path===runtime.original_absolute_path&&savedRuntime.zip_bytes===560416578&&savedRuntime.zip_sha256===runtime.sha256&&savedRuntime.download_attempts===0&&savedRuntime.compiler_calls===0&&savedRuntime.checker_calls===0);
 c("total-selected-bytes",total+runtime.bytes===845032989);
 const targets=j("scope/original649_remaining41_dependency_metadata.json").targets,pending=new Map(targets.map(t=>[t.module,t])),reached=new Set(),pseen=new Set();
 function walk(mod){if(reached.has(mod))return;const a=authority.get(mod);c("reachable-known:"+mod,!!a);if(!a)return;reached.add(mod);for(const dep of a.imports)if(dep.startsWith("P196."))walk(dep);}
 for(const t of targets){c("pending-not-accepted:"+t.position,!authority.has(t.module));for(const dep of t.direct_imports){if(pending.has(dep))c("pending-order:"+t.position+":"+dep,pseen.has(dep));else if(dep.startsWith("P196."))walk(dep);}pseen.add(t.module);}
 c("exact-recursive-closure",reached.size===351&&selected.every(r=>reached.has(r.module)));
 c("remaining41-original-scope",targets.length===41&&targets.reduce((n,t)=>n+t.theorem_body_count,0)===451&&targets.reduce((n,t)=>n+t.expected_audits.length,0)===268&&targets.reduce((n,t)=>n+t.source_bytes,0)===1055280);
 targets.forEach((t,i)=>c("remaining-original-row:"+i,same(t,plan.targets[i+4])));
 function inverseCheck(path,beforePath,afterPath){
  const d=j(path),b=files[beforePath],a=files[afterPath];c("delta-before:"+path,same(d.before,id(beforePath)));c("delta-after:"+path,same(d.after,id(afterPath)));
  let forward=b,inverse=a;
  for(const [i,e]of [...(d.edits||d.text_edits)].entries()){c("delta-old-interval:"+path+":"+i,b.slice(e.before_offset,e.before_offset+e.before.length)===e.before);c("delta-new-interval:"+path+":"+i,a.slice(e.after_offset,e.after_offset+e.after.length)===e.after);}
  for(const e of [...(d.edits||d.text_edits)].reverse()){forward=forward.slice(0,e.before_offset)+e.after+forward.slice(e.before_offset+e.before.length);inverse=inverse.slice(0,e.after_offset)+e.before+inverse.slice(e.after_offset+e.after.length);}
  c("whole-forward:"+path,forward===a);c("whole-inverse:"+path,inverse===b);
 }
 inverseCheck("source_delta.json","history/copy_original648_selected347.py","copy_original649_selected351.py");
 inverseCheck("specification_delta.json","history/copy648_spec.json","copy649_spec.json");
 inverseCheck("consumer_delta.json","history/Copy347_consumer.json","consumer_contract.json");
 function funcs(s){const matches=[...s.matchAll(/^def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)],out={};matches.forEach((m,i)=>{const end=i+1<matches.length?matches[i+1].index:s.indexOf('if __name__ == "__main__":',m.index);out[m[1]]=s.slice(m.index,end<0?s.length:end);});return out;}
 const oldFunctions=funcs(previous),newFunctions=funcs(source);
 c("12-functions",Object.keys(oldFunctions).length===12&&Object.keys(newFunctions).length===12);
 for(const name of ["require","sha","encoded","file_sha","canonical_local","member_name","read_pinned_json","safe_error"])c("literal-utility:"+name,newFunctions[name]===oldFunctions[name]);
 c("member-helper-only-cap",newFunctions.copy_selected_member.replace('<= 703, "Selected body-open cap"','<= 695, "Selected body-open cap"')===oldFunctions.copy_selected_member);
 c("main-only-entry",newFunctions.main.replace("return copy649(packet, work)","return copy648(packet, work)")===oldFunctions.main);
 c("current-spec-sha",source.includes('SPEC_SHA = "'+id("copy649_spec.json").sha256+'"'));
 c("current-core-sha",source.includes('CORE_SHA = "'+id("core684.json").sha256+'"'));
 c("literal-downloader",id("historical_inventory_downloader.py").sha256==="904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb");
 const driver=newFunctions.copy649;
 const positions=['spec, selected, helper = verify_inputs(packet)','receipt["transport_disk_free_before"]','token = os.environ.get','module_spec.loader.exec_module(module)','status = module.download_artifact('].map(s=>driver.indexOf(s));
 c("input-checks-before-network",positions.every((v,i)=>v>=0&&(i===0||v>positions[i-1])));
 c("single-download-entry",(source.match(/module\.download_artifact\(/g)||[]).length===1);
 c("zip-filename",driver.includes('download = work / "P196_Original649_52146874917.zip"'));
 c("only-selected-body-open",(source.match(/archive\.open\(/g)||[]).length===1&&!/\b(?:extractall|extract|subprocess|eval|exec)\s*\(/.test(source));
 for(const fragment of ['require(len(infos) <= 10000','member_name(info.filename)','require(not (info.flag_bits & 1)','stat.S_IFMT(info.external_attr >> 16)','require(info.filename not in names','expanded += info.file_size','require(expanded <= MAX_ARCHIVE_EXPANDED','require(len(matches) == 1','require(current_prefix == prefix','require(len(resolved) == 703','file_sha(download) == ARTIFACT_SHA'])c("retained-archive-guard:"+fragment,driver.includes(fragment));
 c("fresh-disjoint-work",newFunctions.main.includes('require(not work.exists() and work.parent.is_dir()')&&newFunctions.main.includes('packet not in work.parents and work not in packet.parents')&&newFunctions.main.includes('work.mkdir(mode=0o700)'));
 for(const key of consumer.zero_counters)c("zero-counter-literal:"+key,(source.match(new RegExp('"'+key+'": 0\\b','g'))||[]).length===1&&!new RegExp('receipt\\["'+key+'"\\]\\s*(?:\\+=|-=|\\*=|/=|=(?!=))').test(source));
 c("consumer-code-pin",same(consumer.script_identity,id("copy_original649_selected351.py"))&&same(consumer.specification_identity,id("copy649_spec.json")));
 c("consumer-files",consumer.script==="copy_original649_selected351.py"&&consumer.specification==="copy649_spec.json"&&consumer.receipt_file==="copy649_receipt.json"&&consumer.members_file==="selected351_members.json"&&consumer.members_sha256_field==="selected351_manifest_sha256");
 c("consumer-cardinality",consumer.receipt_expected.copied_pairs===351&&consumer.receipt_expected.copied_source_files===351&&consumer.receipt_expected.copied_object_files===351&&consumer.receipt_expected.selected_pair_bytes===284616411&&consumer.receipt_expected.selected_bytes===845032989&&consumer.receipt_expected.opened_archive_member_bodies===703);
 c("consumer-authority",consumer.receipt_expected.provider_authority_count===684&&consumer.receipt_expected.core684_sha256===id("core684.json").sha256&&consumer.receipt_expected.copy_spec_sha256===id("copy649_spec.json").sha256);
 c("consumer-artifact",consumer.receipt_expected.artifact_id===17991270946&&consumer.receipt_expected.artifact_run_id===52146874917&&consumer.receipt_expected.artifact_head===root.candidate&&consumer.receipt_expected.expected_zip_bytes===1238610005&&consumer.receipt_expected.expected_zip_sha256===spec.artifact.sha256&&consumer.receipt_expected.actual_zip_sha256===spec.artifact.sha256);
 c("consumer-no-acceptance",consumer.receipt_expected.new_acceptance_claim===false&&consumer.receipt_expected.ready_for_new_proof_gate===false&&consumer.receipt_expected.original649_gate_or_intake_reexecuted===false);
 c("consumer-runtime",same(consumer.runtime_archive,runtime)&&consumer.pair_hashes_are_nested===true&&consumer.flat_source_object_hashes_in_emitted_pair===false);
 c("consumer-failure",consumer.failure.caught_status==="FAILED_COPY_PARTIAL_EVIDENCE_RETAINED"&&consumer.failure.return_code===2&&consumer.failure.partial_manifest==="selected351_members.partial.json"&&consumer.failure.partial_files_retained===true);
 c("failure-driver",driver.includes('except BaseException as error:')&&driver.includes('(work / "selected351_members.partial.json").write_bytes(encoded(copied))')&&driver.includes('(work / "copy649_receipt.json").write_bytes(encoded(receipt))'));
 const guard=j("transport_bound_authorization.json").native_guards;
 c("native-resources-literal",same(guard,{rlimit_as_bytes:8589934592,rlimit_cpu_seconds:1200,subprocess_wall_timeout_seconds:1200,max_heartbeats:4000000,cpus:1,unchanged:true}));
 c("no-pending-source-markers",!/\b(?:ROOT156_BASE_PENDING|ROOT156_TREE_PENDING|COPY351_SPEC_PENDING)\b/.test(source));
 c("four-source-receipt-loop",source.includes('for offset, original in enumerate(originals):')&&source.includes('receipt_relative = "root_authority/original649_success" + str(offset + 1) + "_builder_receipt.json"'));
 const manifest=j("INPUT_MANIFEST.json");
 c("input-manifest-exact",same(manifest.files,Object.keys(spec.input_pins).sort().map(path=>({path,...spec.input_pins[path]}))));
 const adoption=j("adopted_peers/complete_predecessor_adoption.json");
 c("full-prior-authority",adoption.provider.full_report_read===true&&adoption.provider.full_79_author_texts_read_and_bound.length===79&&adoption.provider.full_79_author_texts_read_and_bound.every(x=>x.pass===true)&&adoption.controls.full_report_read===true);
 c("prior-peer-subject",same(j("adopted_peers/provider347_cap22573_binding.json").subject.script,id("history/copy_original648_selected347.py")));
 return{schema:"p196-copy351-current-author-static-validation/v1",status:rows.every(r=>r.pass)?"PASS":"FAIL",checks:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,rows,limits:"Pure JavaScript identity, data, inverse and source-text validation. No Python AST/subject/provider/compiler/checker/archive/original endpoint/ref execution. Prior peer and intake counts are not added."};
}
