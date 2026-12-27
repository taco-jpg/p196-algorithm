function validateCopy344(f,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass});
 const stable=v=>Array.isArray(v)?v.map(stable):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,stable(v[k])])):v;
 const same=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const j=p=>JSON.parse(f[p]);
 const pin=(p,id)=>{const got=H.id(f[p]);for(const k of ["bytes","sha256","git_blob"])ck("pin:"+p+":"+k,got[k]===id[k]);};
 const spec=j("copy645_spec.json"),consumer=j("consumer_contract.json"),core=j("core677.json"),oldCore=j("history/core675.json");
 const root=j("root_authority/original645_root_intake.json"),projection=j("original645_acceptance_projection.json"),plan=j("original645_target_plan.json"),catalog=j("original645_provider_catalog.json");
 const selected=j("selected344_pairs.json"),prior=j("prior_selected342_pairs.json"),closure=j("accepted344_closure.json"),pub=j("root_authority/publication_commit.json");
 const source=f["copy_original645_selected344.py"],oldSource=f["history/copy_original644_selected342.py"],rt=spec.auxiliary_runtime_archive;
 for(const[p,id]of Object.entries(spec.input_pins)){ck("canonical metadata path:"+p,!p.startsWith("/")&&!p.includes("\\")&&!p.split("/").some(x=>!x||x==="."||x===".."));pin(p,id);}
 pin("copy_original645_selected344.py",consumer.script_identity);pin("copy645_spec.json",consumer.specification_identity);pin("selected344_pairs.json",spec.selected_manifest);
 ck("exact current677",H.id(f["core677.json"]).git_blob==="deff04dc6f3360d20a1c5051004e9c0962f0a85c"&&core.accepted_count===677&&core.pairs.length===677);
 ck("exact prior675",H.id(f["history/core675.json"]).git_blob==="1f79f2d572cc075569477a5325cef85790bce8d0"&&oldCore.accepted_count===675&&oldCore.pairs.length===675);
 ck("all675 tuples literal",same(core.pairs.slice(0,675),oldCore.pairs));
 ck("exact Root61 intake",H.id(f["root_authority/original645_root_intake.json"]).git_blob==="b9bbf33b6c7b598302e1286c3f4c79af9160ca13"&&root.checks.length===61&&root.checks.every(x=>x.pass===true));
 ck("Root old/new authority",root.previous_authority.count===675&&root.accepted_count_after===677&&core.root_original_intake_sha256===H.id(f["root_authority/original645_root_intake.json"]).sha256);
 ck("Root677 publication",pub.sha===spec.authority.accepted_publication&&pub.tree.sha===spec.authority.accepted_tree);
 ck("core authority literal",spec.authority.accepted_count===677&&spec.authority.core_sha256===H.id(f["core677.json"]).sha256);
 ck("original endpoint closed1",root.original_endpoint_state.state==="CLOSED_PERMANENTLY_ACQUIRED_ONCE"&&root.original_endpoint_state.acquisitions===1&&root.actions.original_job_console_acquisitions===1);
 ck("intake no replay",root.actions.new_compiler_calls_in_intake===0&&root.actions.new_kernel_calls_in_intake===0&&root.actions.accepted_replays===0&&root.actions.provider_calls_in_intake===0);
 ck("exact run/job/attempt/head",same([root.run,root.job,root.attempt,root.candidate],[52110225957,161131268762,1,"cfc1d54f9eccd24eaeb6acafe9cde4071680d363"]));
 ck("projection full Root binding",same(projection.root_intake,H.id(f["root_authority/original645_root_intake.json"])));
 ck("projection exact two tuples",same(projection.new_pairs,root.new_pairs)&&same(projection.new_pairs,core.pairs.slice(675))&&same(projection.accepted_ordinals,[676,677]));
 ck("projection full success metadata",same(projection.successful_targets,root.original_batch_console_summary.completed_targets)&&same(j("root_authority/original645_accepted_prefix_metadata.json"),projection.successful_targets));
 ck("projection full accepted summaries",same(projection.accepted_success_summaries,root.accepted_successes));
 ck("projection full failure metadata",same(projection.failed_target,root.original_batch_console_summary.active_target)&&same(projection.failed_summary,root.failure));
 ck("projection unattempted47 exact",same(projection.unattempted_targets,plan.targets.slice(3).map(x=>x.module))&&root.unattempted===47);
 ck("batch not whole acceptance",projection.whole_batch_passed===false&&projection.whole_batch_acceptance===false&&core.new_original_batch_complete===false&&core.new_original_success_prefix_count===2);
 ck("all342 and sources post-bound",root.original_batch_console_summary.all342_and50_sources_tools_and_verified_prefix_unchanged===true&&root.original_batch_console_summary.all342_provider_pairs_runtime_zip_and_receipts_unchanged===true);
 ck("exact original50 scope",plan.targets.length===50&&plan.targets.reduce((s,t)=>s+t.expected_audits.length,0)===323&&plan.targets.reduce((s,t)=>s+t.theorem_body_count,0)===543);
 ck("plan/catalog receipt identity",root.original_batch_console_summary.plan_sha256===H.id(f["original645_target_plan.json"]).sha256&&root.original_batch_console_summary.provider_catalog_sha256===H.id(f["original645_provider_catalog.json"]).sha256);
 ck("prior one-provider catalog",catalog.current_tuple_authority===675&&catalog.union_pairs===342&&catalog.selected_pairs===342&&same(Object.keys(catalog.providers),["original644"]));
 ck("literal prior342",same(prior,catalog.providers.original644)&&prior.length===342);
 ck("prior342 bytes",prior.reduce((s,r)=>s+r.source.bytes+r.object.bytes,0)===269448253);
 const art=j("retained_artifact_metadata.json");
 ck("full retained artifact",art.length===1&&same(art[0],root.retained_artifact)&&same(projection.original_artifact,root.retained_artifact));
 ck("artifact exact identity",same([art[0].id,art[0].size_in_bytes,art[0].digest],[17976328772,1162733399,"sha256:9a7e883b1f44e640a072af06d9349d62af45fddedc47137c6ed436e77d0f2b81"]));
 ck("spec full artifact",same(spec.artifact,{id:art[0].id,size_in_bytes:art[0].size_in_bytes,sha256:art[0].digest.slice(7),workflow_run:art[0].workflow_run}));
 ck("spec original exact",spec.original.run===root.run&&spec.original.job===root.job&&spec.original.attempt===1&&spec.original.head===root.candidate&&same(spec.original.successful_prefix_ordinals,[676,677]));
 ck("spec failure preserved",spec.original.failed_target_position===3&&spec.original.unattempted_target_count===47&&spec.original.no_failed_target_object_selected===true);
 const byCore=new Map(core.pairs.map((r,i)=>[r.module,{...r,ordinal:i+1}]));
 const priorMap=new Map(prior.map(r=>[r.module,r])),done=new Map(root.original_batch_console_summary.completed_targets.map(r=>[r.module,r]));
 const planMap=new Map(plan.targets.map(r=>[r.module,r]));let sum=0,last=0;const emitted=new Set(),groups={};
 for(const r of selected){
  const prefix="pair:"+r.ordinal+":"+r.module;
  const c=byCore.get(r.module);
  ck(prefix+":unique_order",Number.isInteger(r.ordinal)&&r.ordinal>last&&r.ordinal<=677&&!emitted.has(r.module));last=r.ordinal;
  for(const k of ["ordinal","module","imports","source_sha256","object_sha256"])ck(prefix+":current:"+k,same(r[k],c&&c[k]));
  ck(prefix+":import_order",r.imports.every(x=>!x.startsWith("P196.")||emitted.has(x)));
  emitted.add(r.module);groups[r.provenance]=(groups[r.provenance]||0)+1;
  const origin=done.get(r.module)||priorMap.get(r.module);
  ck(prefix+":known_origin",!!origin);
  ck(prefix+":root",r.original_location==="p196_native645_middle_fifteen/lean");
  ck(prefix+":provenance",r.provenance===(done.has(r.module)?"ORIGINAL645_ACCEPTED_SUCCESS_PREFIX":"ORIGINAL645_SELECTED342_STAGED_INPUT"));
  if(done.has(r.module)){
   const t=planMap.get(r.module),summary=root.accepted_successes.find(x=>x.module===r.module);
   ck(prefix+":admitted_position",r.ordinal===675+origin.position&&origin.position<=2&&summary.ordinal===r.ordinal);
   ck(prefix+":admitted_plan",t.source_sha256===r.source_sha256&&same(t.direct_imports,r.imports)&&same(t.expected_audits,origin.expected_audits));
   ck(prefix+":admitted_tuple",origin.source_sha256===r.source_sha256&&origin.object_sha256===r.object_sha256);
   ck(prefix+":admitted_rebindings",origin.accepted_inputs_sources_tools_predecessors_unchanged===true&&origin.automatic_retry===false&&origin.selected_accepted_pairs===342&&origin.accepted_catalog_unchanged===675);
  }else for(const k of ["ordinal","module","imports","source_sha256","object_sha256"])ck(prefix+":literal_old:"+k,same(r[k],origin[k]));
  for(const [kind,ext]of [["source",".lean"],["object",".olean"]]){
   const m=r[kind],rel=r.module.replaceAll(".","/")+ext;
   ck(prefix+":"+kind+":relative",m.relative===rel);
   ck(prefix+":"+kind+":suffix",m.archive_suffix==="p196_native645_middle_fifteen/lean/"+rel&&m.original_absolute_path==="/home/runner/work/_temp/"+m.archive_suffix);
   ck(prefix+":"+kind+":hash",m.sha256===r[kind+"_sha256"]);
   const expected=done.has(r.module)?(kind==="source"?planMap.get(r.module).source_bytes:origin.object_bytes):origin[kind].bytes;
   ck(prefix+":"+kind+":size",m.bytes===expected&&m.bytes>0&&m.bytes<=67108864);
   ck(prefix+":"+kind+":unobserved",m.full_archive_member===null&&m.crc32===null&&m.archive_mode===null);
   ck(prefix+":"+kind+":copied_mode",m.mode==="0444"&&m.mode_semantics==="COPIED_DESTINATION_ONLY_NOT_AN_ARCHIVE_MODE_PIN");
   sum+=m.bytes;
  }
 }
 ck("exact selected344",selected.length===344&&emitted.size===344);
 ck("exact provenance counts",same(groups,{ORIGINAL645_SELECTED342_STAGED_INPUT:342,ORIGINAL645_ACCEPTED_SUCCESS_PREFIX:2}));
 ck("exact proof bytes",sum===271663093&&spec.selected_pair_bytes===sum);
 ck("exact opened body count",spec.selected_source_object_members===688&&spec.opened_member_body_limit===689);
 ck("Root344 exact authority",H.id(f["accepted344_closure.json"]).git_blob==="f22cfd32ea83bbcdf916690fa0dcbf53caceec7b"&&closure.current_authority===677&&closure.accepted_pairs===344);
 ck("Root344 all exact tuples",same(selected.map(r=>Object.fromEntries(["ordinal","module","imports","source_sha256","object_sha256"].map(k=>[k,r[k]]))),closure.pairs));
 ck("failed source excluded",!emitted.has(root.failure.module));
 ck("unattempted all excluded",projection.unattempted_targets.every(m=>!emitted.has(m)));
 ck("161 and154 exact present",selected.some(r=>r.ordinal===161)&&selected.some(r=>r.ordinal===154));
 const oldSpec=j("history/copy644_spec.json"),oldConsumer=j("history/Copy342_consumer.json");
 ck("new runtime suffix",rt.archive_suffix==="p196_native645_original644_copy342/runtime/P196_Completion36_Runtime_51818078399.zip");
 ck("new runtime absolute path",rt.original_absolute_path===root.runtime_receipt.runtime_archive_path&&rt.original_absolute_path==="/home/runner/work/_temp/"+rt.archive_suffix);
 ck("runtime exact bytes/hash",rt.bytes===560416578&&rt.sha256==="52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38");
 ck("runtime saved relative",rt.relative==="runtime/P196_Completion36_Runtime_51818078399.zip"&&rt.relative===plan.providers[0].runtime_archive.relative);
 ck("runtime future archive observations",rt.full_archive_member===null&&rt.crc32===null&&rt.archive_mode===null&&rt.mode==="0444");
 ck("runtime total exact",spec.selected_total_bytes===sum+rt.bytes&&spec.selected_total_bytes===832079671);
 ck("spec fresh observations",spec.member_identity.full_zip_prefix_observed===false&&spec.member_identity.crc32_observed===false&&spec.member_identity.archive_modes_observed===false);
 for(const k of Object.keys(oldSpec.guards)){
  if(k==="max_archive_expanded_bytes")ck("guard:"+k,spec.guards[k]===1162733399);
  else if(k==="transport_disk_free_minimum_bytes")ck("guard:"+k,spec.guards[k]===2061921934);
  else ck("literal guard:"+k,same(spec.guards[k],oldSpec.guards[k]));
 }
 ck("artifact-specific disk sum",spec.guards.transport_disk_free_minimum_bytes===spec.artifact.size_in_bytes+spec.selected_total_bytes+64*1024*1024);
 ck("unchanged proof guards",same(spec.explicit_transport_bound_delta.proof_guards,oldSpec.explicit_transport_bound_delta.proof_guards));
 ck("enclosing upload-only prior exclusion",same(spec.explicit_transport_bound_delta.excluded_enclosing_archives_by_original645_upload,[{archive_suffix:"p196_native645_original644_copy342/P196_Original644_52098855949.zip",body_open_or_extraction_allowed:false}]));
 const funcs=t=>{const heads=[...t.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)];return Object.fromEntries(heads.map((x,i)=>[x[1],t.slice(x.index,heads[i+1]?.index??t.indexOf('\nif __name__',x.index))]));};
 const oldFns=funcs(oldSource),newFns=funcs(source),utils=["require","sha","encoded","file_sha","canonical_local","member_name","read_pinned_json","safe_error"];
 ck("twelve complete functions",Object.keys(newFns).length===12&&Object.keys(oldFns).length===12);
 for(const n of utils)ck("literal full utility:"+n,newFns[n]===oldFns[n]);
 ck("copy_selected_member count-only",newFns.copy_selected_member.replace("<= 689","<= 685")===oldFns.copy_selected_member);
 ck("main entry-only",newFns.main.replace("return copy645(packet, work)","return copy644(packet, work)")===oldFns.main);
 const fullGuards=[
 'MAX_MEMBER = 64 * 1024 * 1024',
 'MAX_ARCHIVE_EXPANDED = ARTIFACT_BYTES',
 'require(len(infos) <= 10000, "Archive member count cap")',
 'require(expanded <= MAX_ARCHIVE_EXPANDED, "Archive expanded-byte cap")',
 'require(info.filename not in names, "Duplicate archive member")',
 'require(len(matches) == 1, "Reviewed original-work suffix must be unique")',
 'require(current_prefix == prefix, "All selected members need one archive prefix")',
 'require(info.file_size == expected["bytes"] and 0 < info.file_size <= cap,',
 'with archive.open(info, "r") as source, destination.open("xb") as out:',
 'destination.chmod(0o444)',
 'require(file_sha(destination) == expected["sha256"], "Written bytes differ")',
 'receipt["download_attempts"] = 1',
 'require(file_sha(download) == ARTIFACT_SHA, "Copied whole ZIP changed")',
 'except BaseException as error:',
 'return_code = 2',
 'work.mkdir(mode=0o700)'
 ];
 for(const x of fullGuards)ck("literal inherited execution guard:"+x,source.includes(x)&&oldSource.includes(x));
 for(const [name,value]of Object.entries({ARTIFACT_ID:17976328772,ARTIFACT_BYTES:1162733399,PAIR_BYTES:271663093,MAX_TOTAL:832079671,RUNTIME_BYTES:560416578}))ck("source constant:"+name,source.includes(name+" = "+value+"\n"));
 ck("source current core hash",source.includes('CORE_SHA = "'+H.id(f["core677.json"]).sha256+'"'));
 ck("source current spec hash",source.includes('SPEC_SHA = "'+H.id(f["copy645_spec.json"]).sha256+'"'));
 ck("source exact current publication",source.includes('"'+pub.sha+'"')&&source.includes('"'+pub.tree.sha+'"')&&!source.includes("__PUBLICATION_"));
 ck("source historical helper exact",source.includes('DOWNLOADER_SHA = "'+H.id(f["historical_inventory_downloader.py"]).sha256+'"')&&H.id(f["historical_inventory_downloader.py"]).sha256==="904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb");
 ck("source body count guard",source.includes('receipt["opened_archive_member_bodies"] <= 689')&&source.includes("len(resolved) == 689")&&source.includes('receipt["opened_archive_member_bodies"] == 689'));
 ck("source selection completion",source.includes("len(copied) == 344")&&source.includes('"copied_source_files": 344, "copied_object_files": 344'));
 ck("only retained downloader import",source.split("importlib.util.spec_from_file_location(").length-1===1&&source.includes('"p196_existing_artifact_downloader", helper'));
 ck("no subprocess or tool execution",!/^import subprocess$/m.test(source)&&!source.includes("subprocess.run(")&&!source.includes("os.system(")&&!source.includes("lean4checker")&&!source.includes("exec(")&&!source.includes("eval("));
 ck("no original endpoint API",!source.includes("/logs")&&!source.includes("get_job_logs")&&!source.includes("actions/jobs/"));
 ck("one exact copied ZIP",source.includes('download = work / "P196_Original645_52110225957.zip"'));
 ck("success receipt schema",consumer.receipt_expected.schema==="p196-original645-selected344-byte-copy-receipt/v1"&&source.includes('"'+consumer.receipt_expected.schema+'"'));
 ck("success receipt status",consumer.receipt_expected.status==="PASS_BYTE_COPY_ORIGINAL645_SELECTED344_AND_RUNTIME_ONLY"&&source.includes('"'+consumer.receipt_expected.status+'"'));
 for(const [k,value]of Object.entries({provider_authority_count:677,artifact_id:17976328772,artifact_run_id:52110225957,expected_zip_bytes:1162733399,copied_pairs:344,copied_source_files:344,copied_object_files:344,copied_runtime_archives:1,selected_pair_bytes:271663093,selected_bytes:832079671,opened_archive_member_bodies:689}))ck("consumer fixed:"+k,consumer.receipt_expected[k]===value);
 ck("consumer source/spec identities",same(consumer.script_identity,H.id(source))&&same(consumer.specification_identity,H.id(f["copy645_spec.json"])));
 ck("consumer full runtime",same(consumer.runtime_archive,rt));
 ck("consumer literal zero counters",same(consumer.zero_counters,oldConsumer.zero_counters)&&consumer.zero_counters.every(k=>source.includes('"'+k+'": 0')));
 ck("consumer files",consumer.receipt_file==="copy645_receipt.json"&&consumer.members_file==="selected344_members.json"&&consumer.members_sha256_field==="selected344_manifest_sha256");
 ck("consumer partial evidence",consumer.failure.return_code===2&&consumer.failure.partial_manifest==="selected344_members.partial.json"&&consumer.failure.partial_files_retained===true);
 ck("consumer denies new acceptance",consumer.receipt_expected.new_acceptance_claim===false&&consumer.receipt_expected.ready_for_new_proof_gate===false&&consumer.receipt_expected.original645_gate_or_intake_reexecuted===false);
 ck("consumer member shape literal",same(consumer.emitted_member_shape,oldConsumer.emitted_member_shape)&&consumer.pair_hashes_are_nested===true&&consumer.flat_source_object_hashes_in_emitted_pair===false);
 const sd=j("source_delta.json");pin("history/copy_original644_selected342.py",sd.before);pin("copy_original645_selected344.py",sd.after);
 let forward=oldSource,inverse=source;
 for(const e of [...sd.edits].reverse()){
  ck("source delta before interval:"+e.before_offset,forward.slice(e.before_offset,e.before_offset+e.before.length)===e.before);
  ck("source delta after interval:"+e.after_offset,inverse.slice(e.after_offset,e.after_offset+e.after.length)===e.after);
  forward=forward.slice(0,e.before_offset)+e.after+forward.slice(e.before_offset+e.before.length);
  inverse=inverse.slice(0,e.after_offset)+e.before+inverse.slice(e.after_offset+e.after.length);
 }
 ck("whole source forward",forward===source);ck("whole source inverse",inverse===oldSource);
 for(const[p,before,after]of [["specification_delta.json","history/copy644_spec.json","copy645_spec.json"],["consumer_delta.json","history/Copy342_consumer.json","consumer_contract.json"]]){
  const d=j(p);pin(before,d.before);pin(after,d.after);let t=f[after];
  for(const e of [...d.text_edits].reverse()){ck(p+":exact inverse interval",t.slice(e.after_offset,e.after_offset+e.after.length)===e.after);t=t.slice(0,e.after_offset)+e.before+t.slice(e.after_offset+e.after.length);}
  ck(p+":whole inverse",t===f[before]);
 }
 const inherited=j("adopted_peers/complete_predecessor_adoption.json");
 pin("adopted_peers/provider342_cap7727_review.json",inherited.provider.report);
 pin("adopted_peers/provider342_cap7727_binding.json",inherited.provider.binding);
 pin("adopted_peers/native645_cap12974_review.json",inherited.control.report);
 pin("adopted_peers/native645_cap12974_binding.json",inherited.control.binding);
 ck("prior checks adopted not rerun",inherited.provider.checks_adopted_not_recounted===7727&&inherited.control.checks_adopted_not_recounted===12974&&inherited.old_checks_reexecuted===false);
 ck("new complete review boundary",source.includes('return spec, selected, helper')&&Object.keys(newFns).includes("verify_inputs"));
 const failures=checks.filter(x=>!x.pass);
 return{schema:"p196-copy344-author-static-data-validation/v1",checks:checks.length,passed:checks.length-failures.length,failed:failures.length,all_pass:failures.length===0,failures,complete_checks:checks,complete_functions:Object.keys(newFns),actions:{subject_execution:0,provider:0,archive:0,payload:0,compiler:0,kernel:0,accepted_replay:0,original_endpoint:0,executor:0,ref:0}};
}
