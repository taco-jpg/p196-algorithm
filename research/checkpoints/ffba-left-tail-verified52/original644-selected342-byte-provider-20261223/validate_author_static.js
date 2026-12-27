function validateCopy342(f,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass});
 const stable=v=>Array.isArray(v)?v.map(stable):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,stable(v[k])])):v;
 const same=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const j=p=>JSON.parse(f[p]),pin=(path,p)=>{const id=H.id(f[path]);for(const k of ["bytes","sha256","git_blob"])ck("pin:"+path+":"+k,id[k]===p[k]);};
 const spec=j("copy644_spec.json"),consumer=j("consumer_contract.json"),core=j("core675.json"),oldCore=j("history/core674.json");
 const root=j("root_authority/original644_root_intake.json"),projection=j("original644_acceptance_projection.json"),plan=j("original644_target_plan.json"),catalog=j("original644_provider_catalog.json");
 const selected=j("selected342_pairs.json"),prior=j("prior_selected341_pairs.json"),source=f["copy_original644_selected342.py"],oldSource=f["history/copy_original643_selected340.py"];
 for(const[path,p]of Object.entries(spec.input_pins)){ck("canonical input:"+path,!path.startsWith("/")&&!path.includes("\\")&&!path.split("/").some(x=>!x||x==="."||x===".."));pin(path,p);}
 pin("copy_original644_selected342.py",consumer.script_identity);pin("copy644_spec.json",consumer.specification_identity);pin("selected342_pairs.json",spec.selected_manifest);
 ck("fixed current675 core",H.id(f["core675.json"]).git_blob==="1f79f2d572cc075569477a5325cef85790bce8d0"&&core.accepted_count===675&&core.pairs.length===675);
 ck("all674 tuples literal",oldCore.accepted_count===674&&same(core.pairs.slice(0,674),oldCore.pairs));
 ck("Root37 exact authority",H.id(f["root_authority/original644_root_intake.json"]).git_blob==="59c97fee3fb10f52cca07982f9d20942c9cd550c"&&root.checks.length===37&&root.checks.every(x=>x.passed===true));
 ck("Root prefix only",root.schema==="p196-native644-root-original-intake/v1"&&root.status==="PASS_ONE_NEW_MODULE_ACCEPT675_REMAINDER_NOT_ACCEPTED"&&root.accepted_before===674&&root.accepted_after===675&&root.successful_prefix.length===1&&root.failed_target.position===2&&root.unattempted_targets.length===35&&root.full_batch_passed===false);
 ck("closed original no replay",root.closed_original_acquisitions===1&&root.old_accepted_rebuilds===0&&root.old_accepted_replays===0);
 ck("literal published projection",same(projection.successful_targets,root.successful_prefix)&&same(projection.failed_target,root.failed_target)&&same(projection.new_pairs,core.pairs.slice(674))&&projection.root_intake.sha256===H.id(f["root_authority/original644_root_intake.json"]).sha256);
 const pub=j("root_authority/publication_commit.json");
 ck("publication exact",pub.sha===spec.authority.accepted_publication&&pub.tree.sha===spec.authority.accepted_tree&&pub.sha==="55ceb502fbba70fb793346e445e1b3df54c3c2ca");
 const artifact=j("retained_artifact_metadata.json");
 ck("exact retained artifact",artifact.length===1&&same(artifact[0],root.artifact)&&same(projection.original_artifact,root.artifact)&&root.artifact.id===17971564403&&root.artifact.size_in_bytes===1146705287&&root.artifact.digest==="sha256:60c32a28acc3f01b325af1769787475d0e63fd9203d8f120cc798759492ad9f6");
 ck("original identity",root.run_id===52098855949&&root.job_id===161094795969&&root.candidate==="9cb892183fffcb887a7d355d6137a1142e6c5589"&&same(spec.artifact.workflow_run,root.artifact.workflow_run)&&spec.original.attempt===1);
 ck("executed37 plan",H.id(f["original644_target_plan.json"]).git_blob==="a3bc476e5800a5c184f81bcf6ffc013aa93d3dea"&&plan.accepted_catalog_unchanged===674&&plan.targets.length===37&&plan.targets.reduce((n,r)=>n+r.expected_audits.length,0)===224);
 ck("exact two old providers",same(Object.keys(catalog.providers).sort(),["original38","original643"])&&catalog.providers.original643.length===340&&catalog.providers.original38.length===1&&catalog.current_tuple_authority===674&&catalog.selected_pairs===341&&catalog.union_pairs===341);
 ck("literal full341 catalog",prior.length===341&&same(prior,[...catalog.providers.original643,...catalog.providers.original38].sort((a,b)=>a.ordinal-b.ordinal)));
 ck("prior proof bytes",prior.reduce((n,r)=>n+r.source.bytes+r.object.bytes,0)===267234216&&plan.provider_catalog.selected_bytes===267234216&&plan.provider_catalog.sha256===H.id(f["original644_provider_catalog.json"]).sha256);
 const origin=root.successful_prefix[0],target=plan.targets[0],priorBy=new Map(prior.map(r=>[r.module,r])),seen=new Set();let bytes=0;
 ck("single new675 receipt literal",same(origin,j("root_authority/original644_accepted675_receipt.json"))&&origin.module===core.pairs[674].module&&origin.module===target.module&&origin.position===1&&origin.accepted_inputs_sources_tools_predecessors_unchanged===true);
 ck("full original failure retained",root.failed_target.module===plan.targets[1].module&&root.failed_target.original_builder_result.passed===false&&same(root.failed_target.original_builder_result.steps.map(s=>s.name),["compile"])&&same(root.unattempted_targets.map(r=>r.module),plan.targets.slice(2).map(r=>r.module)));
 ck("fixed342 selection",selected.length===342&&spec.selected_pairs===342&&spec.selected_source_object_members===684&&spec.opened_member_body_limit===685);
 for(let i=0;i<selected.length;i++){
  const r=selected[i],a=core.pairs[r.ordinal-1],p=priorBy.get(r.module),isNew=r.ordinal===675;
  ck("ordered unique:"+r.module,Number.isInteger(r.ordinal)&&r.ordinal>(i?selected[i-1].ordinal:0)&&!seen.has(r.module));
  for(const k of ["module","imports","source_sha256","object_sha256"])ck("accepted tuple:"+r.module+":"+k,same(r[k],a[k]));
  ck("prior or exact675:"+r.module,isNew?r.module===origin.module:!!p&&p.ordinal===r.ordinal);
  if(p)for(const k of ["module","imports","source_sha256","object_sha256"])ck("prior literal:"+r.module+":"+k,same(r[k],p[k]));
  ck("same staged root:"+r.module,r.original_location==="p196_native644_middle_fifteen/lean"&&r.provenance===(isNew?"ORIGINAL644_ACCEPTED_SUCCESS_PREFIX":"ORIGINAL644_SELECTED341_STAGED_INPUT"));
  for(const [kind,ext]of [["source",".lean"],["object",".olean"]]){
   const e=r[kind],rel=r.module.replaceAll(".","/")+ext,size=isNew?(kind==="source"?target.source_bytes:origin.object_bytes):p[kind].bytes;
   ck("relative:"+r.module+":"+kind,e.relative===rel&&e.archive_suffix==="p196_native644_middle_fifteen/lean/"+rel&&e.original_absolute_path==="/home/runner/work/_temp/"+e.archive_suffix);
   ck("size hash:"+r.module+":"+kind,e.bytes===size&&e.bytes>0&&e.bytes<=67108864&&e.sha256===r[kind+"_sha256"]);
   ck("fresh member observations:"+r.module+":"+kind,e.full_archive_member===null&&e.crc32===null&&e.archive_mode===null&&e.mode==="0444"&&e.mode_semantics==="COPIED_DESTINATION_ONLY_NOT_AN_ARCHIVE_MODE_PIN");
   bytes+=e.bytes;
  }
  ck("accepted imports order:"+r.module,r.imports.every(dep=>!dep.startsWith("P196.")||seen.has(dep)));
  seen.add(r.module);
 }
 ck("no missing or added prior",prior.every(r=>seen.has(r.module))&&seen.size===342&&!seen.has(root.failed_target.module)&&selected.filter(r=>r.ordinal===675).length===1);
 ck("proof total",bytes===269448253&&spec.selected_pair_bytes===bytes);
 const r161=selected.find(r=>r.ordinal===161),r154=selected.find(r=>r.ordinal===154);
 ck("161 and154 current staged input",r161.module==="P196.UniformCapLeftTailDynamics.ShiftedPrefixCarryLifts"&&r161.source.bytes===3794&&r161.object.bytes===166648&&same(r161.imports,[r154.module])&&r154.module==="P196.UniformCapLeftTailDynamics.ShiftedZeroPrefix");
 const rt=spec.auxiliary_runtime_archive;
 ck("saved runtime exact",rt.bytes===560416578&&rt.sha256==="52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38"&&rt.archive_suffix==="p196_native644_original643_copy340/runtime/P196_Completion36_Runtime_51818078399.zip"&&rt.original_absolute_path==="/home/runner/work/_temp/"+rt.archive_suffix);
 ck("runtime original output path",rt.archive_suffix===plan.paths.provider_work_children.original643+"/"+plan.providers[0].runtime_archive.relative&&plan.providers[0].runtime_archive.sha256===rt.sha256&&!Object.hasOwn(plan.providers[1],"runtime_archive"));
 ck("runtime unobserved archive mode",rt.full_archive_member===null&&rt.crc32===null&&rt.archive_mode===null&&rt.mode==="0444");
 ck("whole selected total",bytes+rt.bytes===829864831&&spec.selected_total_bytes===829864831);
 const g=spec.guards;
 ck("transport guards exact",g.max_archive_members===10000&&g.max_archive_expanded_bytes===1146705287&&g.max_accepted_source_or_object_member_bytes===67108864&&g.runtime_archive_exact_size_exception===560416578&&g.transport_disk_free_minimum_bytes===1146705287+829864831+67108864&&g.download_attempts===1);
 ck("unobserved archive declarations",spec.member_identity.full_zip_prefix_observed===false&&spec.member_identity.crc32_observed===false&&spec.member_identity.archive_modes_observed===false);
 for(const key of ["fresh_work","single_posix_root","no_symlink_ancestry","no_overwrite","partial_evidence_retained","all_archive_member_names_canonical_and_unique","all_archive_member_types_regular_or_directory"])ck("guard:"+key,g[key]===true);
 ck("no encrypted and no prior reexecution",g.encrypted_members_allowed===false&&g.original_proof_or_intake_reexecution===false);
 const funcs=t=>{const ms=[...t.matchAll(/^def ([a-zA-Z0-9_]+)\(/gm)],out={};for(let i=0;i<ms.length;i++){const end=i+1<ms.length?ms[i+1].index:t.indexOf('\nif __name__',ms[i].index);out[ms[i][1]]=t.slice(ms[i].index,end<0?t.length:end).trimEnd();}return out;};
 const nf=funcs(source),of=funcs(oldSource),changed=["verify_inputs","copy_selected_member","copy644","main"];
 ck("all12 complete functions",Object.keys(nf).length===12&&Object.keys(of).length===12);
 for(const name of Object.keys(nf))if(!changed.includes(name))ck("literal inherited function:"+name,nf[name]===of[name]);
 ck("same bounded member helper apart from body cap",nf.copy_selected_member===of.copy_selected_member.replace("<= 681","<= 685"));
 const delta=j("source_delta.json");let inverse=source,forward=oldSource;
 for(const e of [...delta.edits].reverse()){
  ck("inverse interval:"+e.after_offset,inverse.slice(e.after_offset,e.after_offset+e.after.length)===e.after);
  inverse=inverse.slice(0,e.after_offset)+e.before+inverse.slice(e.after_offset+e.after.length);
  ck("forward interval:"+e.before_offset,forward.slice(e.before_offset,e.before_offset+e.before.length)===e.before);
  forward=forward.slice(0,e.before_offset)+e.after+forward.slice(e.before_offset+e.before.length);
 }
 ck("whole source inverse exact",inverse===oldSource&&forward===source&&delta.whole_inverse_exact===true);
 for(const [path,before,after]of [["specification_delta.json","history/copy643_spec.json","copy644_spec.json"],["consumer_delta.json","history/Copy340_consumer.json","consumer_contract.json"]]){
  const d=j(path);let v=f[after];for(const e of [...d.text_edits].reverse())v=v.slice(0,e.after_offset)+e.before+v.slice(e.after_offset+e.after.length);ck("complete JSON inverse:"+path,v===f[before]);
 }
 const constants={ARTIFACT_ID:"17971564403",ARTIFACT_BYTES:"1146705287",ARTIFACT_SHA:JSON.stringify(spec.artifact.sha256),CORE_SHA:JSON.stringify(spec.authority.core_sha256),SPEC_SHA:JSON.stringify(H.id(f["copy644_spec.json"]).sha256),PAIR_BYTES:"269448253",MAX_TOTAL:"829864831",MAIN_ROOT:JSON.stringify("p196_native644_middle_fifteen/lean"),PRIOR_ROOT:JSON.stringify("p196_native644_middle_fifteen/lean"),RUNTIME_SUFFIX:JSON.stringify(rt.archive_suffix)};
 for(const [k,v]of Object.entries(constants))ck("source constant:"+k,source.includes(k+" = "+v+"\n"));
 for(const token of ["with archive.open(info, \"r\") as source, destination.open(\"xb\") as out:","stat.S_IFMT(mode) in (0, stat.S_IFREG)","len(infos) <= 10000","expanded <= MAX_ARCHIVE_EXPANDED","len(matches) == 1","current_prefix == prefix","len(resolved) == 685","file_sha(download) == ARTIFACT_SHA","file_sha(destination) == expected[\"sha256\"]","destination.chmod(0o444)","receipt[\"opened_archive_member_bodies\"] <= 685","receipt[\"download_attempts\"] = 1","return copy644(packet, work)"])ck("preserved source gate:"+token,source.includes(token));
 ck("no other execution hooks",!/\b(?:subprocess|extractall|exec|eval|check_call|check_output)\s*\(/.test(source));
 ck("download helper byte literal",f["historical_inventory_downloader.py"]!==undefined&&H.id(f["historical_inventory_downloader.py"]).sha256==="904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb");
 const expected=consumer.receipt_expected;
 ck("consumer exact fixed scope",expected.schema==="p196-original644-selected342-byte-copy-receipt/v1"&&expected.status==="PASS_BYTE_COPY_ORIGINAL644_SELECTED342_AND_RUNTIME_ONLY"&&expected.provider_authority_count===675&&expected.copied_pairs===342&&expected.copied_source_files===342&&expected.copied_object_files===342&&expected.copied_runtime_archives===1&&expected.opened_archive_member_bodies===685&&expected.selected_pair_bytes===269448253&&expected.selected_bytes===829864831);
 ck("consumer same artifact",expected.artifact_id===17971564403&&expected.artifact_run_id===52098855949&&expected.artifact_head===root.candidate&&expected.expected_zip_bytes===1146705287&&expected.expected_zip_sha256===spec.artifact.sha256&&expected.actual_zip_sha256===spec.artifact.sha256);
 ck("consumer same spec core",expected.core675_sha256===spec.authority.core_sha256&&expected.copy_spec_sha256===H.id(f["copy644_spec.json"]).sha256);
 ck("consumer exact output names",consumer.receipt_file==="copy644_receipt.json"&&consumer.members_file==="selected342_members.json"&&consumer.members_sha256_field==="selected342_manifest_sha256"&&consumer.failure.partial_manifest==="selected342_members.partial.json"&&consumer.downloaded_enclosing_zip_relative==="P196_Original644_52098855949.zip");
 ck("consumer runtime literal to spec",same(consumer.runtime_archive,rt));
 ck("consumer no proof admission",expected.archive_prefix_previously_observed===false&&expected.new_acceptance_claim===false&&expected.original644_gate_or_intake_reexecuted===false&&expected.ready_for_new_proof_gate===false&&expected.prior_authority_reused_without_reassessment===true);
 for(const counter of consumer.zero_counters)ck("zero receipt counter:"+counter,source.includes('"'+counter+'": 0'));
 const pre=j("adopted_peers/complete_predecessor_adoption.json");
 pin("adopted_peers/provider340_cap11596_review.json",pre.provider.report);pin("adopted_peers/provider340_cap11596_binding.json",pre.provider.binding);pin("adopted_peers/native644_cap5645_review.json",pre.executed_controls.report);pin("adopted_peers/native644_cap5645_binding.json",pre.executed_controls.binding);
 ck("complete prior review adoption",pre.provider.full_report_read&&pre.executed_controls.full_report_read&&pre.provider.complete_functions===12&&pre.executed_controls.complete_functions===30&&pre.provider.prior_checks_not_recounted&&pre.executed_controls.prior_checks_not_recounted);
 return {schema:"p196-copy342-author-static-validation/v1",status:checks.every(r=>r.pass)?"PASS_STATIC_METADATA_TEXT_AND_INVERSE_ONLY":"FAIL_STATIC",total:checks.length,passed:checks.filter(r=>r.pass).length,failed:checks.filter(r=>!r.pass).length,checks,execution:{provider:0,archive:0,executor:0,python:0,compiler:0,checker:0,original_endpoint:0,ref:0}};
}
