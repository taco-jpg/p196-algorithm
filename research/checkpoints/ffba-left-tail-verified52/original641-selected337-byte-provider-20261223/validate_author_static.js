function validate337(files,H){
const checks=[];const check=(name,b)=>{checks.push({name,pass:!!b});};const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);const p=t=>{const q=H.pin(t);return {bytes:q.bytes,sha256:q.sha256,git_blob:q.git_blob_computed};};
const parse=k=>JSON.parse(files[k]);const spec=parse("copy641_spec.json"),core=parse("core671.json"),oldCore=parse("history/core667.json"),prior=parse("prior_selected333_pairs.json"),selected=parse("selected337_pairs.json"),plan=parse("original641_target_plan.json"),catalog=parse("original641_provider_catalog.json"),root=parse("root_authority/original641_root_intake.json"),acceptance=parse("original641_acceptance_projection.json"),batch=parse("root_authority/original641_batch_projection.json"),artifact=parse("retained_artifact_metadata.json")[0],consumer=parse("consumer_contract.json"),source=files["copy_original641_selected337.py"],oldSource=files["history/copy_original640_selected333.py"],oldSpec=parse("history/copy640_spec.json");
check("671 core byte identity",p(files["core671.json"]).sha256==="75ba73e9e153f2c86188a939b0164176ab3f7bf11fea79c248dacfa1e22354de");
check("Root144 byte identity",p(files["root_authority/original641_root_intake.json"]).git_blob==="b6765d8afab3b4df8f5cbb84d97b002fcfc229cf");
check("Published original batch bytes",p(files["root_authority/original641_batch_projection.json"]).git_blob==="3fa6422820ba703daa2dc17767ac5069a48fefc1");
check("Published artifact bytes",p(files["retained_artifact_metadata.json"]).git_blob==="86b31a784deb188e2608ebbc2c83dacac7e40908");
const pub=parse("root_authority/publication_commit.json");
check("Actual publication commit",pub.sha==="c27e7bb1360b11ded1d9ca5ad0d8d30e17bcc660"&&pub.tree.sha==="d8687dbb2f8538329c5a66653ec75b10d7d637d2");
check("Core671 cardinality",core.accepted_count===671&&core.pairs.length===671);
check("All prior667 tuples literal",eq(core.pairs.slice(0,667),oldCore.pairs));
check("Root144 accepted671 scope",root.new_accepted_count===671&&root.prior_accepted_count===667&&root.failed_position===5&&root.unattempted===21&&root.full_batch_success===false);
check("Root144 preserved adoption",root.checks.length===144&&root.checks.every(x=>x.pass===true));
check("Closed original and zero Root payload",root.original_console_status==="PERMANENTLY_CLOSED"&&root.original_console_acquisitions===1&&root.root_payload_acquisitions===0);
check("Projection is disclosed adapter",acceptance.schema==="p196-original641-accepted671-provider-metadata-projection/v1"&&acceptance.projection_provenance.proof_reassessment===false);
check("Projection binds exact Root report",acceptance.root_intake.sha256===p(files["root_authority/original641_root_intake.json"]).sha256);
check("Projection exact four tuples",eq(acceptance.new_pairs,core.pairs.slice(667))&&eq(acceptance.accepted_ordinals,[668,669,670,671]));
check("Projection entire successful records literal",eq(acceptance.successful_targets,batch.completed_targets));
check("Projection entire failed record literal",eq(acceptance.failed_target.original,batch.active_target));
check("Projection unattempted suffix literal",eq(acceptance.unattempted_targets,plan.targets.slice(5).map(x=>x.module))&&acceptance.unattempted_targets.length===21);
check("Original26/171 plan",plan.targets.length===26&&plan.targets.reduce((s,r)=>s+r.expected_audits.length,0)===171&&plan.accepted_catalog_unchanged===667);
check("Remaining22/237/141 interfaces",plan.targets.slice(4).length===22&&plan.targets.slice(4).reduce((s,r)=>s+r.theorem_body_count,0)===237&&plan.targets.slice(4).reduce((s,r)=>s+r.expected_audits.length,0)===141);
check("Exact executed plan pin",p(files["original641_target_plan.json"]).git_blob==="8b86da7da4e6f4996c67245fa0f980816db9b779");
check("Exact executed catalog pin",p(files["original641_provider_catalog.json"]).sha256===plan.provider_catalog.sha256);
check("Prior333 literal provider selection",eq(prior,catalog.providers.original640));
check("Prior333 current667 catalog",catalog.union_pairs===333&&catalog.selected_pairs===333&&catalog.current_tuple_authority===667&&eq(Object.keys(catalog.providers),["original640"])&&eq(catalog.excluded_superset_modules,[]));
check("Prior selected bytes",prior.reduce((s,r)=>s+r.source.bytes+r.object.bytes,0)===251339271);
const authority=new Map(core.pairs.map((r,k)=>[r.module,{...r,ordinal:k+1}])),priorBy=new Map(prior.map(r=>[r.module,r])),newBy=new Map(acceptance.successful_targets.map(r=>[r.module,r])),plans=new Map(plan.targets.map(r=>[r.module,r]));
check("Unique current authority",authority.size===671);
check("Unique337 selected",selected.length===337&&new Set(selected.map(r=>r.module)).size===337);
check("New and prior disjoint",[...newBy.keys()].every(m=>!priorBy.has(m)));
check("Actual artifact metadata",artifact.id===17961227578&&artifact.size_in_bytes===1094801889&&artifact.digest==="sha256:abfd57b79a2ee1edeee0964c3543dd78cab4c7981e84049816ddd5ba8fd5492c");
check("Artifact same run/head",artifact.workflow_run.id===52072994172&&artifact.workflow_run.head_sha==="4a652026f953799192564753fa13e9c61390c837");
check("Artifact exact projection",eq(artifact,acceptance.original_artifact));
check("Full original terminal metadata",parse("root_authority/original641_terminal_run.json").id===52072994172&&Array.isArray(parse("root_authority/original641_terminal_job.json"))&&parse("root_authority/original641_terminal_job.json").length===1&&parse("root_authority/original641_terminal_job.json")[0].id===161011863026);
const rootOld="p196_native641_original640_copy333/lean",rootNew="p196_native641_six_zero_leading_remaining/lean",absolute="/home/runner/work/_temp/";
check("Actual original roots",plan.paths.new_target_work_child+"/lean"===rootNew&&plan.paths.provider_work_children.original640+"/lean"===rootOld);
const groups={},emitted=new Set();let total=0,last=0;
const canonical=s=>typeof s==="string"&&s.length>0&&!s.startsWith("/")&&!s.includes("\\")&&!s.includes("\0")&&s.split("/").every(x=>x!==""&&x!=="."&&x!=="..");
for(const r of selected){
 const a=authority.get(r.module),isNew=newBy.has(r.module),origin=isNew?newBy.get(r.module):priorBy.get(r.module),rowRoot=isNew?rootNew:rootOld;
 check(r.module+" ordinal/order",Number.isInteger(r.ordinal)&&r.ordinal>last&&r.ordinal<=671&&a?.ordinal===r.ordinal);last=r.ordinal;
 for(const key of ["module","imports","source_sha256","object_sha256"])check(r.module+" current tuple "+key,eq(r[key],a?.[key]));
 check(r.module+" known origin",!!origin);
 const provenance=isNew?"ORIGINAL641_ACCEPTED_SUCCESS_PREFIX":"ORIGINAL641_SELECTED333_INPUT";
 check(r.module+" exact provenance",r.provenance===provenance&&r.original_location===rowRoot);groups[provenance]=(groups[provenance]??0)+1;
 if(isNew){
  const t=plans.get(r.module),admitted=root.accepted.find(x=>x.module===r.module),command=origin.original_builder_result.steps[0].command;
  check(r.module+" new ordinal",r.ordinal===667+origin.position&&origin.position>=1&&origin.position<=4);
  check(r.module+" Root tuple and sizes",["module","source_sha256","object_sha256","object_bytes"].every(k=>eq(admitted[k],origin[k]))&&admitted.source_bytes===t.source_bytes&&eq(admitted.imports,t.direct_imports));
  check(r.module+" exact original source location",command[command.length-1]===absolute+rowRoot+"/"+r.module.replace(/\./g,"/")+".lean");
  check(r.module+" exact original object location",command[command.length-2]===origin.object_path&&origin.object_path===absolute+rowRoot+"/"+r.module.replace(/\./g,"/")+".olean");
 }else for(const key of ["ordinal","module","imports","source_sha256","object_sha256"])check(r.module+" unchanged prior "+key,eq(r[key],origin?.[key]));
 for(const[kind,ext]of [["source",".lean"],["object",".olean"]]){
  const e=r[kind],relative=r.module.replace(/\./g,"/")+ext,expectedSize=isNew?(kind==="source"?plans.get(r.module).source_bytes:origin.object_bytes):origin[kind].bytes;
  check(r.module+" "+kind+" relative",e.relative===relative&&canonical(e.relative));
  check(r.module+" "+kind+" suffix",e.archive_suffix===rowRoot+"/"+relative&&canonical(e.archive_suffix));
  check(r.module+" "+kind+" absolute",e.original_absolute_path===absolute+e.archive_suffix);
  check(r.module+" "+kind+" exact size",e.bytes===expectedSize&&Number.isInteger(e.bytes)&&e.bytes>0&&e.bytes<=67108864);
  check(r.module+" "+kind+" digest",e.sha256===r[kind+"_sha256"]&&/^[0-9a-f]{64}$/.test(e.sha256));
  check(r.module+" "+kind+" copied mode",e.mode==="0444"&&e.mode_semantics==="COPIED_DESTINATION_ONLY_NOT_AN_ARCHIVE_MODE_PIN");
  check(r.module+" "+kind+" all prior observation fields null",e.full_archive_member===null&&e.crc32===null&&e.archive_mode===null);
  total+=e.bytes;
 }
 check(r.module+" accepted dependencies earlier",r.imports.every(dep=>!dep.startsWith("P196.")||emitted.has(dep)));emitted.add(r.module);
}
check("Exact337 union",eq([...emitted].sort(),[...priorBy.keys(),...newBy.keys()].sort()));
check("No failed/unattempted module selected",!emitted.has(acceptance.failed_target.module)&&acceptance.unattempted_targets.every(m=>!emitted.has(m)));
check("Two exact groups",eq(groups,{"ORIGINAL641_SELECTED333_INPUT":333,"ORIGINAL641_ACCEPTED_SUCCESS_PREFIX":4}));
check("Proof674 exact total",total===261115540&&2*selected.length===674);
check("Accepted161 absent",!emitted.has("P196.UniformCapLeftTailDynamics.ShiftedPrefixCarryLifts"));
const targets=new Map(plan.targets.slice(4).map(t=>[t.module,t])),need=new Set(),seen=new Set();
function visit(m){if(targets.has(m)){if(seen.has(m))return;seen.add(m);targets.get(m).direct_imports.filter(x=>x.startsWith("P196.")).forEach(visit);}else{const a=authority.get(m);if(!a)throw Error("missing dependency "+m);if(need.has(m))return;need.add(m);a.imports.filter(x=>x.startsWith("P196.")).forEach(visit);}}
[...targets.keys()].forEach(visit);check("Full remaining22 exact337 closure",need.size===337&&[...need].every(x=>emitted.has(x)));
const closure=parse("root_authority/accepted337_closure.json");check("Complete closure rows equal selection",eq(closure.modules,selected.map(r=>({ordinal:r.ordinal,module:r.module,imports:r.imports,source_sha256:r.source_sha256,object_sha256:r.object_sha256}))));
check("Spec30 inputs",Object.keys(spec.input_pins).length===30);
for(const[k,v]of Object.entries(spec.input_pins)){check("Input exists "+k,typeof files[k]==="string");check("Input byte binding "+k,eq(v,p(files[k])));check("Input path canonical "+k,canonical(k));}
check("Selected manifest exact",eq(spec.selected_manifest,{path:"selected337_pairs.json",...p(files["selected337_pairs.json"])}));
check("Spec scope exact",spec.selected_pairs===337&&spec.selected_source_object_members===674&&spec.opened_member_body_limit===675&&spec.selected_pair_bytes===261115540&&spec.selected_total_bytes===821532118);
check("Spec groups equal",eq(spec.selected_groups,groups));
check("Spec unknown observations",spec.member_identity.full_zip_prefix_observed===false&&spec.member_identity.crc32_observed===false&&spec.member_identity.archive_modes_observed===false);
check("Spec three actual retained roots",eq(spec.member_identity.reviewed_work_roots,[rootOld,rootNew,"p196_native641_original640_copy333/runtime"]));
const rt=spec.auxiliary_runtime_archive,oldRt=oldSpec.auxiliary_runtime_archive;
for(const k of Object.keys(oldRt).filter(x=>!["archive_suffix","original_absolute_path"].includes(x)))check("Literal runtime "+k,eq(rt[k],oldRt[k]));
check("Current runtime suffix",rt.archive_suffix==="p196_native641_original640_copy333/runtime/P196_Completion36_Runtime_51818078399.zip"&&rt.original_absolute_path===absolute+rt.archive_suffix);
check("Current runtime output proven",rt.archive_suffix===plan.paths.provider_work_children.original640+"/"+plan.providers[0].runtime_archive.relative);
check("Runtime opaque total",total+rt.bytes===821532118&&rt.bytes===560416578&&spec.opened_member_body_limit===2*selected.length+1);
check("Whole-directory expanded cap",spec.guards.max_archive_expanded_bytes===1094801889&&spec.guards.max_archive_expanded_bytes===artifact.size_in_bytes);
check("Minimum transport disk formula",spec.guards.transport_disk_free_minimum_bytes===artifact.size_in_bytes+spec.selected_total_bytes+64*1024*1024&&spec.guards.transport_disk_free_minimum_bytes===1983442871);
for(const k of Object.keys(oldSpec.guards).filter(x=>!["max_archive_expanded_bytes","transport_disk_free_minimum_bytes"].includes(x)))check("Literal transport guard "+k,eq(spec.guards[k],oldSpec.guards[k]));
check("Native proof resource guards literal",eq(spec.explicit_transport_bound_delta.proof_guards,oldSpec.explicit_transport_bound_delta.proof_guards));
check("Full native resource dictionary literal",eq(parse("transport_bound_authorization.json").native_resource_dictionary,plan.resources));
check("No runtime/native author execution",parse("transport_bound_authorization.json").payload_acquired_by_author===0&&parse("transport_bound_authorization.json").nested_archives_opened===0);
const workflow=files["evidence/original_workflow.yml.txt"];
for(const rootPath of [rootOld.slice(0,-5),rootNew.slice(0,-5)])check("Actual retained upload root "+rootPath,workflow.includes("            $"+"{{ runner.temp }}/"+rootPath+"\n"));
check("Original compression0/hidden",workflow.includes("          compression-level: 0\n")&&workflow.includes("          include-hidden-files: true\n"));
check("Actual original excluded enclosing archive",workflow.includes("!$"+"{{ runner.temp }}/p196_native641_original640_copy333/P196_Original640_52065174363.zip\n"));
const codeTokens={
"ARTIFACT_ID = 17961227578":1,"ARTIFACT_BYTES = 1094801889":1,['CORE_SHA = "'+p(files["core671.json"]).sha256+'"']:1,['SPEC_SHA = "'+p(files["copy641_spec.json"]).sha256+'"']:1,
"PAIR_BYTES = 261115540":1,"MAX_TOTAL = 821532118":1,"MAX_ARCHIVE_EXPANDED = ARTIFACT_BYTES":1,"MAX_MEMBER = 64 * 1024 * 1024":1,
['MAIN_ROOT = "'+rootNew+'"']:1,['PRIOR_ROOT = "'+rootOld+'"']:1,['RUNTIME_SUFFIX = "'+rt.archive_suffix+'"']:1,
'row_root = MAIN_ROOT if module in new_targets else PRIOR_ROOT':1,'row["original_location"] == row_root':1,'expected["archive_suffix"] == row_root + "/" + relative':1,
'ORIGINAL_WORK_PREFIX + row_root + "/" + relative':1,'receipt["opened_archive_member_bodies"] <= 675':1,'len(resolved) == 675':1,'receipt["opened_archive_member_bodies"] == 675':1,
'download = work / "P196_Original641_52072994172.zip"':1,'(work / "copy641_receipt.json").write_bytes':1,'(work / "selected337_members.json").write_bytes':1,'(work / "selected337_members.partial.json").write_bytes':1,
'receipt["download_attempts"] = 1':1,'module.download_artifact(':1,'archive.open(info, "r")':1,'zipfile.ZipFile(download)':1,
'require(expanded <= MAX_ARCHIVE_EXPANDED':1,'len(infos) <= 10000':1,'require(current_prefix == prefix':1,'require(len(matches) == 1':1,
'def copy641(packet, work):':1,'return copy641(packet, work)':1};
for(const[t,n]of Object.entries(codeTokens))check("Exact code token "+t,source.split(t).length-1===n);
check("No extraction/process/acceptance call",!/\b(?:subprocess|extractall|extract|Popen|os\.system|os\.popen)\s*(?:\.|\()/.test(source));
check("Verification before token/download",source.indexOf("spec, selected, helper = verify_inputs(packet)")<source.indexOf('token = os.environ.get("P196_GITHUB_TOKEN"')&&source.indexOf('token = os.environ.get("P196_GITHUB_TOKEN"')<source.indexOf("module.download_artifact("));
check("One archive body open after resolution",source.indexOf('for expected in expected_members:')<source.indexOf('for row in selected:\n                pair =')&&source.split('archive.open(info, "r")').length===2);
check("Root published report bound in code",source.includes('root_intake["status"] == "PASS_FOUR_ORIGINALS_FAILED_FIFTH_RETAINED"')&&source.includes('for position, (origin, admitted) in enumerate(zip(originals, root_intake["accepted"]), 1):'));
const delta=parse("source_delta.json");let current=oldSource;
for(const[sn,s]of delta.stages.entries()){for(let j=s.old_offsets.length-1;j>=0;j--){const at=s.old_offsets[j];check("Forward stage"+sn+" occurrence"+j,current.slice(at,at+s.before.length)===s.before);current=current.slice(0,at)+s.after+current.slice(at+s.before.length);}}
check("Whole source forward exact",current===source);
for(const[sn,s]of [...delta.stages].reverse().entries()){for(let j=s.new_offsets.length-1;j>=0;j--){const at=s.new_offsets[j];check("Inverse stage"+sn+" occurrence"+j,current.slice(at,at+s.after.length)===s.after);current=current.slice(0,at)+s.before+current.slice(at+s.after.length);}}
check("Whole source inverse exact",current===oldSource);
const sp=parse("specification_delta.json");check("Spec before exact serialization",sp.exact_serialization_inverse.before_text===files["history/copy640_spec.json"]);check("Spec after exact serialization",sp.exact_serialization_inverse.after_text===files["copy641_spec.json"]);
function funs(s){const starts=[...s.matchAll(/^def ([A-Za-z_]\w*)\([^\n]*\):/gm)];return Object.fromEntries(starts.map((m,k)=>[m[1],s.slice(m.index,k+1<starts.length?starts[k+1].index:s.indexOf('\nif __name__',m.index)).trimEnd()]));}
const of=funs(oldSource),nf=funs(source);check("All12 functions present",Object.keys(of).length===12&&Object.keys(nf).length===12);
for(const k of ["require","sha","encoded","file_sha","canonical_local","member_name","read_pinned_json","safe_error"])check("Literal helper "+k,nf[k]===of[k]);
check("Only copier opened-body cap changes",nf.copy_selected_member===of.copy_selected_member.replace('receipt["opened_archive_member_bodies"] <= 667','receipt["opened_archive_member_bodies"] <= 675'));
check("Only main dispatch changes",nf.main===of.main.replace("return copy640(packet, work)","return copy641(packet, work)"));
const rc=consumer.receipt_expected;
check("Consumer current source/spec pins",eq(consumer.script_identity,p(source))&&eq(consumer.specification_identity,p(files["copy641_spec.json"])));
check("Consumer receipt schema/status",rc.schema==="p196-original641-selected337-byte-copy-receipt/v1"&&rc.status==="PASS_BYTE_COPY_ORIGINAL641_SELECTED337_AND_RUNTIME_ONLY"&&source.includes('"'+rc.schema+'"')&&source.includes('"'+rc.status+'"'));
for(const[k,v]of Object.entries({provider_authority_count:671,artifact_id:17961227578,artifact_run_id:52072994172,expected_zip_bytes:1094801889,copied_pairs:337,copied_source_files:337,copied_object_files:337,copied_runtime_archives:1,selected_pair_bytes:261115540,selected_bytes:821532118,opened_archive_member_bodies:675,download_attempts:1}))check("Consumer exact field "+k,rc[k]===v);
check("Consumer current exact hashes",rc.expected_zip_sha256===spec.artifact.sha256&&rc.actual_zip_sha256===spec.artifact.sha256&&rc.core671_sha256===spec.authority.core_sha256&&rc.copy_spec_sha256===p(files["copy641_spec.json"]).sha256);
for(const z of consumer.zero_counters)check("Zero receipt counter "+z,source.includes('"'+z+'": 0'));
check("Nine zero counters literal",eq(consumer.zero_counters,JSON.parse(files["history/copy640_spec.json"]).guards.original_proof_or_intake_reexecution===false?["compiler_calls","checker_calls","installer_calls","runtime_builds","old_intake_calls","acceptance_assessments","accepted_replays","original_evidence_mutations","original_log_reads"]:[]));
check("Consumer runtime literal",eq(consumer.runtime_archive,rt));
check("Consumer nested shape preserved",consumer.pair_hashes_are_nested===true&&consumer.flat_source_object_hashes_in_emitted_pair===false);
check("Consumer failure preserved",consumer.failure.caught_status==="FAILED_COPY_PARTIAL_EVIDENCE_RETAINED"&&consumer.failure.return_code===2&&consumer.failure.partial_manifest==="selected337_members.partial.json"&&consumer.failure.partial_files_retained===true);
check("Consumer no acceptance flags",rc.ready_for_new_proof_gate===false&&rc.new_acceptance_claim===false&&rc.original641_gate_or_intake_reexecuted===false&&rc.prior_authority_reused_without_reassessment===true);
for(const path of ["adopted_peers/provider333_cap7266_review.json","adopted_peers/native641_cap5959_review.json"]){const v=parse(path);check("Adopt complete report "+path,!!v.status&&typeof files[path]==="string"&&files[path].length>20000);}
return {schema:"p196-provider337-static-author-checks/v1",status:checks.every(c=>c.pass)?"PASS_STATIC_METADATA_AND_SOURCE":"FAIL",checks,check_count:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),subject_python_executed:false,subject_python_ast_executed:false,provider_executed:false,original_access:false,archive_access:false,native_executed:false,prior_checks_not_rerun:[144,7266,5959]};
}
