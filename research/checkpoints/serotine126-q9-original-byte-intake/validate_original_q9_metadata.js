function validateQ9OriginalIntake(load,H) {
const checks=[],failures=[];
const check=(id,ok,detail=null)=>{const r={id,pass:Boolean(ok),detail};checks.push(r);if(!ok)failures.push(r);};
const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
const eq=(a,b)=>canon(a)===canon(b);
const get=p=>load("q9OriginalIntake_member_"+p+"_json"),body=p=>load("q9OriginalIntake_member_"+p),pin=p=>load("q9OriginalIntake_member_"+p+"_record");
const module="P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic";
const sourcePath="actual-target-files/"+module.replaceAll(".","/")+".lean",objectPath="actual-target-files/"+module.replaceAll(".","/")+".olean",auditPath="actual-imported-audits/ImportedAudit1.lean.txt";
const head="b46cca6756f55d4925c26d7aa4efa9bd9419a906",sourceOrigin="13191d6e78329053e67606473991c8906b217e94";
const a=JSON.parse(load("q9CustodyReview_originalAcceptance")),maps=load("q9OriginalIntake_members"),fm=load("q9OriginalIntake_manifest"),tr=load("q9OriginalIntake_transportReceipt");
const artifact=get("artifact-bindings.json"),context=get("dependency-context.json"),scope=get("controls/scope.json"),closure=get("controls/minimal-dependency-closure.json"),intake=get("controls/INTAKE.json");
const mod=get("accepted-modules/"+module+".json"),cohort=get("accepted-targets.json"),result=get("native-attempt-result.json"),identity=get("actual-run-identity.json"),inventory=get("actual-context-inventory.json");
const src=body(sourcePath),audit=body(auditPath),review=get("controls/reviews/Nine.COMBINED_REVIEW.json"),zip=load("q9OriginalIntake_zipResult"),obj=load("q9OriginalIntake_objectResult"),carrier=load("q9OriginalIntake_commit");

check("original_acceptance_readback",load("q9OriginalIntake_originalAcceptanceReadback")===true,load("q9OriginalIntake_originalAcceptanceRecord"));
check("carrier_parent_tree",carrier.sha==="4f484d6af3364e98e0b80d2543ba63ff5e93380c"&&carrier.tree.sha==="fb23c05ecd0a2b99e2b2d04f55094623ce6c3cfe"&&carrier.parents.length===1&&carrier.parents[0].sha==="c6b5124dbc23787499ebeef1cd317a8346d11cca");
check("original_run",a.original_run.id===51785343977&&a.original_run.run_attempt===1&&a.original_run.head_sha===head&&a.original_run.conclusion==="success"&&a.original_run.status==="completed");
const job=a.original_jobs.jobs[0];
check("original_job",a.original_jobs.total_count===1&&job.id===160094092615&&job.run_id===51785343977&&job.head_sha===head&&job.conclusion==="success");
const originalArtifact=a.original_artifact_metadata.artifacts.find(x=>x.id===17847833768);
check("original_artifact",originalArtifact&&originalArtifact.size_in_bytes===15856036&&originalArtifact.digest==="sha256:"+zip.sha256&&originalArtifact.name==="serotine95-fifth-tuple-nine-arithmetic-r2-evidence-51785343977-1");
check("zip_stream",zip.bytes===15856036&&zip.sha256==="9fd389aaaab59fd42a48fef759f9d124394da32cdc3fda71c6f30e545880cca3"&&zip.git_blob==="43486fa5ed938bc52ef6c14d1cc4c50a3d359b07"&&zip.chunks===8&&load("q9OriginalIntake_zipState").finished===true,zip);
check("object_stream",obj.bytes===24831688&&obj.sha256==="6e28c972dbed060aa05680c27d8030adf089df8fd5a0ca9737f8227e7dd9cb47"&&obj.git_blob==="42a863e99d30bde412a6b9f59ce6971d5e73df59"&&obj.crc32==="a4d7f53e"&&obj.chunks===12&&load("q9OriginalIntake_objectState").finished===true,obj);
check("object_member_stream_link",maps.members[objectPath].bytes===obj.bytes&&maps.members[objectPath].sha256===obj.sha256&&maps.members[objectPath].git_blob===obj.git_blob&&maps.members[objectPath].crc32===obj.crc32);
check("successful_chunk_count",load("q9OriginalIntake_chunkReceipts").length===20&&load("q9OriginalIntake_binaryGetCount")===21,{successful_chunks:20,attempts:21,initial_non_utf8_rejection:1});
check("transport_original_link",tr.original.run_id===51785343977&&tr.original.job_id===160094092615&&tr.original.head_sha===head&&tr.original.artifact_id===17847833768&&tr.original.artifact_sha256===zip.sha256&&tr.original_archive_bytes===zip.bytes&&tr.selected_object_sha256===obj.sha256&&tr.selected_object_bytes===obj.bytes);
check("member_counts",maps.member_count===128&&maps.manifest_pin_count===127&&Object.keys(maps.members).length===128&&Object.keys(artifact.files).length===127);
check("member_sets",eq(Object.keys(maps.members).sort(),[...Object.keys(artifact.files),"artifact-bindings.json"].sort()));
check("original_manifest_link",artifact.head===head&&artifact.mode==="standalone"&&artifact.base===scope.activation_base&&maps.original_manifest_sha256===pin("artifact-bindings.json").sha256&&tr.original_manifest_sha256===pin("artifact-bindings.json").sha256);
const perMember=[];
for(const[p,m]of Object.entries(maps.members)){
 const f=fm.files[m.carrier_path],original=artifact.files[p];
 const safe=!p.startsWith("/")&&!p.includes("\\")&&!p.split("/").some(v=>v===".."||v===""||v===".")&&m.carrier_path==="members/"+p&&Number.isSafeInteger(m.bytes)&&m.bytes>=0&&m.bytes<=67108864&&/^[0-9a-f]{8}$/.test(m.crc32);
 perMember.push({member:p,safe,carrier_pin:!!f&&f.bytes===m.bytes&&f.sha256===m.sha256&&f.git_blob===m.git_blob&&f.role==="unchanged-original-zip-member",original_pin:p==="artifact-bindings.json"||original?.bytes===m.bytes&&original?.sha256===m.sha256});
}
check("all_128_member_paths",perMember.every(x=>x.safe),{count:128});
check("all_128_carrier_member_pins",perMember.every(x=>x.carrier_pin),{count:128});
check("all_127_original_manifest_pins",perMember.every(x=>x.original_pin),{count:127});
check("total_original_member_bytes",Object.values(maps.members).reduce((n,x)=>n+x.bytes,0)===maps.uncompressed_bytes&&maps.uncompressed_bytes===38125799);
const textRecords=(load("q9OriginalIntake_smallTextPaths")||[]).map(p=>({member:p,...pin(p)}));
for(const p of load("q9OriginalIntake_smallTextPaths")||[]){
 const actual=pin(p),m=maps.members[p];check("authenticated_text:"+p,actual&&actual.bytes===m.bytes&&actual.sha256===m.sha256&&actual.git_blob_sha1===m.git_blob&&actual.crc32===m.crc32);
}


check("source_equal_original",src===a.accepted_original_source&&src===body("original-target-inputs/"+module+"/source.lean.txt"));
check("audit_equal_original",audit===a.accepted_original_imported_audit&&audit===body("ImportedAudit1.lean.txt")&&audit===body("original-target-inputs/"+module+"/audit.lean.txt"));
const imports=[...src.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]);
check("direct_import_foundation_only",eq(imports,["P196.Foundations.LychrelDigitSums"]));
check("no_unjustified_constructs",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(src.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
check("source_review",review.reviewed_commit===sourceOrigin&&review.source.sha256===pin(sourcePath).sha256&&review.source.git_blob_sha1===pin(sourcePath).git_blob_sha1&&review.audit.sha256===pin(auditPath).sha256&&review.audit.git_blob_sha1===pin(auditPath).git_blob_sha1&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.checks_failed===0&&review.blockers.length===0&&review.full_expanded_audit_matches_public_type_byte_for_byte===true);
check("source_review_file_identity",pin("controls/reviews/Nine.COMBINED_REVIEW.json").sha256===a.source_api_review.sha256&&pin("controls/reviews/Nine.COMBINED_REVIEW.json").git_blob_sha1===a.source_api_review.git_blob);
const rootReview=get("controls/ROOT_CONTROL_REVIEW.json");
check("root_review_file_identity",pin("controls/ROOT_CONTROL_REVIEW.json").bytes===scope.root_control_review.bytes&&pin("controls/ROOT_CONTROL_REVIEW.json").sha256===scope.root_control_review.sha256&&pin("controls/ROOT_CONTROL_REVIEW.json").git_blob_sha1===scope.root_control_review.git_blob&&rootReview.status==="PASS"&&rootReview.checks_failed===0&&rootReview.blockers.length===0);
const examples=[...audit.matchAll(/^example\b([\s\S]*?) := by\n([\s\S]*?)(?=\n#print axioms)/gm)];
check("six_expanded_examples",examples.length===6);
function binderNames(header){
 const names=[];let i=0;
 while(i<header.length){
  while(i<header.length&&/\s/.test(header[i]))i++;
  if(header[i]!=="(")break;
  const start=++i;let depth=1;
  while(i<header.length&&depth){if(header[i]==="(")depth++;else if(header[i]===")")depth--;i++;}
  if(depth)throw new Error("unbalanced binder");
  const group=header.slice(start,i-1),sep=group.indexOf(":");
  if(sep<0)throw new Error("binder no colon");
  names.push(...group.slice(0,sep).trim().split(/\s+/));
 }
 return names;
}
const typeRecords=[];
for(let i=0;i<a.accepted_public_source_statements.length;i++){
 const p=a.accepted_public_source_statements[i],name=p.endpoint.split(".").at(-1),needle="theorem "+name;
 const start=src.indexOf(needle),end=src.indexOf(" := by",start),full=src.slice(start,end).trimEnd();
 check("original_public_type:"+name,start>=0&&end>start&&full===p.source_type);
 const bare=full.slice(needle.length).trim(),auditBare=examples[i]?.[1].trim();
 check("expanded_type:"+name,bare===auditBare,{bytes:H.pin(bare).bytes,sha256:H.pin(bare).sha256});
 const args=binderNames(bare),call=examples[i]?.[2].trim().match(/^exact\s+(\S+)\s+([\s\S]+)$/);
 check("positional_arguments:"+name,call&&call[1]===p.endpoint&&eq(call[2].trim().split(/\s+/),args),{arguments:args.length});
 const old=review.type_checks.find(x=>x.endpoint===name), raw=src.slice(start+needle.length,end)+" ", rawAudit=examples[i][1]+" ";
 check("raw_expanded_type:"+name,raw===rawAudit);
 check("source_review_type_digest:"+name,old&&old.type_sha256===H.pin(raw).sha256&&old.raw_source_type_bytes===H.pin(raw).bytes);
 typeRecords.push({endpoint:p.endpoint,source_type:full,expanded_type:bare,type_bytes:H.pin(bare).bytes,type_sha256:H.pin(bare).sha256,raw_expanded_type:raw,raw_type_bytes:H.pin(raw).bytes,raw_type_sha256:H.pin(raw).sha256,arguments:args.length});
}
const axioms={};
for(const r of body("logs/01-compile.log").matchAll(/'([^']+)' depends on axioms: \[([\s\S]*?)\]/g))axioms[r[1]]=r[2].split(",").map(x=>x.trim()).sort();
check("compile_audit_output_equal",body("logs/01-compile.log")===body("logs/01-audit.log"));
check("actual_six_axiom_sets",Object.keys(axioms).length===6&&eq(axioms,mod.observed_axioms)&&Object.values(axioms).every(v=>eq(v,["Classical.choice","Quot.sound","propext"])),axioms);
check("audit_query_names",eq([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),mod.endpoints));
check("source_query_names",eq([...src.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1].includes(".")?x[1]:module+"."+x[1]),mod.endpoints));


check("run_identity",identity.github_run_id==="51785343977"&&identity.github_run_attempt==="1"&&identity.source_commit===head&&identity.full_cohort_acceptance_present===true&&identity.canonical_verifier_invoked===false&&identity.canonical_ledger_written===false);
check("frozen_scope",eq(scope,a.frozen_scope)&&scope.status==="FROZEN"&&scope.new_module_count===1&&scope.new_endpoint_count===6&&scope.native_stage_count===3);
check("module_receipt",mod.status==="STANDALONE_ACCEPTED_MODULE"&&mod.module===module&&mod.source_commit===head&&mod.original_source_packet_commit===sourceOrigin&&mod.source_bytes===pin(sourcePath).bytes&&mod.source_sha256===pin(sourcePath).sha256&&eq(mod.object,{bytes:obj.bytes,sha256:obj.sha256}));
check("module_original_log_equality",eq(mod,a.original_receipts.find(x=>x.marker.endsWith("_MODULE_ACCEPTED")).value));
check("cohort_receipt",eq(Object.keys(cohort.modules),[module])&&eq(cohort.modules[module],mod)&&cohort.endpoint_count===6&&cohort.explicit_imported_types===6&&cohort.strict_compilations===1&&cohort.official_same_object_replays===1&&cohort.native_processes===3&&cohort.old_source_object_files_unchanged===8);
check("null_target_trace_and_key",mod.trace===null&&mod.canonical_replay_key===null&&mod.ledger_written===false&&mod.canonical_verifier_invoked===false&&cohort.new_trace_files===0&&cohort.new_ledger_entries===0&&cohort.canonical_replay_ledger_used===false);
const receipts=[];
for(const kind of ["compile","replay","audit"]){
 const path="stages/01-"+kind+".json",r=get(path),started=get("stages/01-"+kind+".started.json");
 const logged=a.original_receipts.find(x=>x.marker.endsWith("_STAGE")&&x.value.name==="01-"+kind);
 const loggedValue={...logged.value};delete loggedValue.name;
 check("original_logged_stage:"+kind,eq(r,loggedValue));
 check("pass_stage:"+kind,r.kind===kind&&r.module===module&&r.status==="PASS"&&r.returncode===0&&r.failure===null&&r.interrupted===false&&r.timed_out===false&&r.warning_seen===false);
 check("unchanged_stage_source:"+kind,r.source_hashes_before[module]===pin(sourcePath).sha256&&r.source_hashes_after[module]===pin(sourcePath).sha256&&Object.keys(r.source_hashes_before).length===1);
 check("same_stage_object:"+kind,eq(r.object_hashes_after[module],mod.object)&&(kind==="compile"?r.object_hashes_before[module]===null:eq(r.object_hashes_before[module],mod.object)));
 check("stage_context:"+kind,r.dependency_context_sha256===pin("dependency-context.json").sha256&&eq(r.direct_dependency_bindings,{"P196.Foundations.LychrelDigitSums":context.dependencies["P196.Foundations.LychrelDigitSums"].object}));
 check("stage_resources:"+kind,eq(r.cpu_affinity,[0])&&r.address_space_limit_bytes===8589934592&&r.aggregate_wall_seconds<1200&&r.elapsed_seconds>0&&r.environment.LEAN_NUM_THREADS==="1"&&r.environment.KERNEL_REPLAY_JOBS==="1"&&r.environment.KERNEL_REPLAY_BATCH_SIZE==="1");
 const expectedCommand=kind==="replay"?[context.toolchain.checker.path,"-v",module]:kind==="compile"?[context.toolchain.lean.path,"-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true","-o",module.replaceAll(".","/")+".olean",module.replaceAll(".","/")+".lean"]:[context.toolchain.lean.path,"-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true","ImportedAudit1.lean"];
 check("stage_command:"+kind,eq(r.command,expectedCommand),r.command);
 check("started_receipt:"+kind,eq(started.command,r.command)&&eq(started.environment,r.environment)&&eq(started.direct_dependency_bindings,r.direct_dependency_bindings)&&eq(started.object_hashes_before,r.object_hashes_before)&&eq(started.source_hashes_before,r.source_hashes_before)&&started.timeout_seconds>0&&started.timeout_seconds<=1200);
 check("stage_log_identity:"+kind,r.log_sha256===pin("logs/01-"+kind+".log").sha256);
 const rp=mod.stage_receipts.find(x=>x.name==="01-"+kind);
 check("stage_receipt_hash:"+kind,rp&&rp.sha256===pin(path).sha256&&rp.status==="PASS");
 receipts.push({name:"01-"+kind,kind,status:r.status,elapsed_seconds:r.elapsed_seconds,...pin(path),log:pin("logs/01-"+kind+".log")});
}
check("replay_log",body("logs/01-replay.log")==="replaying "+module+"\n");
check("native_result",result.status==="STANDALONE_ACCEPTED_ALL_TARGETS"&&result.mode==="standalone"&&result.native_stage_count===3&&eq(result.completed_modules,[module])&&eq(result.produced_objects,{[module]:mod.object})&&eq(result.receipts,mod.stage_receipts)&&result.aggregate_wall_seconds<1200);


check("old_context_counts",context.old_module_count===4&&context.source_object_files===8&&context.old_builds===0&&context.old_replays===0&&context.new_tool_builds===0&&context.lake_trace_synthesized===false&&context.ledger_written===false&&closure.project_module_count===4&&eq(Object.keys(context.dependencies).sort(),scope.selected_old_modules.slice().sort()));
for(const c of closure.modules){
 const actual=context.dependencies[c.module];
 check("old_dependency:"+c.module,actual&&eq(actual.source,{bytes:c.source_bytes,sha256:c.source_sha256})&&eq(actual.object,{bytes:c.object_bytes,sha256:c.object_sha256})&&eq(inventory.files[actual.source_relative_path],actual.source)&&eq(inventory.files[actual.object_relative_path],actual.object),actual);
}
check("context_inventory",Object.keys(inventory.files).length===11&&inventory.original_dependency_native_calls===0&&eq(inventory.files[module.replaceAll(".","/")+".lean"],{bytes:pin(sourcePath).bytes,sha256:pin(sourcePath).sha256})&&eq(inventory.files[module.replaceAll(".","/")+".olean"],mod.object)&&eq(inventory.files["ImportedAudit1.lean"],{bytes:pin(auditPath).bytes,sha256:pin(auditPath).sha256}));
check("context_control_hashes",context.scope_sha256===pin("controls/scope.json").sha256&&context.closure_sha256===pin("controls/minimal-dependency-closure.json").sha256&&context.intake_sha256===pin("controls/INTAKE.json").sha256&&scope.intake_sha256===pin("controls/INTAKE.json").sha256&&cohort.dependency_context_sha256===pin("dependency-context.json").sha256);
check("runtime_identity",context.checker_source_commit===closure.runtime.checker_commit&&context.toolchain.lean.sha256===closure.toolchain.lean.sha256&&context.toolchain.checker.sha256===closure.toolchain.checker.sha256&&context.toolchain.checker.sha256===mod.checker.sha256&&context.toolchain.lean.sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&context.toolchain.checker.sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
check("runtime_manifest_hashes",maps.members["actual-provider-files/runtime_manifest.json"].sha256===closure.runtime.manifest_sha256&&maps.members["runtime_manifest.original.json"].git_blob===maps.members["actual-provider-files/runtime_manifest.json"].git_blob);
check("standard_import_identity",eq(context.standard_imports.map(x=>({module:x.module,sha256:x.sha256})),closure.standard_imports.map(x=>({module:x.module,sha256:x.sha256}))));
check("old_keys_not_transferred",mod.canonical_replay_key===null&&closure.modules.slice(0,3).every(x=>typeof x.original_accepted_key==="string")&&closure.modules[3].original_accepted_key===null);
check("actual_whole_zip_tree_entry",load("q9OriginalIntake_directory").some(x=>x.name==="original-artifact.zip"&&x.type==="file"&&x.sha===zip.git_blob&&x.size===15856036));
check("actual_whole_target_object_tree_entry",load("q9OriginalIntake_targetDirectory").some(x=>x.name==="OuterElevenNineFifthTupleNineArithmetic.olean"&&x.type==="file"&&x.sha===obj.git_blob&&x.size===24831688));
return {schema:"p196-q9-original-intake-executed-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:failures.length,checks,failures,types:typeRecords,observed_axioms:axioms,stages:receipts,source:pin(sourcePath),audit:pin(auditPath),direct_imports:imports,per_member_metadata_checks:perMember,authenticated_text_members:textRecords,original_proof_native_calls:0,original_zip_decompressed_again:false};
}

