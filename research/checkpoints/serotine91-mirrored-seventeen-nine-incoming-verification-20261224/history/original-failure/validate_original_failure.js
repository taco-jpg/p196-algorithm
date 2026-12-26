function validateMirroredFourOriginalFailure(controller,decoded,logIdentity,sha256){
 const checks=[];const check=(ok,label)=>{if(!ok)throw Error(label);checks.push(label);};
 const prefix="r91-mirrored-four-small-following-";
 const get=(s)=>{const f=decoded.files[prefix+s];check(!!f,"present "+s);return f;};
 const json=s=>JSON.parse(get(s).text);
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const expected=JSON.parse(controller.expected_prepared_control.content),target=expected.modules[0];
 check(expected.modules.length===1&&target.endpoints.length===3,"one target full3");
 check(get("prepare/packet/control.json").text===controller.expected_prepared_control.content,"exact frozen prepared control");
 for(const s of["preflight/control.json","run/control.json"])check(same(json(s),expected),"same reviewed control "+s);
 check(same(json("run/modules/00-ElevenFiveFourMirroredFourSmallFollowing/evidence/control.json"),target),"same full source/audit endpoint control");
 const files=Array.isArray(controller.files)?controller.files:Object.entries(controller.files).map(([path,f])=>({path,...f}));
 const source=files.find(x=>x.path==="sources/ElevenFiveFourMirroredFourSmallFollowing.lean.txt");
 const audit=files.find(x=>x.path==="audits/ElevenFiveFourMirroredFourSmallFollowing.lean.txt");
 for(const s of["prepare/packet/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredFourSmallFollowing.lean","run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredFourSmallFollowing.lean"]){const f=get(s);check(f.text===source.content&&f.sha256===source.sha256&&f.bytes===source.bytes,"exact failed source "+s);}
 for(const s of["prepare/packet/audits/ElevenFiveFourMirroredFourSmallFollowing.lean.txt","run/modules/00-ElevenFiveFourMirroredFourSmallFollowing/ImportedAudit.lean"]){const f=get(s);check(f.text===audit.content&&f.sha256===audit.sha256&&f.bytes===audit.bytes,"exact unchanged full3 audit "+s);}
 const prep=json("prepare/preparation.json"),outcome=json("job-outcomes.json"),result=json("run/result.json"),mod=json("run/modules/00-ElevenFiveFourMirroredFourSmallFollowing/result.json");
 for(const [label,x]of[["preparation",prep],["outcome",outcome],["aggregate",result],["module",mod]]){check(x.source_commit==="29e1213414a23004514ac7de3b34cdc15739622e","actual candidate "+label);check(x.workflow_run==="51922233976","actual run "+label);}
 check(prep.control_sha256===controller.expected_prepared_control.sha256&&prep.payload_manifest_sha256===controller.manifest.sha256,"frozen preparation identities");
 check(prep.native_processes===0&&prep.dependency_compilations===0&&prep.dependency_replays===0&&prep.provider_proof_archives_downloaded===0,"preparation no old native");
 check(outcome.workflow_attempt==="1"&&outcome.branch==="research/serotine91-mirrored-four-small-following-verify-20261224","actual attempt and branch");
 check(same(outcome.outcomes,{PREPARE_OUTCOME:"success",RUNTIME_OUTCOME:"success",NATIVE_OUTCOME:"failure"}),"failure outcome preserved");
 check(result.status==="FAILED"&&result.native_processes===1&&result.accepted_modules.length===0&&mod.status==="FAILED"&&mod.native_processes_total===1&&mod.completed_records.length===0,"one failed compile and no accepted targets");
 const base="run/modules/00-ElevenFiveFourMirroredFourSmallFollowing/evidence/";
 const compile=json(base+"compile.json"),log=get(base+"compile.log"),dep=json(base+"dependency-reuse.json");
 check(compile.stage==="compile"&&compile.status==="FAIL"&&compile.exit_code===1,"compile failed exactly");
 check(log.text==="INTERNAL PANIC: out of memory\n"&&compile.log_sha256===log.sha256,"exact out-of-memory failure");
 check(compile.source_sha256===source.sha256&&compile.audit_source_sha256===audit.sha256,"compile bound to exact source/audit");
 check(same(compile.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200}),"unchanged bounded limits");
 check(compile.LEAN_NUM_THREADS==="1"&&compile.seconds===170.82801391499999,"actual one-thread elapsed record");
 check(compile.command[0]==="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"&&compile.command[1]==="-DwarningAsError=true"&&compile.command[2]==="-j1"&&compile.command[3]==="-o"&&compile.command.length===6,"actual strict compile command");
 check(compile.command[4].endsWith("/P196/Direct196Nongrowth/ElevenFiveFourMirroredFourSmallFollowing.olean")&&compile.command[5].endsWith("/P196/Direct196Nongrowth/ElevenFiveFourMirroredFourSmallFollowing.lean"),"exact target paths");
 check(dep.dependency_compilations===0&&dep.dependency_replays===0&&dep.accepted_prior_targets.length===0,"old dependencies never rerun");
 check(Object.keys(dep.original_dependencies).length===1,"only Foundation dependency");
 check(dep.original_dependencies["P196.Foundations.LychrelDigitSums"].object_sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4","accepted original Foundation object");
 check(sha256(get(base+"dependency-reuse.json").text)===compile.dependency_reuse_sha256,"actual dependency receipt bound");
 const runtime=json("runtime-receipt.json");
 check(runtime.artifact_id===17786433755&&runtime.bundle_sha256==="0afe2758510887ad4ed57fbe0e38e7be76732d550f2a0fc3e4ec44f650d87f80"&&runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9","same accepted runtime");
 check(runtime.records_verified===5145&&runtime.regular_files_verified===4672,"whole runtime inventory verified");
 check(runtime.native_processes_launched===0&&runtime.runtime_builds===0&&runtime.p196_compilations===0&&runtime.p196_replays===0,"runtime hydration no native");
 check(runtime.source_workflow_catalogue_failure_preserved===true,"historical runtime failure preserved");
 const copy=json("prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json");
 check(copy.carrier==="17b2cf7b36f12dc5536cda75ca7510ac842755c3"&&copy.native_processes===0&&copy.dependency_compilations===0&&copy.dependency_replays===0,"exact original Foundation copied only");
 check(copy.files.length===3&&copy.files.find(f=>f.suffix===".olean").sha256===dep.original_dependencies["P196.Foundations.LychrelDigitSums"].object_sha256,"copy receipt agrees with native dependency");
 check(Object.keys(decoded.files).length===24&&Object.keys(decoded.statuses).length===7,"complete original present/absent inventory");
 for(const [path,status]of Object.entries(decoded.statuses))check(status.status==="ABSENT","actual absence "+path);
 check(decoded.statuses[prefix+"run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredFourSmallFollowing.olean"]?.status==="ABSENT","no compiled object");
 for(const s of["replay.json","replay.log","audit.json","audit.log"])check(decoded.statuses[prefix+base+s]?.status==="ABSENT","no later native stage "+s);
 check(logIdentity.original_log_acquisitions===1&&logIdentity.original_archive_acquisitions===0,"original acquisition accounting");
 return{schema:"p196-mirrored-four-small-original-failure-validation-v1",status:"EXACT_ORIGINAL_COMPILE_OOM_NO_ACCEPTANCE",candidate:"29e1213414a23004514ac7de3b34cdc15739622e",tree:"daf9224a47c25bbfd9bc0ee8c7b210916f72123b",run:51922233976,job:160531994817,attempt:1,module:target.module,endpoints:target.endpoints,source:{bytes:source.bytes,sha256:source.sha256,git_blob:source.git_blob},audit:{bytes:audit.bytes,sha256:audit.sha256,git_blob:audit.git_blob},compile,original_log:logIdentity,decoder_checks:decoded.checks,checks,check_count:checks.length,accepted_increment:0,accepted_total:168,public_statement_unchanged:true,repair_owner:"direct196_frontier",repair_scope:"Proof factoring and bounded tactic contexts only; preserve all three full public types and full3 audit.",limitations:["No new compiled object, replay or imported audit exists.","Out of memory does not establish falsity or validity of a theorem.","P196 remains unresolved."]};
}