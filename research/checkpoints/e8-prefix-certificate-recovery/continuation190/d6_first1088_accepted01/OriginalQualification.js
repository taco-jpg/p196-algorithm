function reviewD6First1088Original(){
 const H=eval(load("RootRecoveryUtilitiesSource")),reg=load("RootD6NativeBodyRegistry"),M=load("RootD6NativeManifest"),T=load("RootD6Target"),review=load("RootD6ModuleOriginalReview"),checks=[],ck=(name,v)=>checks.push({name,pass:!!v}),same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),eq=(a,b)=>!!a&&!!b&&(a.git_blob??a.git_blob_sha)===(b.git_blob??b.git_blob_sha)&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const body=p=>load(reg.find(x=>x.relative===p).key+"Text"),json=p=>JSON.parse(body(p)),pin=p=>reg.find(x=>x.relative===p).pin;
 const plan=json("controls/plan.json"),R=json("RESTORE_RECEIPT.json"),F=load("RootD6Frozen514Restore"),C=json("RESTORE_CACHE_RECEIPT.json"),I=json("RESTORE_CACHE_INDEX.json"),runtime=json("RUNTIME.json"),native=json("NATIVE_PLAN.json"),boot=json("BOOTSTRAP.json"),job=json("JOB.json"),scope=json("SCOPE.json"),summary=json("SUMMARY.json"),row=summary.results[0];
 ck("exact original activation and attempt",job.GITHUB_SHA==="8ab98560998d5fbde39d17597f539c89915166e4"&&job.GITHUB_RUN_ID==="52593336571"&&job.GITHUB_RUN_ATTEMPT==="1"&&job.GITHUB_REF==="refs/heads/research/e8-prefix-certificate-recovery-continuation86");
 ck("original bootstrap agrees",boot.workflow_commit===job.GITHUB_SHA&&boot.run_id===job.GITHUB_RUN_ID&&boot.run_attempt===1);
 ck("manifest frozen whole plan",eq(M.plan,pin("controls/plan.json"))&&eq(native.frozen_plan,M.plan)&&same(native.modules,plan.groups.d6first1088));
 for(const n of ["plan.json","controller.py","gate.py"])ck("exact bootstrap control "+n,eq(boot.controls[n],pin("controls/"+n)));
 ck("original runtime pinned Lean419",runtime.lean_sha256===plan.runtime.lean_sha256&&runtime.compiler_archive_bytes===plan.runtime.lean_archive_bytes&&runtime.lean_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
 ck("exact original official checker",runtime.checker_source_commit===plan.runtime.checker_source_commit&&runtime.checker_source_tree===plan.runtime.checker_source_tree&&runtime.checker_sha256===plan.runtime.historical_checker_sha256&&runtime.checker_matches_historical_binary===true);
 ck("actual invocation uses bound runtime",["lean","lean_sha256","checker","checker_sha256"].every(k=>native.runtime[k]===runtime[k]));
 ck("original restoration logical plan",eq(R.plan,load("RootD6Frozen514RestorePin"))&&eq(plan.restore_plan,R.plan));
 ck("actual514 source object restoration",R.status==="EXACT_ACCEPTED_SOURCE_OBJECT_PAIRS_RESTORED_NO_OLD_PROOF_REPEAT"&&R.module_count===514&&R.file_count===1028&&R.files.length===1028&&R.total_bytes===512082051&&native.accepted_module_count===514&&F.files.length===1028);
 const paths=new Map(R.files.map(x=>[x.relative,x]));ck("unique1028 restored paths",paths.size===1028);
 for(const f of F.files){const r=paths.get(f.relative);ck("exact original restored descriptor "+f.relative,!!r&&same(f,Object.fromEntries(Object.keys(f).map(k=>[k,r[k]])))&&r.local==="/tmp/p196-root190-d6first1088/"+f.relative);}
 ck("exact restored total",R.files.reduce((n,x)=>n+x.bytes,0)===512082051);
 const mods=new Map();for(const f of R.files){if(!mods.has(f.module))mods.set(f.module,new Set());mods.get(f.module).add(f.kind);}
 ck("all514 complete source object pairs",mods.size===514&&[...mods.values()].every(x=>x.size===2&&x.has("source")&&x.has("object")));
 ck("original source imports restored",T.original_source_record.imports.every(m=>mods.has(m)));
 ck("new source not a restored accepted provider",!mods.has(T.module));
 ck("cache original index exact sealed pin",pin("RESTORE_CACHE_INDEX.json").git_blob_sha==="17ca45fd266847c31d91c9a8bfbaf1d66f909c3f"&&eq(C.cache_index,pin("RESTORE_CACHE_INDEX.json"))&&eq(C.restore_plan,R.plan)&&eq(I.restore_plan,R.plan));
 ck("cache inventory unchanged",C.bundles.length===33&&I.bundles.length===33&&C.cached_blob_count===560&&C.uncached_blob_count===484&&C.physical_blob_count===1044&&C.cached_bytes===I.cached_bytes&&C.uncached_bytes===I.uncached_bytes&&C.total_physical_bytes===I.total_physical_bytes);
 for(let i=0;i<I.bundles.length;i++){const a=I.bundles[i],b=C.bundles[i];ck("original verified cache carrier "+i,b.bytes_verified===true&&b.ordinal===i&&same(a,Object.fromEntries(Object.keys(a).map(k=>[k,b[k]]))));}
 ck("cache still requires every logical file validation",C.per_file_validation==="UNCHANGED_BLOB_GIT_SIZE_SHA256_ASSERT_REMAINS_REQUIRED"&&C.uncached_policy==="UNCHANGED_ORIGINAL_BLOB_API_AND_HASH_VALIDATION");
 ck("zero old proof and original archive operations",[R,C,scope,M].every(x=>x.old_compile===0&&x.old_replay===0&&x.original_artifact_requests===0)&&runtime.P196_proof_compile===0&&runtime.P196_proof_replay===0&&native.old_compile===0&&native.old_replay===0);
 ck("closed exact23 new original module checks",review.status==="CLOSED_ORIGINAL_STRICT_REPLAY_IMPORTED_FULL_TYPE"&&review.checks.length===23&&review.checks.every(x=>x.pass));
 ck("controller exactly one module",summary.complete===true&&summary.group==="d6first1088"&&summary.results.length===1&&row.module===T.module);
 ck("controller explicitly accepts three original stages",row.status==="PASS_STRICT_REPLAY_IMPORTED_AXIOMS"&&row.driver_exit===0);
 ck("controller source endpoint exact",eq(row.source_pin,T.source_pin)&&same(row.endpoints,T.endpoints));
 ck("controller original object unchanged",eq(row.object,review.object));
 ck("controller actual imports exact",same(row.imports,T.original_source_record.imports));
 ck("controller and original gate permitted axioms agree",same(row.endpoint_axioms,review.result.endpoint_axioms));
 const obj=load("RootD6OriginalObjectTree"),src=load("RootD6OriginalSourceTree"),op=obj.tree.filter(x=>x.type==="blob"),sp=src.tree.filter(x=>x.type==="blob");
 ck("physical source tree original identity",!src.truncated&&sp.length===1&&sp[0].path===T.relative&&sp[0].sha===T.source_pin.git_blob&&sp[0].size===T.source_pin.bytes&&sp[0].mode==="100644");
 ck("physical original object exists once",!obj.truncated&&op.length===1&&op[0].path===T.module.replaceAll(".","/")+".olean"&&op[0].sha===review.object.git_blob&&op[0].size===review.object.bytes&&op[0].mode==="100644");
 const source=body("input_sources/"+T.relative);
 ck("four exact private kernel decisions and three internal joins",(source.match(/decide \+kernel/g)||[]).length===4&&(source.match(/ValidRange\.join/g)||[]).length===3&&![...source.matchAll(/\b(sorry|admit|native_decide|axiom)\b/g)].length);
 ck("exact new contiguous1024 interval",same(T.original_source_record.range,{start:1088,count:1024,end_exclusive:2112}));
 const original_files=Object.fromEntries(reg.map(x=>[x.relative,{pin:x.pin,text:load(x.key+"Text")}]));
 const result={schema:"p196.root190.d6-first1088-original-native-review.v1",status:checks.every(c=>c.pass)?"CLOSED_ORIGINAL_D6_NATIVE_ROOT_ADMISSION_READY":"REVIEW_FAILURE",scope:{run:52593336571,job:162740225793,activation:job.GITHUB_SHA,group:"d6first1088",new_modules:1,new_endpoints:1,new_indices:1024,range:[1088,2112],private_checks:4,internal_typed_joins:3},original_publication:review.publication,manifest:load("RootD6NativeManifestPin"),target:T,module_review:review,module_checks:23,common_checks:checks,counts:{common:checks.length,module:23,total:checks.length+23,failed:checks.filter(x=>!x.pass)},frozen_restore:load("RootD6Frozen514RestorePin"),complete_frozen_restore:F,complete_original_texts:original_files,physical_original_source_tree:src,physical_original_object_tree:obj,worker_delta:load("RootD6WorkerInverse"),worker_code:load("RootD6CurrentWorkerCode"),operations:{native:0,accepted_compile:0,accepted_replay:0,binary_body_requests:0,original_artifact_requests:0,original_joblog_requests:0},HeadRigid7:"UNPROVED",P196:"UNRESOLVED"};
 store("RootD6OriginalQualification",result);return result;
}
