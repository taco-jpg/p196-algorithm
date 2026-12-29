function reviewD5Next3Original(){
 const H=eval(load("RootRecoveryUtilitiesSource")),reg=load("RootD5NextNativeBodyRegistry"),M=load("RootD5NewFirst3Manifest"),T=load("RootD5NextTargets")[0],review=load("RootD5NextModuleReviews")[0],checks=[],ck=(name,v)=>checks.push({name,pass:!!v}),same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),eq=(a,b)=>!!a&&!!b&&(a.git_blob??a.git_blob_sha)===(b.git_blob??b.git_blob_sha)&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const body=p=>load(reg.find(x=>x.relative===p).key+"Text"),json=p=>JSON.parse(body(p)),pin=p=>reg.find(x=>x.relative===p).pin;
 const plan=json("controls/plan.json"),R=json("RESTORE_RECEIPT.json"),F=load("RootD6Frozen514Restore"),C=json("RESTORE_CACHE_RECEIPT.json"),I=json("RESTORE_CACHE_INDEX.json"),runtime=json("RUNTIME.json"),native=json("NATIVE_PLAN.json"),boot=json("BOOTSTRAP.json"),job=json("JOB.json"),scope=json("SCOPE.json"),summary=json("SUMMARY.json"),row=summary.results[0];
 ck("exact original activation and attempt",job.GITHUB_SHA==="a96e3f284a3f9f5ab2c2d4af08965f59eec132ab"&&job.GITHUB_RUN_ID==="52598866327"&&job.GITHUB_RUN_ATTEMPT==="1"&&job.GITHUB_REF==="refs/heads/research/e8-prefix-certificate-recovery-continuation86");
 ck("original bootstrap agrees",boot.workflow_commit===job.GITHUB_SHA&&boot.run_id===job.GITHUB_RUN_ID&&boot.run_attempt===1);
 ck("manifest frozen whole plan",eq(M.plan,pin("controls/plan.json"))&&eq(native.frozen_plan,M.plan)&&same(native.modules,plan.groups.d5tail34prefix5));
 for(const n of ["plan.json","controller.py","gate.py"])ck("exact bootstrap control "+n,eq(boot.controls[n],pin("controls/"+n)));
 ck("original runtime pinned Lean419",runtime.lean_sha256===plan.runtime.lean_sha256&&runtime.compiler_archive_bytes===plan.runtime.lean_archive_bytes&&runtime.lean_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
 ck("exact original official checker",runtime.checker_source_commit===plan.runtime.checker_source_commit&&runtime.checker_source_tree===plan.runtime.checker_source_tree&&runtime.checker_sha256===plan.runtime.historical_checker_sha256&&runtime.checker_matches_historical_binary===true);
 ck("actual invocation uses bound runtime",["lean","lean_sha256","checker","checker_sha256"].every(k=>native.runtime[k]===runtime[k]));
 ck("original restoration logical plan",eq(R.plan,load("RootD6Frozen514RestorePin"))&&eq(plan.restore_plan,R.plan));
 ck("actual514 source object restoration",R.status==="EXACT_ACCEPTED_SOURCE_OBJECT_PAIRS_RESTORED_NO_OLD_PROOF_REPEAT"&&R.module_count===514&&R.file_count===1028&&R.files.length===1028&&R.total_bytes===512082051&&native.accepted_module_count===514&&F.files.length===1028);
 const paths=new Map(R.files.map(x=>[x.relative,x]));ck("unique1028 restored paths",paths.size===1028);
 for(const f of F.files){const r=paths.get(f.relative);ck("exact original restored descriptor "+f.relative,!!r&&same(f,Object.fromEntries(Object.keys(f).map(k=>[k,r[k]])))&&r.local==="/tmp/p196-root190-d5tail34prefix5/"+f.relative);}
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

 const modules=load("RootD5NextModuleReviews"),targets=load("RootD5NextTargets"),pubs=load("RootD5NextPublications"),manifests=["RootD5NewFirst1Manifest","RootD5NewFirst2Manifest","RootD5NewFirst3Manifest"].map(k=>load(k)),oldProviders=load("RootD5Accepted15Providers");
 ck("exact original inventory first3 of5",same(targets.map(x=>({module:x.module,source_pin:x.source_pin,endpoints:x.endpoints})),plan.groups.d5tail34prefix5.slice(0,3).map(x=>({module:x.module,source_pin:x.source_pin,endpoints:x.endpoints}))));
 ck("all three genuinely new modules",targets.every(t=>!oldProviders.records.some(r=>r.module===t.module)));
 for(let i=0;i<3;i++){
  const r=modules[i],t=targets[i],mf=manifests[i],row=mf.summary.results.find(x=>x.module===t.module),files=mf.files;
  ck("new module"+i+" exact23 passed gates",r.status==="CLOSED_ORIGINAL_STRICT_REPLAY_IMPORTED_FULL_TYPE"&&r.checks.length===23&&r.checks.every(x=>x.pass));
  ck("controller"+i+" exact selected entry",!!row&&row.module===t.module&&same(row.endpoints,t.endpoints)&&eq(row.source_pin,t.source_pin));
  ck("controller"+i+" admits original stages",row.status==="PASS_STRICT_REPLAY_IMPORTED_AXIOMS"&&row.driver_exit===0);
  ck("controller"+i+" unchanged object",eq(row.object,r.object));
  ck("controller"+i+" exact imports and axioms",same(row.imports,t.original_source_record.imports)&&same(row.endpoint_axioms,r.result.endpoint_axioms));
  ck("each original native invocation same whole body"+i,eq(files.find(x=>x.relative==="NATIVE_PLAN.json"),pin("NATIVE_PLAN.json"))&&eq(files.find(x=>x.relative==="RESTORE_RECEIPT.json"),pin("RESTORE_RECEIPT.json")));
  const obj=load("RootD5Physical"+i+"new_objects"),src=load("RootD5Physical"+i+"input_sources");
  ck("physical original source"+i,src.length===1&&src[0].sha===t.source_pin.git_blob&&src[0].size===t.source_pin.bytes&&src[0].type==="file"&&src[0].path===pubs[i].prefix+"/input_sources/"+t.relative);
  ck("physical original object"+i,obj.length===1&&obj[0].sha===r.object.git_blob&&obj[0].size===r.object.bytes&&obj[0].type==="file"&&obj[0].path===pubs[i].prefix+"/"+r.object.relative);
  const sourceFile=files.find(x=>x.relative==="input_sources/"+t.relative),sourceBody=load(reg.find(x=>x.pin.git_blob_sha===sourceFile.git_blob).key+"Text");
  ck("four original256 private checks and three joins"+i,(sourceBody.match(/decide \+kernel/g)||[]).length===4&&(sourceBody.match(/ValidRange\.join/g)||[]).length===3&&!/\b(sorry|admit|native_decide|axiom)\b/.test(sourceBody));
 }
 const result={schema:"p196.root190.d5-new-original-first3-review.v1",status:checks.every(c=>c.pass)?"CLOSED_ORIGINAL_NEW_D5_FIRST3":"REVIEW_FAILURE",scope:{run:52598866327,job:162759243668,activation:job.GITHUB_SHA,group:"d5tail34prefix5",new_modules:3,new_endpoints:3,new_indices:3072,range:[56384,59456],native_sequences:[1,2,3],original_d5bulk03_sequences:[6,7,8],later_modules_not_inferred:true},reused_worker_basis:load("RootD6QualificationCodePublishedPin"),common_worker_changes:[["function reviewD6First1088Original()","function reviewD5Next3Original()"],["load(\"RootD6NativeBodyRegistry\")","load(\"RootD5NextNativeBodyRegistry\")"],["load(\"RootD6NativeManifest\")","load(\"RootD5NewFirst3Manifest\")"],["load(\"RootD6Target\")","load(\"RootD5NextTargets\")[0]"],["load(\"RootD6ModuleOriginalReview\")","load(\"RootD5NextModuleReviews\")[0]"],["\"8ab98560998d5fbde39d17597f539c89915166e4\"","\"a96e3f284a3f9f5ab2c2d4af08965f59eec132ab\""],["\"52593336571\"","\"52598866327\""],["plan.groups.d6first1088","plan.groups.d5tail34prefix5"],["\"/tmp/p196-root190-d6first1088/\"","\"/tmp/p196-root190-d5tail34prefix5/\""]],frozen_restore:load("RootD6Frozen514RestorePin"),common_checks:checks,module_reviews:modules,counts:{common:checks.length,module:69,total:checks.length+69,failed:checks.filter(x=>!x.pass)},original_manifests:manifests,original_publications:pubs,complete_original_texts:Object.fromEntries(reg.map(x=>[x.pin.git_blob_sha,{pin:x.pin,text:load(x.key+"Text")}])),physical_metadata:[0,1,2].map(i=>({sources:load("RootD5Physical"+i+"input_sources"),objects:load("RootD5Physical"+i+"new_objects")})),original_worker_code:load("RootD5NextWorkerCode"),operations:{native:0,accepted_compile:0,accepted_replay:0,binary_bodies:0,original_artifact_or_joblog_requests:0},HeadRigid7:"UNPROVED",P196:"UNRESOLVED"};
 store("RootD5First3Qualification",result);return result;
}
