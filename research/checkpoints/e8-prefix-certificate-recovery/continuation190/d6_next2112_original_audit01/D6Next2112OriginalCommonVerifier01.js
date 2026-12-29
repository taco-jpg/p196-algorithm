function reviewD6Next2112Common(I,U){
 const checks=[],ok=(name,pass,evidence=null)=>checks.push({name,pass:!!pass,evidence});
 const eq=(a,b)=>JSON.stringify(U.canon(a))===JSON.stringify(U.canon(b));
 const pin=p=>({git_blob:p.git_blob??p.git_blob_sha,bytes:p.bytes,sha256:p.sha256});
 const get=p=>I.texts[p],json=p=>JSON.parse(get(p).text);
 const m=I.manifest,plan=json("controls/plan.json"),native=json("NATIVE_PLAN.json"),runtime=json("RUNTIME.json"),restore=json("RESTORE_RECEIPT.json"),cache=json("RESTORE_CACHE_RECEIPT.json"),index=json("RESTORE_CACHE_INDEX.json"),job=json("JOB.json"),boot=json("BOOTSTRAP.json"),scope=json("SCOPE.json"),summary=json("SUMMARY.json"),review=I.module_review,target=I.target,root="/tmp/p196-root190-d6next2112/";
 const old=I.prior,frozen=old.complete_frozen_restore,selected=I.selection.proposed_selection.find(x=>x.module===target.module);
 ok("exact original activation and attempt",job.GITHUB_RUN_ID==="52610759289"&&job.GITHUB_RUN_ATTEMPT==="1"&&job.GITHUB_SHA==="5a89e1a7d9e19c37f174cf0bade712f405673f74"&&job.GITHUB_REPOSITORY==="taco-jpg/p196-algorithm");
 ok("original bootstrap agrees",boot.run_id===job.GITHUB_RUN_ID&&boot.run_attempt===1&&boot.workflow_commit===job.GITHUB_SHA);
 ok("manifest frozen whole plan",eq(pin(m.plan),pin(get("controls/plan.json").pin))&&eq(pin(native.frozen_plan),pin(m.plan)));
 for(const name of ["plan.json","controller.py","gate.py"])ok("exact bootstrap control "+name,eq(pin(boot.controls[name]),pin(get("controls/"+name).pin)));
 ok("unchanged controller and gate from prior accepted methodology",["controller.py","gate.py"].every(n=>get("controls/"+n).text===old.complete_original_texts["controls/"+n].text));
 ok("original runtime pinned Lean419",runtime.lean===root+"toolchain/bin/lean"&&runtime.lean_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&runtime.compiler_archive_bytes===343842845&&runtime.compiler_archive_sha256==="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe");
 ok("exact original official checker",runtime.checker===root+"checker-source/.lake/build/bin/lean4checker"&&runtime.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&runtime.checker_source_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f"&&runtime.checker_source_tree==="2153faeae5e2e0fd2a8bc04bde47f0c81174dc20"&&runtime.checker_matches_historical_binary===true);
 ok("actual invocation uses bound runtime",eq(native.runtime,{lean:runtime.lean,lean_sha256:runtime.lean_sha256,checker:runtime.checker,checker_sha256:runtime.checker_sha256}));
 ok("original restoration logical plan",eq(pin(restore.plan),pin(old.frozen_restore))&&eq(pin(plan.restore_plan),pin(old.frozen_restore)));
 ok("frozen514 metadata inherited without provider mutation",frozen.module_count===514&&frozen.file_count===1028&&frozen.total_bytes===512082051);
 ok("actual514 source object restoration",restore.status==="EXACT_ACCEPTED_SOURCE_OBJECT_PAIRS_RESTORED_NO_OLD_PROOF_REPEAT"&&restore.module_count===514&&restore.file_count===1028&&restore.files.length===1028&&native.accepted_module_count===514);
 ok("unique1028 restored paths",new Set(restore.files.map(x=>x.relative)).size===1028);
 const byPath=new Map(restore.files.map(x=>[x.relative,x]));
 for(const f of frozen.files){const x=byPath.get(f.relative);if(!x){ok("exact original restored descriptor "+f.relative,false);continue;}const {local,origin,...rest}=x;ok("exact original restored descriptor "+f.relative,eq(rest,f)&&local===root+f.relative&&origin==="PUBLISHED_GIT_BLOB",{relative:f.relative,git_blob:f.git_blob,bytes:f.bytes,sha256:f.sha256});}
 ok("exact restored total",restore.total_bytes===512082051&&restore.files.reduce((n,f)=>n+f.bytes,0)===512082051);
 const modules=new Map();for(const f of restore.files){const a=modules.get(f.module)||[];a.push(f.kind);modules.set(f.module,a);}
 ok("all514 complete source object pairs",modules.size===514&&[...modules.values()].every(a=>a.length===2&&a.includes("source")&&a.includes("object")));
 ok("original source imports restored",selected.imports.every(n=>modules.has(n)));
 ok("new source not a restored accepted provider",!modules.has(target.module));
 ok("cache original index exact sealed pin",eq(pin(cache.cache_index),pin(plan.restore_cache))&&eq(pin(cache.cache_index),pin(get("RESTORE_CACHE_INDEX.json").pin))&&get("RESTORE_CACHE_INDEX.json").text===old.complete_original_texts["RESTORE_CACHE_INDEX.json"].text);
 ok("cache inventory unchanged",cache.physical_blob_count===1044&&cache.cached_blob_count===560&&cache.uncached_blob_count===484&&cache.cached_bytes===213574344&&cache.uncached_bytes===270924497&&cache.total_physical_bytes===484498841&&cache.bundles.length===33&&index.bundles.length===33);
 for(let i=0;i<33;i++){const b=cache.bundles[i],e=index.bundles[i];ok("original verified cache carrier "+i,b.ordinal===i&&b.offset===e.offset&&eq(pin(b.original),pin(e.original))&&eq(pin(b.packed_transport),pin(e.packed_transport))&&b.bytes_verified===true&&b.local===root+"accepted_blob_cache/"+String(i).padStart(4,"0")+"-"+b.original.git_blob+".bin");}
 ok("cache still requires every logical file validation",cache.per_file_validation==="UNCHANGED_BLOB_GIT_SIZE_SHA256_ASSERT_REMAINS_REQUIRED"&&cache.uncached_policy==="UNCHANGED_ORIGINAL_BLOB_API_AND_HASH_VALIDATION");
 ok("zero old proof and original archive operations",[m,restore,cache,scope].every(x=>x.old_compile===0&&x.old_replay===0&&x.original_artifact_requests===0)&&native.old_compile===0&&native.old_replay===0&&runtime.P196_proof_compile===0&&runtime.P196_proof_replay===0);
 ok("closed exact23 fresh original module checks",review.checks.length===23&&review.checks.every(x=>x.pass));
 ok("controller publishes exactly the selected first completed module",summary.group==="d6next2112"&&summary.results.length===1&&summary.results[0].module===target.module&&eq(summary,m.summary)&&m.sequence===1&&m.label===target.short&&m.group==="d6next2112");
 const row=summary.results[0];
 ok("controller explicitly accepts three original stages",row.driver_exit===0&&row.status==="PASS_STRICT_REPLAY_IMPORTED_AXIOMS");
 ok("controller source endpoint exact",eq(row.source_pin,target.source_pin)&&eq(row.endpoints,target.endpoints));
 ok("controller original object unchanged",eq(row.object,review.object));
 ok("controller actual imports exact",eq(row.imports,selected.imports));
 ok("controller and original gate permitted axioms agree",eq(row.endpoint_axioms,review.result.endpoint_axioms)&&eq(plan.allowed_axioms,["propext","Classical.choice","Quot.sound"]));
 ok("full imported type exactly equals frozen original selection",review.full_imported_type===selected.full_intended_type);
 ok("original selected source text exact",get("input_sources/"+target.relative).text===I.selection.complete_selected_sources.find(x=>x.module===target.module).complete_source);
 ok("four private decisions and three typed joins metadata exact",selected.private_decisions===4&&selected.typed_joins===3&&target.original_source_record.private_decisions===4&&target.original_source_record.typed_joins===3);
 ok("exact new contiguous1024 interval",eq(review.range,{start:2112,count:1024,end_exclusive:3136}));
 ok("later selected modules remain outside this audit",native.modules.length===3&&eq(native.modules,plan.groups.d6next2112)&&native.modules[0].module===target.module&&summary.results.every(x=>x.module===target.module));
 const sourceRow=I.physical_sources.find(x=>x.name==="Source002112Count001024.lean"),objectRow=I.physical_objects.find(x=>x.name==="Source002112Count001024.olean");
 ok("physical source tree original identity",I.physical_sources.length===1&&sourceRow?.type==="file"&&sourceRow.sha===target.source_pin.git_blob&&sourceRow.size===target.source_pin.bytes&&sourceRow.path===I.publication.prefix+"/input_sources/"+target.relative);
 ok("physical original object exists once",I.physical_objects.length===1&&objectRow?.type==="file"&&objectRow.sha===review.object.git_blob&&objectRow.size===review.object.bytes&&objectRow.path===I.publication.prefix+"/"+review.object.relative);
 ok("publication commit and parent are original",I.commit.sha===I.publication.commit&&I.commit.parents.length===1&&I.commit.parents[0].sha===job.GITHUB_SHA&&m.parent===job.GITHUB_SHA);
 ok("source_checkpoint remains historical provenance",plan.source_checkpoint==="64712ef55a1a37ba9eccfba9e67ca4a79dc6ed75"&&plan.activation_preflight.source_checkpoint_is_historical_provenance===true&&job.GITHUB_SHA!==plan.source_checkpoint);
 for(const [path,f]of Object.entries(I.texts))ok("complete ordinary text identity "+path,eq(U.textPin(f.text),pin(f.pin)),pin(f.pin));
 const driver=jsonLines(get("evidence/"+target.short+"/driver.log").text);
 ok("original driver aligns with all three stages and unchanged final object",driver.length===4&&driver.slice(0,3).every((x,i)=>x.stage===review.result.stages[i].stage&&x.module===target.short&&x.status==="PASS"&&x.exit_code===0&&x.seconds===review.result.stages[i].seconds)&&driver[3].module===target.module&&driver[3].status===review.result.status&&eq(driver[3].object,review.result.object));
 for(const name of ["strict-build","official-same-object-replay"]){const h=json("evidence/"+target.short+"/hosted01/"+name+".heartbeat.json"),st=review.result.stages.find(x=>x.stage===name);ok("original bounded heartbeat "+name,h.pid===st.pid&&h.terminal===false&&h.elapsed_seconds>0&&h.elapsed_seconds<=st.seconds&&h.memory_status.every(x=>/^Vm(Size|HWM|RSS):/.test(x)));}
 ok("module-level completion only; no whole-job terminal claim",m.label===target.short&&!I.texts["PUBLICATION_STATE.json"]&&!I.texts["TERMINAL.json"]);
 return {checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),module_review:review};
 function jsonLines(t){return t.trim().split("\n").filter(Boolean).map(x=>JSON.parse(x));}
}