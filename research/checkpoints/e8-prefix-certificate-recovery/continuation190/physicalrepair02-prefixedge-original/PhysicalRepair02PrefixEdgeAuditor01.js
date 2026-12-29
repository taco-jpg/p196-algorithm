function auditPhysicalRepair02OriginalPrefixEdge(input,U) {
 const {manifest,manifest_pin,common,plan,plan_pin,restore,restore_pin,pointer,canonical_commit,physical,snapshots,bodies,hashes,source_packet,statements,expected_types,display_aliases}=input;
 const same=(a,b)=>JSON.stringify(U.canon(a))===JSON.stringify(U.canon(b));
 const norm=p=>({git_blob:p.git_blob??p.git_blob_sha,bytes:p.bytes,sha256:p.sha256});
 const checks=[]; const ck=(name,pass,evidence)=>checks.push({name,pass:!!pass,evidence});
 const root="/tmp/p196-root190-physicalrepair02",activation="eb6fe5896186c11bdf8d4f0dc1189f44330401dc",group="physicalrepair02";
 const allRows=plan.groups[group],selectedIndices=[2],publicationIndices=[1],rows=selectedIndices.map(i=>allRows[i]),fileMap=new Map(manifest.files.map(f=>[f.relative,f]));
 const bodyAt=relative=>{const d=fileMap.get(relative);if(!d||typeof bodies[d.git_blob]!=="string")throw Error("Missing complete ordinary body: "+relative);return bodies[d.git_blob];};
 const objAt=relative=>JSON.parse(bodyAt(relative));
 const ntype=s=>(function(s,aliases){for(const[a,b]of aliases)s=s.replaceAll(a,b);return s.replace(/↑([A-Za-z_][A-Za-z0-9_']*)/g,"$1.val").replace(/∀\s+i\s*,/g,"∀ (i : Nat),").replace(/∀\s+i\s*:\s*Fin\s+7\s*,/g,"∀ (i : Fin 7),").replace(/\s/g,"").replace(/\(([A-Za-z_][A-Za-z0-9_']*\.val)\)/g,"$1").replace(/∀\((i:Nat|i:Fin7)\),/g,"∀$1,");})(s,display_aliases);
 ck("Canonical final original publication",canonical_commit.sha===pointer.commit&&same(canonical_commit.parents.map(x=>x.sha),[manifest.parent]),{commit:pointer.commit,parent:manifest.parent,tree:canonical_commit.tree.sha});
 ck("Final original publication sequence and completed label",manifest.group===group&&manifest.sequence===6&&manifest.label==="terminal-preservation",{group:manifest.group,sequence:manifest.sequence,label:manifest.label});
 ck("Unique final physical paths",fileMap.size===42&&manifest.files.length===42,{files:manifest.files.length});
 ck("Manifest exact frozen plan",same(norm(manifest.plan),plan_pin),manifest.plan);
 ck("Final original summary has no P196 verdict",same(manifest.summary,common.summary)&&common.summary.complete===true&&common.summary.P196_verdict==="UNDECIDED"&&common.summary.group===group&&common.summary.results.length===6&&same(common.summary.results.map(r=>r.status),["STRICT_BUILD_FAILED_NO_ACCEPTANCE","BLOCKED_BY_UNACCEPTED_IMPORT","PASS_STRICT_REPLAY_IMPORTED_AXIOMS","STRICT_BUILD_FAILED_NO_ACCEPTANCE","STRICT_BUILD_FAILED_NO_ACCEPTANCE","BLOCKED_BY_UNACCEPTED_IMPORT"]),{complete:common.summary.complete,results:common.summary.results.length,P196:common.summary.P196_verdict});
 ck("No accepted proof or original-artifact requests in producer",["old_compile","old_replay","original_artifact_requests"].every(k=>manifest[k]===0&&common.scope[k]===0)&&common.scope.group===group&&common.scope.P196_verdict==="UNDECIDED",common.scope);
 ck("Original job exact activation and run",common.job.GITHUB_RUN_ID==="52620181824"&&common.job.GITHUB_RUN_ATTEMPT==="1"&&common.job.GITHUB_SHA===activation&&common.job.GITHUB_REPOSITORY===plan.repository&&common.job.GITHUB_REF==="refs/heads/"+plan.branch,common.job);
 ck("Original bootstrap exact activation and run",common.bootstrap.run_id==="52620181824"&&common.bootstrap.run_attempt===1&&common.bootstrap.workflow_commit===activation,common.bootstrap);
 for(const [name,pin] of [["plan.json",plan_pin],["controller.py",plan.controller],["gate.py",plan.gate]]){
  ck("Bootstrap control identity:"+name,same(norm(common.bootstrap.controls[name]),norm(pin)),common.bootstrap.controls[name]);
  ck("Published original control identity:"+name,same(norm(fileMap.get("controls/"+name)),norm(pin)),fileMap.get("controls/"+name));
 }
 ck("Exact official Lean runtime",common.runtime.lean===root+"/toolchain/bin/lean"&&common.runtime.lean_sha256===plan.runtime.lean_sha256,{path:common.runtime.lean,sha256:common.runtime.lean_sha256});
 ck("Exact official checker runtime",common.runtime.checker===root+"/checker-source/.lake/build/bin/lean4checker"&&common.runtime.checker_sha256===plan.runtime.historical_checker_sha256&&common.runtime.checker_source_commit===plan.runtime.checker_source_commit&&common.runtime.checker_source_tree===plan.runtime.checker_source_tree&&common.runtime.checker_matches_historical_binary===true,{path:common.runtime.checker,sha256:common.runtime.checker_sha256,source_commit:common.runtime.checker_source_commit,source_tree:common.runtime.checker_source_tree});
 ck("Exact compiler archive",common.runtime.compiler_archive_bytes===343842845&&common.runtime.compiler_archive_sha256==="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe",{bytes:common.runtime.compiler_archive_bytes,sha256:common.runtime.compiler_archive_sha256});
 ck("Runtime bootstrap did not compile or replay P196 providers",common.runtime.P196_proof_compile===0&&common.runtime.P196_proof_replay===0,{compile:common.runtime.P196_proof_compile,replay:common.runtime.P196_proof_replay});
 ck("Native plan retains all six original rows; audit selects one success",same(common.native_plan.modules,allRows)&&same(norm(common.native_plan.frozen_plan),plan_pin)&&common.native_plan.accepted_module_count===111&&common.native_plan.old_compile===0&&common.native_plan.old_replay===0,{modules:rows.map(x=>x.module),plan:common.native_plan.frozen_plan,accepted:common.native_plan.accepted_module_count});
 ck("Native plan exact runtime",same(common.native_plan.runtime,{lean:common.runtime.lean,lean_sha256:common.runtime.lean_sha256,checker:common.runtime.checker,checker_sha256:common.runtime.checker_sha256}),common.native_plan.runtime);
 const rr=common.restore_receipt;
 ck("Original restore exact accepted111 authority",same(norm(rr.plan),restore_pin)&&same(norm(plan.restore_plan),restore_pin)&&rr.status==="EXACT_ACCEPTED_SOURCE_OBJECT_PAIRS_RESTORED_NO_OLD_PROOF_REPEAT",{plan:rr.plan,status:rr.status});
 ck("Restore exact totals",rr.module_count===111&&rr.file_count===222&&rr.files.length===222&&rr.total_bytes===66286964&&rr.total_bytes===restore.total_bytes&&plan.restored_modules===111&&plan.restored_files===222&&plan.restored_bytes===rr.total_bytes,{module_count:rr.module_count,file_count:rr.file_count,total_bytes:rr.total_bytes});
 ck("Restore contains zero old proof invocations",["old_compile","old_replay","original_artifact_requests"].every(k=>rr[k]===0),{old_compile:rr.old_compile,old_replay:rr.old_replay,original_artifact_requests:rr.original_artifact_requests});
 const expectedFiles=new Map(restore.files.map(f=>[f.relative,f]));
 ck("Frozen and actual restore paths unique",expectedFiles.size===222&&new Set(rr.files.map(f=>f.relative)).size===222,{expected:expectedFiles.size,actual:rr.files.length});
 for(const f of rr.files){
  const {local,origin,...base}=f,e=expectedFiles.get(f.relative);
  ck("Exact accepted restored file:"+f.relative,!!e&&same(base,e)&&local===root+"/"+f.relative&&origin==="PUBLISHED_GIT_BLOB",{module:f.module,kind:f.kind,git_blob:f.git_blob,bytes:f.bytes,sha256:f.sha256,local,origin});
 }
 const modules=new Map();for(const f of rr.files){const set=modules.get(f.module)??new Set();set.add(f.kind);modules.set(f.module,set);}
 ck("Complete111 source/object pairs",modules.size===111&&[...modules.values()].every(s=>s.size===2&&s.has("source")&&s.has("object")),{modules:modules.size});
 ck("No hidden raw or packed transport",rr.files.every(f=>!f.raw_parts&&!f.packed_transport)&&restore.raw_part_objects===0&&restore.packed_transport_objects===0,{raw:0,packed:0});
 ck("Restoration byte sum",rr.files.reduce((n,f)=>n+f.bytes,0)===rr.total_bytes,{sum:rr.files.reduce((n,f)=>n+f.bytes,0)});
 const commonTextPaths=new Set(["BOOTSTRAP.json","JOB.json","NATIVE_PLAN.json","PUBLICATION_PENDING.json","PUBLICATION_STATE.json","RESTORE_RECEIPT.json","RUNTIME.json","SCOPE.json","SUMMARY.json","controls/plan.json"]);
 const allText=manifest.files.filter(f=>commonTextPaths.has(f.relative)||rows.some(row=>f.relative==="input_sources/"+row.relative||f.relative.startsWith("evidence/"+row.short+"/")));
 for(const f of allText){
  const actual=typeof bodies[f.git_blob]==="string"?U.textPin(bodies[f.git_blob]):null;
  ck("Complete ordinary original text:"+f.relative,actual!==null&&same(actual,norm(f))&&same(hashes[f.git_blob],norm(f)),{descriptor:norm(f),actual});
 }
 ck("Complete ordinary evidence set",allText.length===20,{text_files:allText.length,object_bodies_acquired:0,reused_controller_and_gate:2});
 const ps=common.publication_state;
 ck("Final state retains four entered-target snapshots plus complete snapshot; blocked rows have none",ps.sequence===5&&ps.snapshots.length===5&&ps.parent===manifest.parent&&ps.comment_id===8201676105&&ps.comment_create_requested===true,{sequence:ps.sequence,parent:ps.parent,comment_id:ps.comment_id});
 ck("Original pending publication set empty",common.publication_pending.status==="ALL_COMPLETED_DIAGNOSTICS_PUBLISHED"&&same(common.publication_pending.paths,[]),common.publication_pending);
 for(let i=0;i<selectedIndices.length;i++){
  const n=selectedIndices[i],p=publicationIndices[i],s=snapshots[i],state=ps.snapshots[p],row=rows[i],parent=p===0?activation:ps.snapshots[p-1].commit;
  ck("Original snapshot immutable manifest identity:"+i,same(s.pin,norm(state.manifest))&&same(U.textPin(s.text),s.pin)&&same(s.snapshot,state),{snapshot:state,pin:s.pin});
  ck("Original snapshot sequence and parent:"+i,s.body.group===group&&s.body.sequence===p+1&&s.body.label===row.short&&s.body.parent===parent&&same(norm(s.body.plan),plan_pin),{group:s.body.group,sequence:s.body.sequence,label:s.body.label,parent:s.body.parent});
  ck("Original cumulative snapshot summary:"+i,s.body.summary.group===group&&s.body.summary.P196_verdict==="UNDECIDED"&&same(s.body.summary.results,common.summary.results.slice(0,n+1)),{modules:s.body.summary.results.map(r=>r.module)});
  const stable=["BOOTSTRAP.json","JOB.json","RUNTIME.json","NATIVE_PLAN.json","RESTORE_RECEIPT.json","SCOPE.json","controls/plan.json","controls/controller.py","controls/gate.py"];
  for(const relative of stable){
   const d=s.body.files.find(f=>f.relative===relative);
   ck("Stable original common file in snapshot:"+i+":"+relative,!!d&&same(norm(d),norm(fileMap.get(relative))),d);
  }
  const ownFiles=manifest.files.filter(f=>f.relative.startsWith("evidence/"+row.short+"/")||f.relative==="input_sources/"+row.relative||f.relative==="new_objects/"+row.module.replaceAll(".","/")+".olean");
  ck("Exactly eight hosted audit files plus driver/source/object:"+i,ownFiles.length===11,{count:ownFiles.length});
  for(const f of ownFiles){
   const prior=s.body.files.find(d=>d.relative===f.relative);
   ck("Own original body identity retained to final publication:"+i+":"+f.relative,!!prior&&same(norm(prior),norm(f)),{snapshot:prior,final:f});
  }
 }
 const entries=Object.values(physical).flatMap(p=>p.body),seen=new Set(modules.keys()),moduleReviews=[];
 const stageNames=["strict-build","official-same-object-replay","imported-endpoint-audit"];
 for(let i=0;i<rows.length;i++){
  const row=rows[i],summary=common.summary.results[selectedIndices[i]],src=source_packet.sources.find(s=>s.module===row.module),base="evidence/"+row.short+"/hosted01/",res=objAt(base+"RESULT.json"),driver=bodyAt("evidence/"+row.short+"/driver.log").trim().split(/\r?\n/).map(JSON.parse),start=checks.length;
  const source=fileMap.get("input_sources/"+row.relative),object=fileMap.get("new_objects/"+row.module.replaceAll(".","/")+".olean");
  ck("Frozen source and producer source exact:"+row.short,!!src&&same(norm(src.pin),norm(row.source_pin))&&same(norm(source),norm(row.source_pin))&&src.source===bodies[source.git_blob]&&same(norm(res.source),norm(row.source_pin)),{source:source,frozen:row.source_pin});
  const imports=[...src.source.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
  ck("Actual imports have accepted or earlier-new providers:"+row.short,same(imports,summary.imports)&&imports.every(x=>seen.has(x)),{imports,earlier_new:rows.slice(0,i).map(r=>r.module)});
  ck("Native declaration set matches frozen public endpoint list:"+row.short,same(src.endpoints,row.endpoints)&&same(summary.endpoints,row.endpoints)&&same(Object.keys(res.endpoint_axioms).sort(),[...row.endpoints].sort()),{endpoints:row.endpoints});
  ck("Original RESULT acceptance and identity:"+row.short,res.schema==="p196.root190.new-module-native.v1"&&res.module===row.module&&res.status==="PASS_STRICT_REPLAY_IMPORTED_AXIOMS"&&res.old_proof_repeat===0&&res.object_unchanged_after_replay_and_import===true&&res.plan_sha256===fileMap.get("NATIVE_PLAN.json").sha256&&res.restoration_sha256===fileMap.get("RESTORE_RECEIPT.json").sha256,{status:res.status,module:res.module,object_unchanged:res.object_unchanged_after_replay_and_import,plan_sha256:res.plan_sha256,restoration_sha256:res.restoration_sha256});
  ck("Original summary passes without reclassification:"+row.short,summary.module===row.module&&summary.status===res.status&&summary.driver_exit===0&&same(summary.source_pin,res.source)&&same(summary.endpoint_axioms,res.endpoint_axioms),summary);
  ck("Original replayed object matches final publication:"+row.short,res.object.path===root+"/objects/"+row.module.replaceAll(".","/")+".olean"&&res.object.bytes===object.bytes&&res.object.sha256===object.sha256&&same(summary.object,object),{result_object:res.object,published_object:object});
  for(const f of [source,object]){
   const e=entries.find(e=>e.path===pointer.prefix+"/"+f.relative);
   ck("Canonical physical source/object path:"+row.short+":"+f.relative,!!e&&e.type==="file"&&e.sha===f.git_blob&&e.size===f.bytes,{entry:e,descriptor:f});
  }
  ck("Only original three stages in RESULT:"+row.short,res.stages.length===3&&same(res.stages.map(s=>s.stage),stageNames),{stages:res.stages.map(s=>s.stage)});
  ck("Original driver emits exactly three stages and one result:"+row.short,driver.length===4&&driver[3].module===row.module&&driver[3].status===res.status&&driver[3].endpoints===row.endpoints.length&&same(driver[3].object,res.object),{driver_result:driver[3],rows:driver.length});
  for(let j=0;j<3;j++){
   const name=stageNames[j],s=objAt(base+name+".json"),log=bodyAt(base+name+".log"),d=fileMap.get(base+name+".log"),expectedArgv=j===0?[common.runtime.lean,"-j1","-s131072","-Dprofiler=true","-Dprofiler.threshold=100","-o",res.object.path,row.relative]:j===1?[common.runtime.checker,"-v",row.module]:[common.runtime.lean,"-j1","-s131072",root+"/"+base+"ImportedAudit.lean"];
   ck("Exact separate stage equals RESULT:"+row.short+":"+name,same(s,res.stages[j]),{stage:name,pid:s.pid,proc_start_ticks:s.proc_start_ticks});
   ck("Original stage succeeded under exact caps:"+row.short+":"+name,s.stage===name&&s.status==="PASS"&&s.exit_code===0&&s.wall_timeout===false&&same(s.limits,{as_bytes:plan.limits.address_space_bytes,cpu_seconds:plan.limits.cpu_seconds,cpus:plan.limits.proof_cpus,wall_seconds:plan.limits.wall_seconds}),{status:s.status,exit_code:s.exit_code,limits:s.limits,wall_timeout:s.wall_timeout});
   ck("Exact original argv and cwd:"+row.short+":"+name,same(s.argv,expectedArgv)&&s.cwd===root+"/sources",{argv:s.argv,cwd:s.cwd});
   ck("Original timing and process custody:"+row.short+":"+name,Number.isInteger(s.pid)&&s.pid>0&&Number.isInteger(s.proc_start_ticks)&&s.proc_start_ticks>0&&Number.isFinite(s.seconds)&&s.seconds>0&&s.seconds<=plan.limits.wall_seconds&&s.cpu_user_seconds>=0&&s.cpu_system_seconds>=0&&s.maxrss_kib>0,{pid:s.pid,proc_start_ticks:s.proc_start_ticks,seconds:s.seconds,cpu_user_seconds:s.cpu_user_seconds,cpu_system_seconds:s.cpu_system_seconds,maxrss_kib:s.maxrss_kib});
   ck("Stage log exact complete bytes:"+row.short+":"+name,s.log_bytes===d.bytes&&s.log_sha256===d.sha256&&same(U.textPin(log),norm(d)),{log:d,reported_bytes:s.log_bytes,reported_sha256:s.log_sha256});
   ck("Original driver stage identity:"+row.short+":"+name,driver[j].stage===name&&driver[j].module===row.short&&driver[j].status==="PASS"&&driver[j].exit_code===0&&driver[j].seconds===s.seconds,driver[j]);
   ck("No admitted axiom or error diagnostic:"+row.short+":"+name,!/\bsorryAx\b|\berror:|declaration uses 'sorry'|uncaught exception/.test(log),{log_pin:norm(d)});
   if(j>0)ck("Original stage order:"+row.short+":"+name,s.proc_start_ticks>res.stages[j-1].proc_start_ticks,{previous:res.stages[j-1].proc_start_ticks,current:s.proc_start_ticks});
  }
  ck("Exact official same-module replay message:"+row.short,bodyAt(base+"official-same-object-replay.log")==="replaying "+row.module+"\n",{module:row.module});
  const audit="import "+row.module+"\n"+row.endpoints.map(e=>"#check "+e+"\n#print axioms "+e+"\n").join("");
  ck("Exact import-only full public audit script:"+row.short,bodyAt(base+"ImportedAudit.lean")===audit,{script_pin:norm(fileMap.get(base+"ImportedAudit.lean")),endpoints:row.endpoints});
  const importLog=bodyAt(base+"imported-endpoint-audit.log"),axioms={},typed=[];
  const regex=/'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g;
  for(const match of importLog.matchAll(regex))axioms[match[1]]=(match[2]??"").split(",").map(s=>s.trim()).filter(Boolean).sort();
  ck("All frozen endpoints have original axiom prints:"+row.short,same(Object.keys(axioms).sort(),[...row.endpoints].sort())&&same(axioms,res.endpoint_axioms)&&same(axioms,summary.endpoint_axioms),axioms);
  for(const e of row.endpoints){
   const comparison=statements.find(s=>s.endpoint===e),at=importLog.indexOf(e+" "),end=importLog.indexOf("'"+e+"'",at),printed=at>=0&&end>=0?importLog.slice(at,end).trim():null;
   ck("Full imported public type matches source-derived contract:"+e,!!comparison&&printed===comparison.printed_type&&ntype(printed.slice(e.length))===ntype(expected_types[e])&&comparison.full_type_exact_after_explicit_alias_and_whitespace_normalization===true,{source_header:comparison?.source_header,printed_type:printed,expected_display_contract:comparison?.expected_display_contract});
   ck("No elided printed type:"+e,printed!==null&&!/⋯|…|\bsorryAx\b|\?\w/.test(printed),{endpoint:e});
   ck("Only exact standard axioms:"+e,Array.isArray(axioms[e])&&new Set(axioms[e]).size===axioms[e].length&&axioms[e].every(a=>plan.allowed_axioms.includes(a)),{endpoint:e,axioms:axioms[e]});
   typed.push(comparison);
  }
  seen.add(row.module);
  moduleReviews.push({module:row.module,source:norm(source),object:norm(object),source_physical_relative:source.relative,object_physical_relative:object.relative,original_snapshot:snapshots[i].snapshot,original_result:res,imports,endpoint_axioms:axioms,full_public_statements:typed,stage_seconds:res.stages.map(s=>({stage:s.stage,seconds:s.seconds})),checks:checks.slice(start)});
 }
 ck("Exactly one new successful module and two endpoints",moduleReviews.length===1&&moduleReviews.reduce((n,r)=>n+r.full_public_statements.length,0)===2&&seen.size===112,{modules:1,endpoints:2,providers_after_admission:seen.size});
 ck("No new finite index or unconditional P196 claim",common.summary.P196_verdict==="UNDECIDED",{finite_indices:0,HeadRigid_proved:false,P196_proved:false});
 return {schema:"p196.physicalrepair02.original-prefixedge-native-audit.v1",status:checks.every(c=>c.pass)?"CLOSED_ORIGINAL_THREE_STAGES_TWO_PUBLIC_ENDPOINTS":"REVIEW_FAILURE",check_count:checks.length,failed:checks.filter(c=>!c.pass),checks,manifest_pin,plan_pin,restore_pin,pointer,module_reviews:moduleReviews,actual_new_native_stages:3,actual_new_public_endpoints:2,finite_indices:0,accepted_provider_recompile:0,accepted_provider_replay:0,reviewer_native_actions:0,binary_body_reads:0,original_endpoint_requests:0,root_admission:"PENDING",P196:"UNRESOLVED"};
}

