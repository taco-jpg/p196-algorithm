return function checkDiagnosis(H,T,raw){
 const P=JSON.parse(raw),counts={},need=(ok,label)=>{counts[label]=(counts[label]||0)+1;if(!ok)throw Error(label);};
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const samePin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 need(P.schema==="p196.ledger-baseline-hydration.failure-DATA.v1","SCHEMA");
 need(P.original.run===52865605560&&P.original.job===163657921427&&P.original.head==="4ff1df028a746c3cffffeabeaf9734212a9c4e69","ORIGINAL_EXECUTION");
 const files={};
 for(const r of P.records){need(typeof r.raw==="string"&&!Object.hasOwn(files,r.role),"COMPLETE_UNIQUE_RECORD");need(samePin(H.pin(r.raw),r.identity),"WHOLE_RECORD_IDENTITY");files[r.role]=r.raw;}
 const idx=JSON.parse(files["recovery-index"]),root=JSON.parse(files["Root-recovery-DATA"]);
 need(samePin(H.pin(files["Root-recovery-DATA"]),P.genuine_recovery_DATA),"GENUINE_RECOVERY_DATA_PIN");
 need(root.status==="ACCEPTED_COMPLETE_ORIGINAL_DATA_CUSTODY_NO_LEDGER_OR_NATIVE_ACCEPTANCE"&&root.native_acceptance===false,"RECOVERY_ONLY_ADMISSION");
 need(root.actual_custody.commit==="9051722c2bb08a80255af464277ae812d5b98175"&&root.actual_custody.tree==="957f62143a819d720fcd247e35825ef0a82cdf95"&&root.actual_custody.files===427,"ACTUAL_CUSTODY_JOIN");
 need(root.original.files===234&&root.original.uncompressed_bytes===118517841&&root.original.artifact===18288387207,"WHOLE_ORIGINAL_DOMAIN");
 need(samePin(H.pin(files["recovery-index"]),root.index)&&samePin(H.pin(files["recovery-inventory"]),root.inventory),"COMPLETE_INDEX_INVENTORY");
 need(idx.complete===true&&idx.objects.length===235&&idx.wires.length===426,"INDEX_DOMAIN");
 need(root.recovery.original_ZIP_requests===1&&root.recovery.original_LOG_requests===0,"RECOVERY_REQUEST_ACCOUNTING");
 need(root.preservation.Root_replayed_members===15&&root.preservation.Root_replayed_objects===16,"EXPLICIT_ROOT_REUSE_BOUNDARY");
 const members={};
 for(const r of P.records.filter(r=>r.member_path)){
  const selected=idx.objects.filter(o=>o.logical_path===r.member_path&&o.provenance==="original-actions-artifact-member");
  need(selected.length===1&&samePin(selected[0].whole_identity,r.identity),"MEMBER_INDEX_JOIN");
  need(r.role==="member:"+r.member_path,"MEMBER_ROLE");
  members[r.member_path]=r.raw;
 }
 const prefix="p196-ledger-integration-evidence/",m=n=>members[prefix+n],exec=JSON.parse(m("execution.json"));
 need(m("failure.json")===m("execution.json"),"COMPLETE_FAILED_STATE_DUPLICATE");
 need(exec.status==="FAILED"&&exec.failure_code==="ALL_REQUIRED_BASELINE_BLOBS_PRESENT"&&exec.exception_type==="Refusal","ORIGINAL_OUTER_REFUSAL");
 need(exec.controller_event.run_id===P.original.run&&exec.controller_event.attempt===1&&exec.controller_event.controller===P.original.head,"CURRENT_EVENT_JOIN");
 need(exec.candidate===null&&exec.publication===null&&exec.canonical_gates===null&&exec.full_generation===null&&exec.final_context_acceptance===null&&exec.native_commands===0,"NO_LEDGER_OR_NATIVE_SUCCESS");
 const spec=JSON.parse(files["old-spec"]),view=JSON.parse(files["old-runtime-view"]);
 need(samePin(exec.specification,H.pin(files["old-spec"])),"EXECUTED_SPECIFICATION");
 need(samePin(view.bundle_files["runtime-spec.json"],H.pin(files["old-spec"]))&&samePin(view.bundle_files["integration_controller.py"],H.pin(files["old-controller"])),"EXACT_CONSUMED_RUNTIME_VIEW");
 need(samePin(view.bundle_files["test_integration_controller.py"],H.pin(files["old-wrapper-tests"])),"EXACT_WRAPPER_FIXTURE_SOURCE");
 const phases=exec.phases,phase=(name)=>{const ps=phases.filter(p=>p.label===name);need(ps.length===1,"UNIQUE_PHASE");return ps[0];};
 function success(p){
  need(p.status==="PASS"&&p.exit_code===0&&p.spawn_outcome==="PROCESS_RETURNED"&&p.failure===null&&p.stream_complete===true&&p.overflow===false,"ACTUAL_COMPLETE_PASS_PHASE");
  need(p.cleanup.complete===true&&p.cleanup.survivors.length===0&&p.cleanup.errors.length===0,"ACTUAL_COMPLETE_CLEANUP");
 }
 need(phases.length===17&&phases[16].label==="17-readable-blobs-baseline","EXACT_TERMINAL_PHASE");
 const caseReceipts={};let caseTotal=0;
 for(const [suite,num,label]of[["wrapper",23,"01-cases-wrapper"],["append",22,"02-cases-append"],["metadata",31,"03-cases-metadata"]]){
  const report=JSON.parse(m(suite+"-cases.json")),p=phase(label);success(p);
  need(equal(p,JSON.parse(m("phases/"+label+".result.json"))),"CASE_WHOLE_PHASE_RESULT");
  for(const stream of ["stdout","stderr"])need(samePin(H.pin(m("phases/"+label+"."+stream)),p.streams[stream].identity),"CASE_COMPLETE_STREAM");
  const expected=suite==="metadata"?spec.metadata.cases:spec[suite+"_cases"];
  need(report.suite===suite&&report.count===num&&report.successful===true&&report.complete===true&&report.failures===0&&report.errors===0&&report.skips===0&&report.native_commands===0,"ACTUAL_SUITE_OUTCOME");
  need(report.methods.length===num&&new Set(report.methods).size===num&&equal(report.methods.map(x=>x.split(".").pop()).sort(),expected.slice().sort()),"ALL_ACTUAL_SELECTED_METHODS");
  need(p.argv.includes("--suite")&&p.argv[p.argv.indexOf("--suite")+1]===suite,"EXACT_SUITE_COMMAND");
  caseReceipts[suite]={count:num,identity:H.pin(m(suite+"-cases.json")),complete_report:report};caseTotal+=num;
 }
 need(caseTotal===76,"SEPARATE76_SOURCE_CASES");
 const guard=JSON.parse(members["publication/diagnostic.json"]),log=files["original-ledger-log"];
 const logLines=log.split("\n").filter(l=>l.includes(" P196_UPLOAD_ADMISSION {"));
 need(logLines.length===1,"UNIQUE_GUARD_LOG_RECORD");
 const fromLog=JSON.parse(logLines[0].slice(logLines[0].indexOf("P196_UPLOAD_ADMISSION ")+22));
 need(equal(guard,fromLog),"COMPLETE_GUARD_LOG_AND_MEMBER_EQUAL");
 need(guard.status==="ADMITTED"&&guard.failure===null&&guard.complete_artifact_admitted===true&&guard.payloads_modified===false,"UPLOAD_ONLY_ADMISSION");
 need(guard.owned_cases.actual===true&&guard.owned_cases.count===12&&guard.owned_cases.passed.length===12&&new Set(guard.owned_cases.passed).size===12,"SEPARATE12_PUBLICATION_CASES");
 need(samePin(guard.selected_inventory,H.pin(members["publication/admission.json"])),"GUARD_COMPLETE_INVENTORY_JOIN");
 const probe=phase("13-probe-baseline"),fetch=phase("14-fetch-baseline"),checkedPhase=phase("17-readable-blobs-baseline");
 need(probe.status==="FAILED"&&probe.exit_code!==0,"ACTUAL_BASELINE_COMMIT_ABSENT_BEFORE_FETCH");
 success(fetch);success(checkedPhase);success(phase("15-object-baseline"));success(phase("16-complete-tree-baseline"));
 for(const [label,name]of[["13-probe-baseline","phases/13-probe-baseline.result.json"],["14-fetch-baseline","phases/14-fetch-baseline.result.json"],["17-readable-blobs-baseline","phases/17-readable-blobs-baseline.result.json"]])need(equal(phase(label),JSON.parse(m(name))),"BASELINE_WHOLE_PHASE_RESULT");
 const fargs=fetch.argv.slice(fetch.argv.indexOf("fetch")),baseline=spec.baseline;
 need(equal(fargs,["fetch","--no-tags","--no-recurse-submodules","--depth=1","https://github.com/taco-jpg/p196-algorithm.git",baseline.commit]),"ACTUAL_IMPLICIT_FILTER_BASELINE_FETCH");
 need(phase("09-fetch-source-base").argv.includes("--filter=blob:none"),"PRIOR_EXPLICIT_PARTIAL_FETCH");
 need(baseline.commit==="517b895d18591aaa1fb7730d1e016de89cc23153"&&baseline.tree==="b193c5ab4e7b8ac1a74d177cb43a082746c9b80c","BASELINE_IDENTITY");
 const commit=m("baseline-commit.raw"),cb=H.utf8(commit),header=H.utf8("commit "+cb.length+"\0"),all=new Uint8Array(header.length+cb.length);all.set(header);all.set(cb,header.length);
 need(H.sha1(all)===baseline.commit&&commit.startsWith("tree "+baseline.tree+"\n"),"RAW_GIT_BASELINE_COMMIT");
 need(samePin(H.pin(commit),phase("15-object-baseline").streams.stdout.identity),"COMPLETE_COMMIT_STREAM_JOIN");
 const rawTree=m("baseline-tree.raw"),batch=m("phases/17-readable-blobs-baseline.stdout");
 need(rawTree.endsWith("\0")&&batch.endsWith("\n"),"UNTRUNCATED_TREE_AND_BATCH");
 need(samePin(H.pin(rawTree),phase("16-complete-tree-baseline").streams.stdout.identity),"COMPLETE_TREE_STREAM_JOIN");
 need(samePin(H.pin(batch),checkedPhase.streams.stdout.identity)&&samePin(H.pin(m("phases/17-readable-blobs-baseline.stderr")),checkedPhase.streams.stderr.identity),"COMPLETE_BATCH_STREAM_JOIN");
 need(samePin(H.pin(m("phases/14-fetch-baseline.stderr")),fetch.streams.stderr.identity),"COMPLETE_FETCH_STREAM_JOIN");
 const leaves=[],paths=new Set(),dirs=new Map([["",[]]]);
 for(const record of rawTree.slice(0,-1).split("\0")){
  const tab=record.indexOf("\t"),prefix=record.slice(0,tab).split(" "),path=record.slice(tab+1),[mode,type,sha]=prefix;
  need(tab>0&&prefix.length===3&&type==="blob"&&["100644","100755","120000"].includes(mode)&&/^[0-9a-f]{40}$/.test(sha),"EVERY_TYPED_BASELINE_LEAF");
  need(path.length>0&&!paths.has(path)&&!path.startsWith("/")&&!path.split("/").some(x=>["",".",".."].includes(x)),"EVERY_UNIQUE_BASELINE_PATH");
  paths.add(path);leaves.push({mode,type,blob:sha,path});
  const segs=path.split("/"),name=segs.pop(),dir=segs.join("/");
  for(let j=0;j<=segs.length;j++){const d=segs.slice(0,j).join("/");if(!dirs.has(d))dirs.set(d,[]);}
  dirs.get(dir).push({mode,type,sha,path:name});
 }
 for(const dir of [...dirs.keys()].sort((a,b)=>b.split("/").length-a.split("/").length||b.localeCompare(a))){
  if(dir==="")continue;
  const proof=T(H,dirs.get(dir)),slash=dir.lastIndexOf("/"),parent=slash<0?"":dir.slice(0,slash),name=dir.slice(slash+1);
  dirs.get(parent).push({mode:"040000",type:"tree",sha:proof.sha,path:name});need(true,"EVERY_COMPLETE_RAW_TREE_RECONSTRUCTED");
 }
 need(T(H,dirs.get("")).sha===baseline.tree,"WHOLE1610_TREE_BASELINE_ROOT");
 const objects=[...new Set(leaves.map(r=>r.blob))].sort(),rows=batch.slice(0,-1).split("\n"),missing=[],present=[];
 need(rows.length===objects.length,"EXACT_BATCH_DOMAIN_SIZE");
 rows.forEach((line,i)=>{
  const fields=line.split(" ");need(fields[0]===objects[i],"EVERY_SORTED_BATCH_OBJECT_JOIN");
  const absent=fields.length===2&&fields[1]==="missing",available=fields.length===3&&fields[1]==="blob"&&/^[0-9]+$/.test(fields[2]);
  need(absent||available,"EVERY_COMPLETE_BATCH_ROW_CLASS");
  const row={ordinal:i+1,git_blob:fields[0],status:absent?"missing":"blob",bytes:available?Number(fields[2]):null};
  (absent?missing:present).push(row);
 });
 const missingSet=new Set(missing.map(r=>r.git_blob)),missingPaths=leaves.filter(l=>missingSet.has(l.blob));
 need(leaves.length===17762&&dirs.size===1610&&objects.length===17127&&missing.length===9034&&present.length===8093&&missingPaths.length===9042,"EXACT_COMPLETE_BASELINE_ACCOUNTING");
 need(P.repair_executed===false&&P.current_candidate===null&&P.native_acceptance===null&&P.inherited_filter_observed===false,"QUALIFIED_FAILURE_ONLY_DATA");
 return {schema:"p196.ledger-baseline-hydration.failure-DATA.check.v1",status:"PASS_COMPLETE_FAILURE_DATA",
   input:H.pin(raw),conditions:Object.values(counts).reduce((a,b)=>a+b,0),categories:counts,
   source_suite_cases:caseTotal,case_receipts:caseReceipts,publication_guard_cases:12,guard_receipt:guard,
   original_failure:exec.failure_code,role:"baseline",baseline,
   total_paths:leaves.length,total_unique_blobs:objects.length,complete_tree_count:dirs.size,
   available_blobs:present.length,missing_blobs:missing.length,missing_paths:missingPaths.length,
   all_complete_original_rows_preserved:true,
   original_commit_probe:"FAILED",original_fetch:"PASS_WITHOUT_EXPLICIT_FILTER_RESET",original_batch_child:"PASS_WITH_COMPLETE_MISSING_ROWS",
   missing_object_rows:missing,missing_path_rows:missingPaths,
   custody:root.actual_custody,source_repair:null,current_ledger_success:null,native_acceptance:null};
};