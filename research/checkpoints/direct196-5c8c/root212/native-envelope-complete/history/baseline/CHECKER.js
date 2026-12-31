return function run(I) {
 const H=new Function(I.hash_utility.body)();
 const checks=[], failures=[];
 const equal=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
 function sort(x){if(Array.isArray(x))return x.map(sort);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])]));return x;}
 function need(ok,name,detail=null){const r={name,pass:!!ok};if(detail!==null)r.detail=detail;checks.push(r);if(!ok)failures.push(r);}
 function pin3(p){return {bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob};}
 need(equal(H.pin(I.hash_utility.body),I.hash_utility.pin),"hash utility exact identity");
 for(const [group,rows] of Object.entries({original:I.original,candidate:I.candidate}))
   for(const [name,r] of Object.entries(rows))need(equal(H.pin(r.body),r.pin),group+" full bytes "+name);
 const O=Object.fromEntries(Object.entries(I.original).map(([k,v])=>[k,v.body]));
 const C=I.candidate.Controller.body,W=I.candidate.Workflow.body,T=I.candidate.Tests.body;
 const P=JSON.parse(I.candidate.Plan.body),A=JSON.parse(I.candidate.ActivationTemplate.body);
 const R=JSON.parse(O.Ready),F=JSON.parse(O.FixturePlan),S=JSON.parse(O.Restoration),N=JSON.parse(O.NativeDraftMap),G=JSON.parse(O.OriginalConfig);
 const base="/workspace/scratch/5c8c105226cc",root=base+"/local_firstentry_646137_v2";
 need(P.status==="DRAFT_UNSELECTED_FRESH_AUTHORITY"&&P.execution.authorized===false,"draft entry disabled");
 need(P.fresh.status==="UNSELECTED"&&["adapter","config","expected_rebind","authority_guard8","independent_adapter_peer"].every(k=>P.fresh[k]===null),"fresh authority explicitly unselected");
 need(A.status==="UNSELECTED_DO_NOT_ACTIVATE"&&A.independent_control_review===null&&A.stage_commit===null,"activation template disabled");
 need(equal(A.controller,I.candidate.Controller.pin)&&equal(A.plan,I.candidate.Plan.pin)&&equal(A.workflow,I.candidate.Workflow.pin),"activation frozen draft identities");
 need(equal(P.preflight.pin,I.candidate.Tests.pin)&&P.preflight.test_count===12&&P.preflight.python_status==="NOT_RUN","mandatory twelve tests accurately unrun");
 need(equal(P.original.transport_controller,I.original.PreparationController.pin)&&equal(P.original.ready,I.original.Ready.pin)&&equal(P.original.restoration,I.original.Restoration.pin)&&equal(P.original.fixture_plan,I.original.FixturePlan.pin),"original transport/READY/inventory pins");
 need(P.original_artifact.artifact_id===18327017150&&P.original_artifact.run_id===52957140400&&P.original_artifact.job_id===163960794009&&P.original_artifact.bytes===479588397&&P.original_artifact.head==="e0e86ea578ec4c61ac8253e3d1e18b3694007076"&&P.original_artifact.sha256==="8fd86d34f97134ba32adb274c89b2f1c8b89a1ed80348148ed243ab7fd906edb","sole exact original artifact identity");
 need(equal(R.adapter,I.original.OriginalAdapter.pin)&&equal(R.config,I.original.OriginalConfig.pin),"READY original adapter/config");
 need(R.status==="PASS_PURE_PREPARATION_UNENTERED"&&R.native_actions===0&&R.provider_builds===0&&R.provider_replays===0,"original READY unentered scope");
 need(R.source==="646137d668645465989a23a11863737669216e09"&&R.target==="646137"&&R.context===root+"/contexts/646137","READY exact singleton");
 need(R.provider_count===125&&R.runtime_records.length===1497&&R.context_files.length===253&&R.restored_accepted_objects.length===125,"exact READY inventory counts");
 need(R.selected_target.source_queries.length===0&&R.selected_target.imported_axiom_queries.length===1&&R.selected_target.audit_queries.length===1,"original four-stage query contract0/0/1/1");
 need(equal(G.limits,P.execution.limits)&&G.runner_budget_seconds===750&&G.finalization_reserve_seconds===30,"native limits and whole runner budget unchanged");
 need(equal(R.selected_target.required_leaf_stage_order,P.execution.stages)&&equal(P.execution.stages,["compile","default_replay","imported_axiom_audit","full_literal_audit"]),"exact original four-stage order");
 const paths=new Map(),restored=new Map();
 function add(path,pin,mode,label){
   const row={pin:pin3(pin),permissions:mode};
   const safe=path.startsWith(base+"/")&&!path.includes("\\")&&!path.split("/").some(x=>x==="."||x==="..");
   const prior=paths.get(path);
   need(safe&&[292,420,493].includes(mode)&&(!prior||equal(prior,row)),label);
   paths.set(path,row);
 }
 for(const [i,r] of S.files.entries()){add(r.path,r.pin,r.permissions,"original restored path "+i);restored.set(r.path,{pin:pin3(r.pin),permissions:r.permissions});}
 need(S.files.length===1747&&S.source_compiler_calls===0&&S.provider_compiler_calls===0&&S.checker_calls===0,"restoration original counts only");
 for(const [i,r] of R.runtime_records.entries()){
   need(equal(restored.get(r.path),{pin:pin3(r),permissions:r.permissions}),"runtime is exact original restored row "+i);
   paths.set(r.path,{pin:pin3(r),permissions:r.permissions});
 }
 for(const [i,r] of F.files.entries())add(F.roots[r.root]+"/"+r.path,r.pin,r.permissions,"original fixture path "+i);
 for(const [i,r] of R.context_files.entries())add(R.context+"/"+r.path,r,r.permissions,"prepared context row "+i);
 add(R.context+"/READY.json",I.original.Ready.pin,420,"original READY path");
 need(paths.size===2115,"unique original hydration paths2115");
 need([...paths.values()].reduce((n,x)=>n+x.pin.bytes,0)===1588361849,"exact bound original byte total");
 const executable=[...paths].filter(([p,r])=>r.permissions&73).map(([p])=>p).sort();
 need(equal(executable,[base+"/fresh_restore/runtime/checker_git/.lake/build/bin/lean4checker",base+"/fresh_restore/runtime/checker_git/test.sh",base+"/fresh_restore/runtime/lean-4.19.0-linux/bin/lean"].sort()),"three exact executable modes");
 const cm=new Map(R.context_files.map(x=>[R.context+"/"+x.path,x]));
 for(const [i,r] of R.restored_accepted_objects.entries()){
   const s=cm.get(r.source_path),o=cm.get(r.object_path);
   need(s&&o&&s.git_blob===r.source_git_blob&&o.git_blob===r.object_git_blob&&s.bytes===r.source_identity.bytes&&s.sha256===r.source_identity.sha256&&o.bytes===r.bytes&&o.sha256===r.sha256&&s.permissions===292&&o.permissions===292&&r.provider_compilation_or_replay===false,"whole original prepared source/object tuple "+i);
 }
 need(new Set(R.restored_accepted_objects.map(r=>r.module)).size===125,"unique exact prepared125 modules");
 need(N.status==="UNSELECTED_GUARD8_PENDING"&&N.files.length===58&&N.missing.length===1,"native map retained only as unselected draft");
 for(const [i,r] of N.files.entries())need(r.path!==".."&&!r.path.startsWith("/")&&!r.path.split("/").some(x=>x==="."||x==="..")&&/^[0-9a-f]{40}$/.test(r.pin.git_blob),"Native draft path/pin "+i);
 const sourceLines=(s,name)=>s.split("\n").filter(x=>x.startsWith(name+"="));
 need(sourceLines(C,"PLAN_PIN").length===1&&equal(JSON.parse(sourceLines(C,"PLAN_PIN")[0].slice(9)),I.candidate.Plan.pin),"controller exact PLAN pin");
 need(sourceLines(C,"TRANSPORT_PIN").length===1&&equal(JSON.parse(sourceLines(C,"TRANSPORT_PIN")[0].slice(14)),I.original.PreparationController.pin),"controller exact original helper pin");
 for(const n of P.original_transport_exports)
   need(new RegExp("^(?:def|class) "+n+"\\b","m").test(O.PreparationController),"original literal transport export "+n);
 need(equal(P.original_transport_exports,["need","identity","checked","saved","SafeRedirect","api","blob","content","core_pin","exact_path","download_exact","original_artifact"]),"bounded exact helper export list");
 need(C.includes('ast.Module(body=nodes,type_ignores=[])')&&!C.includes('["restore_copy125"]')&&!C.includes('["run_prepare_worker"]')&&!C.includes('["prepare"]'),"only literal helper definitions compiled; no original worker/main call");
 need((C.match(/H\["original_artifact"\]\(/g)||[]).length===1,"one exact original archive acquisition call");
 need(C.includes('need(BASE.is_dir() and not BASE.is_symlink() and BASE.resolve()==BASE and not any(BASE.iterdir())'),"fresh canonical BASE requirement");
 need(C.includes('len(anchors)==1')&&C.includes('info.orig_filename==info.filename')&&C.includes('not stat.S_ISLNK(mode)')&&C.includes('name not in indexed')&&C.includes('"ZIP file shadows a parent directory"'),"archive ambiguity/truncation/symlink/duplicate/collision guards");
 need(C.includes('kind in (0,stat.S_IFREG,stat.S_IFDIR)')&&C.includes('not info.flag_bits&1')&&C.includes('MAX_TOTAL_BYTES=4294967296')&&C.includes('MAX_MEMBER_BYTES=536870912'),"regular-file/encryption/size restrictions");
 need(C.includes('["exact_path"](destination(relative),row["pin"],row["permissions"])'),"whole original readback before metadata staging");
 need(C.indexOf('bound=hydrate(')<C.indexOf('stage_fresh(P,H,out,bound)')&&C.indexOf('stage_fresh(P,H,out,bound)')<C.indexOf('rebound=one_process('),"hydrate then stage then rebind order");
 need(C.includes('operation=="REUSE_UNCHANGED_ORIGINAL"')&&C.includes('operation=="PRESERVE_ORIGINAL_COPY"')&&C.includes('operation=="REPLACE_CONFIG_ONLY"')&&C.includes('operation=="ADD_NEW_METADATA"'),"explicit staged-operation categories");
 need(C.includes('relative=="CONFIG.local.json" and pin3(row["pin"])==F["config"]')&&C.includes('new_bytes(ROOT/relative,path.read_bytes(),0o444)'),"sole CONFIG replacement after exact backups");
 need(C.includes('not any(word in k.upper() for word in ("TOKEN","SECRET","PASSWORD","CREDENTIAL"))')&&C.includes('env=child_environment(os.environ)'),"tokenless child environment is actually supplied");
 need((C.match(/subprocess\.Popen\(/g)||[]).length===1&&C.includes('folder.mkdir(exist_ok=False)')&&C.includes('out/"NATIVE_DISPATCH_ONCE.json"'),"single launch implementation and durable no-retry phase names");
 need(C.includes('str(adapter),"rebind",*common')&&C.includes('str(adapter),"run",*common')&&C.includes('"--rebind-sha256",F["expected_rebind"]["sha256"]'),"exact Native CLI sequence");
 need(C.includes('["exact_path"](CONTEXT/"AUTHORITY_REBIND.json",F["expected_rebind"])')&&C.includes('["exact_path"](CONTEXT/"READY.json",P["original"]["ready"],0o644)'),"rebind receipt and immutable original READY checked");
 need(C.includes('os.killpg(process.pid,signal.SIGTERM)')&&C.includes('process.wait(timeout=30)')&&C.includes('os.killpg(process.pid,signal.SIGKILL)'),"timeout has bounded finalization grace and no retry");
 need(P.independent_control_review.selection==="ONLY_IN_ACTIVATE_AFTER_FROZEN_FILE_REVIEW"&&C.includes('pin3(a["independent_control_review"])')&&C.includes('control_review["controller"]==expected["controller"]')&&C.includes('control_review["workflow"]==a["workflow"]'),"acyclic actual independent PASS binding");
 need(C.includes('env["GITHUB_RUN_NUMBER"]=="1"')&&C.includes('env["GITHUB_RUN_ATTEMPT"]=="1"')&&C.includes('event.get("before")==stage')&&C.includes('event.get("after")==head')&&C.includes('[p["sha"] for p in commit["parents"]]==[stage]')&&C.includes('len(files)==1')&&C.includes('files[0]["status"]=="added"'),"first actual push/parent/sole ACTIVATE guards");
 need(W.includes(JSON.stringify(I.candidate.Controller.pin))&&W.includes(JSON.stringify(I.original.PreparationController.pin)),"every workflow bootstrap checksum matches exact selected source");
 need(W.includes("contents: read")&&W.includes("actions: read")&&!W.includes("contents: write")&&!W.includes("workflow_dispatch")&&W.includes("if: github.run_attempt == 1"),"read-only push-only workflow permissions and attempt");
 need(W.includes("if: always()")&&W.includes("local_first_entry_consumption/")&&W.includes("contexts/646137/evidence/")&&W.includes("contexts/646137/AUTHORITY_REBIND.json"),"always preserve consumption/original reports/rebind evidence");
 need(!W.includes("/root972-hosted646137-archive-")&&!W.includes("git push")&&!C.includes("git push")&&!C.includes("POST"),"no archive re-export/ref write or POST route");
 need((T.match(/    def test_/g)||[]).length===12&&T.includes("result.testsRun==12")&&!T.includes("E.activation_fixture()"),"exact pure test count and local fixture definition");
 need(I.actual_environment.status==="FAILED_BEFORE_PROCESS_CREATION"&&I.actual_environment.message==="No execution environment is selected for this turn.","host limitation preserved");
 // Independent path-contract model only. This is not Python or a real ZIP parser.
 function model(names){
   const seen=new Set();
   for(const n of names){
     if(!n||n.startsWith("/")||n.includes("\\")||n.includes(":")||n.includes("\0")||n.split("/").some(x=>!x||x==="."||x==="..")||seen.has(n))throw Error("unsafe");
     seen.add(n);
   }
   for(const n of names){const s=n.split("/");for(let i=1;i<s.length;i++)if(seen.has(s.slice(0,i).join("/")))throw Error("file parent");}
   const suffix="local_firstentry_646137_v2/contexts/646137/READY.json";
   const a=names.filter(n=>n===suffix||n.endsWith("/"+suffix));if(a.length!==1)throw Error("anchor");
   const p=a[0].slice(0,-suffix.length);return names.filter(n=>n.startsWith(p)).map(n=>n.slice(p.length));
 }
 const baseNames=[...paths.keys()].map(p=>"common"+p);
 const selected=model([...baseNames,"home/runner/evidence/RESULT.json"]);
 need(selected.length===2115,"synthetic full original path inventory selects exactly2115");
 for(const [name,bad] of [["traversal","../bad"],["absolute","/tmp/bad"],["backslash","a\\b"],["dot","a/./b"],["empty_component","a//b"],["drive","C:/bad"],["duplicate",baseNames[0]],["parent_file","common/workspace/scratch/5c8c105226cc"]]){
   let rejected=false;try{model([...baseNames,bad]);}catch{rejected=true;}need(rejected,"independent path boundary rejects "+name);
 }
 let ambiguous=false;try{model([...baseNames,"other/local_firstentry_646137_v2/contexts/646137/READY.json"]);}catch{ambiguous=true;}
 need(ambiguous,"independent path boundary rejects two READY suffixes");
 return {schema:"p196-hosted646137-envelope-draft-check-result-v1",
 status:failures.length?"FAIL_DRAFT_METADATA_OR_SPEC_MODEL":"PASS_DRAFT_METADATA_AND_BOUNDARY_MODEL_ONLY",
 checked:checks.length,failed:failures.length,failures,checks,
 actual_scope:{original_byte_pins:true,metadata_paths:2115,source_text_checks:true,synthetic_path_model:true},
 unexecuted:{python_tests:12,python_tests_status:"NOT_RUN",actual_archive_acquisition:0,actual_zip_extraction:0,
 authority_rebind:0,source_entry:0,lean_or_checker:0,ref_actions:0},
 selection:"UNSELECTED; this checker result is not a controller PASS or activation authority"};
}