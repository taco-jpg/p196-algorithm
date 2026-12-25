function reviewCa800Bindings(I){
 const checks=[];const canonical=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(canonical):Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])]))):v;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const check=(name,ok,details)=>{checks.push({name,status:ok?"PASS":"FAIL",...(details?{details}:{} )});if(!ok)throw Error(name);};
 const hex=(v,n)=>typeof v==="string"&&new RegExp("^[0-9a-f]{"+n+"}$").test(v);
 const rel=s=>typeof s==="string"&&s.length>0&&!s.startsWith("/")&&!s.includes("\\")&&!s.includes("\u0000")&&s.split("/").every(x=>x!==""&&x!=="."&&x!=="..");
 const F="P196.Foundations.LychrelDigitSums",P="P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction",A="P196.Actual196NongrowthAdjacency.OuterElevenNine010aThirdAlignment";
 const s=I.spec,scope=I.scope,dep=I.original_dependency_context,acc=I.original_accepted_module,cohort=I.original_cohort;
 check("one derived archive format field",eq((()=>{const x=JSON.parse(JSON.stringify(s));delete x.archive.format;return x;})(),I.original_spec)&&s.archive.format==="zip");
 check("expected module and immutable run source",s.expected.module===A&&s.expected.run_id===51700876983&&s.expected.run_attempt===1&&s.expected.source_commit==="7bab2c9ef0bfc6a8f68ebfa49e4453e716930582"&&s.expected.original_source_packet_commit==="c4042e38f25b945cc4b9e263ea78a35154aa6ef1");
 check("expected original source and audit identities",s.expected.source.bytes===15750&&s.expected.source.sha256==="9835eb35d033088129c7b0aee2a9352149a744573b21f6427b4fca40462b980a"&&s.expected.audit.bytes===2795&&s.expected.audit.sha256==="6ed844f095d0d2bb1f51383732a15da9e03c57fe6d51030d4696170b30f59fae");
 check("original alignment endpoints",eq(s.expected.endpoints,[A+".six_step_third_alignment",A+".canonical_six_step_third_alignment"]));
 check("actual original artifact metadata",eq(s.original_artifact_metadata,{artifact_id:17813664804,bytes:7187459,sha256:"bc12ed55b765d9b6b662a384d3f620acf9e4f700819a841f418dca14f1dacc81",run_id:51700876983,job_id:159821707475,source_commit:"7bab2c9ef0bfc6a8f68ebfa49e4453e716930582",raw_payload_status:"VERIFIED_ORIGINAL_BYTES"}));
 check("required complete alignment intake descriptors",["archive","manifest","accepted_module","source_member","audit_member","object","dependency_context","run_identity","native_result","intake_review","cohort_receipt"].every(k=>s[k]&&typeof s[k]==="object"&&!Array.isArray(s[k])));
 check("original selected stage arrays",["stage_receipts","stage_logs","stage_started"].every(k=>Array.isArray(s[k])&&s[k].length===3));
 check("standalone and zero old native contracts",s.status==="ORIGINAL_ALIGNMENT_MODULE_INTAKE_VERIFIED"&&s.canonical_replay_key===null&&s.trace===null&&s.old_builds===0&&s.old_replays===0&&s.unused_original_inverse_not_restored===true);
 for(const key of ["archive","intake_review"]){
  const b=s[key],m=I.local_binding_map.local_files.find(x=>x.local_file===b.local_file),local=I.materialized_directory.find(x=>x.name===b.local_file);
  check(key+" bound_origin schema",hex(b.commit,40)&&hex(b.git_blob,40)&&hex(b.sha256,64)&&Number.isInteger(b.bytes)&&b.bytes>=0&&rel(b.path)&&rel(b.local_file));
  const reduced={...b};delete reduced.format;
  check(key+" authentic original origin and local blob",eq(reduced,m)&&local.sha===b.git_blob&&local.size===b.bytes,"Existing verified origin bytes and original Git identity are reused; no archive payload read.");
 }
 const positions={manifest:"artifact-bindings.json",accepted_module:"accepted-modules/"+A+".json",source_member:"actual-target-files/"+A.replaceAll(".","/")+".lean",object:"actual-target-files/"+A.replaceAll(".","/")+".olean",audit_member:"actual-imported-audits/ImportedAudit1.lean.txt",dependency_context:"dependency-context.json",run_identity:"actual-run-identity.json",native_result:"native-attempt-result.json",cohort_receipt:"accepted-targets.json"};
 const pins=[];
 for(const [key,path] of Object.entries(positions)){check(key+" exact member position",s[key].member===path);pins.push({label:key,pin:s[key]});}
 for(let i=0;i<3;i++){
  const kind=["compile","replay","audit"][i],name="01-"+kind;
  for(const [key,path] of [["stage_receipts","stages/"+name+".json"],["stage_logs","logs/"+name+".log"],["stage_started","stages/"+name+".started.json"]]){
   const pin=s[key][i];check(key+" "+kind+" exact position",pin.member===path);pins.push({label:key+" "+kind,pin});
  }
 }
 for(const {label,pin} of pins){
  const original=I.verified_original_members.find(x=>x.path===pin.member);
  check(label+" checked_member contract",rel(pin.member)&&Number.isInteger(pin.bytes)&&pin.bytes>=0&&hex(pin.sha256,64)&&original?.verified===true&&pin.bytes===original.bytes&&pin.sha256===original.sha256&&pin.git_blob===original.git_blob&&pin.carrier_commit==="ce352d88a0354b6b280bfb192f77227673914ba1"&&pin.carrier_path===I.original_carrier_prefix+"/"+original.carrier_path,"Bound against the previously completed 101-member original intake, without repeating ZIP verification.");
 }
 check("source/audit expected descriptor equality",eq(s.expected.source,{bytes:s.source_member.bytes,sha256:s.source_member.sha256,git_blob:s.source_member.git_blob})&&eq(s.expected.audit,{bytes:s.audit_member.bytes,sha256:s.audit_member.sha256,git_blob:s.audit_member.git_blob}));
 check("selected alignment object matches original log and receipt",eq({bytes:s.object.bytes,sha256:s.object.sha256},acc.object)&&eq(acc.object,I.log_observations.object_expected_from_original_log));
 check("original alignment module acceptance schema",acc.status==="STANDALONE_ACCEPTED_MODULE"&&acc.module===A&&acc.source_commit===s.expected.source_commit&&acc.original_source_packet_commit===s.expected.original_source_packet_commit&&acc.source_sha256===s.source_member.sha256&&acc.source_bytes===s.source_member.bytes&&eq(acc.endpoints,s.expected.endpoints)&&acc.explicit_imported_types===2&&acc.trace===null&&acc.canonical_replay_key===null&&acc.old_module_builds===0&&acc.old_module_replays===0&&acc.canonical_verifier_invoked===false&&acc.ledger_written===false);
 check("original complete cohort acceptance schema",cohort.status==="STANDALONE_ACCEPTED_ALL_TARGETS"&&cohort.source_commit===s.expected.source_commit&&cohort.original_source_packet_commit===s.expected.original_source_packet_commit&&eq(cohort.modules[A],acc)&&cohort.endpoint_count===3&&cohort.explicit_imported_types===3&&cohort.old_module_builds===0&&cohort.old_module_replays===0&&cohort.canonical_verifier_invoked===false&&cohort.canonical_replay_ledger_used===false);
 const c=I.original_two_closure;
 check("minimal original two closure unchanged",c.project_module_count===2&&eq(c.project_order,[F,P])&&eq(c.modules.map(x=>x.module),[F,P])&&eq(c.modules[0].imports,["Std"])&&eq(c.modules[1].imports,[F]));
 check("original alignment accepted context schema",dep.status==="RESTORED_ORIGINAL_ACCEPTED_CONTEXT"&&dep.head===s.expected.source_commit&&dep.old_module_count===2&&eq(Object.keys(dep.dependencies).sort(),[F,P].sort())&&dep.old_builds===0&&dep.old_replays===0&&dep.new_tool_builds===0);
 for(const m of c.modules)for(const role of ["source","object"])check(m.module+" "+role+" context compatibility",eq(dep.dependencies[m.module][role],{bytes:m[role+"_bytes"],sha256:m[role+"_sha256"]}));
 check("same official checker and Lean identities",dep.checker_source_commit===c.runtime.checker_commit&&["lean","checker"].every(role=>dep.toolchain[role].sha256===c.toolchain[role].sha256)&&eq(acc.checker,dep.toolchain.checker));
 check("same original standard imports",eq(Object.fromEntries(dep.standard_imports.map(x=>[x.module,x.sha256])),Object.fromEntries(c.standard_imports.map(x=>[x.module,x.sha256]))));
 check("context binding and original stage log observation agreement",acc.dependency_context_sha256===s.dependency_context.sha256&&acc.dependency_context_sha256===I.log_observations.dependency_context_expected_sha256&&eq(acc.stage_receipts,I.log_observations.original_stage_receipt_hashes_expected_from_original_log)&&eq(acc.observed_axioms,I.log_observations.observed_axioms_from_original_log));
 check("run identity and native result compatibility",I.original_identity.source_commit===s.expected.source_commit&&I.original_identity.github_run_id==="51700876983"&&I.original_identity.github_run_attempt==="1"&&I.original_identity.mode==="standalone"&&I.original_identity.canonical_verifier_invoked===false&&I.original_identity.canonical_ledger_written===false&&I.original_outcome.status===s.original_cohort_status&&I.original_outcome.completed_modules.includes(A)&&eq(I.original_outcome.produced_objects[A],acc.object));
 for(let i=0;i<3;i++){
  const k=["compile","replay","audit"][i],r=I.original_stages[i],beg=I.original_started[i];
  const cmd=k==="compile"?[dep.toolchain.lean.path,"-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true","-o",A.replaceAll(".","/")+".olean",A.replaceAll(".","/")+".lean"]:k==="replay"?[dep.toolchain.checker.path,"-v",A]:[dep.toolchain.lean.path,"-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true","ImportedAudit1.lean"];
  check(k+" original stage command contract",r.module===A&&r.kind===k&&eq(r.command,cmd)&&["command","cwd","environment","module","kind","source_hashes_before","object_hashes_before","direct_dependency_bindings"].every(key=>eq(beg[key],r[key])));
  check(k+" original passed receipt and same object",r.status==="PASS"&&r.returncode===0&&r.timed_out===false&&r.interrupted===false&&r.failure===null&&r.warning_seen===false&&r.address_space_limit_bytes===8*1024**3&&r.cpu_affinity.length===1&&r.elapsed_seconds>=0&&r.elapsed_seconds<=1200&&r.aggregate_wall_seconds>=0&&r.aggregate_wall_seconds<=1200&&r.dependency_context_sha256===acc.dependency_context_sha256&&eq(r.direct_dependency_bindings,{[P]:dep.dependencies[P].object})&&eq(r.source_hashes_before,r.source_hashes_after)&&r.source_hashes_before[A]===s.source_member.sha256&&eq(r.object_hashes_after[A],acc.object)&&(k==="compile"?r.object_hashes_before[A]===null:eq(r.object_hashes_before,r.object_hashes_after)));
  check(k+" original started environment/log binding",beg.source_sha256===s.source_member.sha256&&beg.timeout_seconds>0&&beg.timeout_seconds<=1200&&r.environment.LEAN_PATH===r.cwd&&["LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE"].every(key=>r.environment[key]==="1")&&r.log_sha256===s.stage_logs[i].sha256);
 }
 check("fixed scope remains unarmed",scope.status==="UNFROZEN"&&scope.activation_base===null&&scope.root_control_review===null&&scope.source_api_review===null);
 check("corrected scope intake binding and readiness",scope.alignment_intake_sha256===I.derived_intake_sha256&&scope.raw_original_alignment_acceptance_ready===true);
 check("fixed scope cardinality and old input zero counts",scope.new_module_count===2&&scope.new_endpoint_count===2&&scope.old_module_count===3&&eq(scope.selected_old_modules,[F,P,A])&&["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>scope[k]===0)&&scope.canonical_verifier_invoked===false);
 check("immutable source manifest complete target match",eq(I.source_manifest.targets,scope.targets)&&I.source_manifest_git_blob==="4b183a4488a3ec605843b6975c896d458124b90b"&&scope.source_commit==="9d87c2d6ed511eda209fb6b9d55147d7916121de");
 for(const t of scope.targets){
  const f=I.target_inputs[t.module],r=f.review_json;
  check(t.module+" authentic copied source review bytes",f.review_binding.bytes===t.review.bytes&&f.review_binding.sha256===t.review.sha256&&f.review_binding.git_blob===t.review.git_blob);
  check(t.module+" expected original review schema",r.status===t.review.status&&eq(r.blockers,[])&&r.module===t.module&&r.source_commit===t.source_origin_commit&&eq([t.module+"."+r.endpoint],t.endpoints));
  for(const [role,key] of [["source","source"],["audit",t.review.audit_field]]){
   const item=r[key],actual=f[role+"_binding"];const path=item.path.startsWith("sources/")?r.packet+"/"+item.path:item.path;
   check(t.module+" "+role+" full original review fields",["bytes","sha256","git_blob"].every(field=>item[field]===t[role+"_"+field]&&actual[field]===t[role+"_"+field])&&path===t[role+"_origin_path"]);
  }
  check(t.module+" direct imports",eq(f.imports,t.source_imports)&&eq(f.imports.filter(m=>m!=="Std"),t.imports));
  check(t.module+" source and full imported audit commands",eq(f.source_axiom_commands,t.source_axiom_commands)&&eq(f.audit_axiom_commands,t.endpoints)&&f.audit_example_count===1);
 }
 const g=I.full_closure;
 check("full closure exact selected graph",eq(g.old_modules,[F,P,A])&&eq(g.new_modules,scope.targets.map(t=>t.module))&&eq(g.new_endpoints,scope.targets.flatMap(t=>t.endpoints))&&g.old_native_calls===0);
 check("all unchanged pinned preflight text inputs",I.pinned_text_checks.every(x=>x.pass),I.pinned_text_checks);
 check("old archive and Foundation origin descriptors unchanged",I.original_two_directory_checks.every(x=>x.pass),I.original_two_directory_checks);
 return {status:"DERIVED_METADATA_AND_ACTUAL_PREFLIGHT_CONTRACTS_PASS_UNFROZEN",checks,blockers:[],new_payload_reads:0,new_native_calls:0,source_review_repeated:false,scope_activated:false};
}
