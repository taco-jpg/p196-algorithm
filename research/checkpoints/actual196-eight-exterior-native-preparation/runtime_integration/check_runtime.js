"use strict";
function checkEightRuntime(input,built,H,R) {
 const checks=[], models=[];
 const check=(id,pass,detail=null)=>{checks.push({id,pass:!!pass,...(detail===null?{}:{detail})});};
 const same=(a,b)=>R.stable(a)===R.stable(b), clone=x=>JSON.parse(JSON.stringify(x));
 const files=built.files,prefix=input.prefix,scope=JSON.parse(files["scope.json"]);
 const controller=files["prepare_eight_union93_gate.py"],workflow=files["research-serotine95-eight-exterior-union93.yml.txt"];
 const contract=JSON.parse(files["CONTROL_REVIEW_CONTRACT.json"]);
 const union=JSON.parse(files["PROVIDER_UNION93.json"]),base=JSON.parse(files["PROVIDER_UNION.json"]);
 const plan=JSON.parse(files["EXTRA_PROVIDER_RESTORATION_PLAN.json"]);
 const schemas=JSON.parse(files["SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]);
 const current=R.blocks(controller),before=R.blocks(input.baseline.controller);
 const cb=n=>current.list.find(x=>x.name===n).body;
 const extra=files["restore_existing_git2.py"];
 check("actual-parent-exact",input.actual_parent.sha==="cea7e7b88922dbf1aea476added0350fbf4d4015"&&input.actual_parent.tree.sha==="1e18bc7afd115b61f5eddce5dc8bd817e2cdf364");
 check("no-current-operations",Object.values(input.operations).every(x=>x===0));
 for(const[n,t]of Object.entries(input.preparation)){
  const p=input.preparation_origins[n];
  check("current-preparation-origin:"+n,p.commit===input.actual_parent.sha&&p.path===prefix+"/"+n&&p.relative_leaf.sha===H(t).git_blob&&p.relative_leaf.size===H(t).bytes);
 }
 for(const[n,t]of Object.entries(input.baseline.support)){
  const p=input.baseline.current_in_parent_entries[n];
  check("baseline-support:"+n,p.sha===H(t).git_blob&&p.size===H(t).bytes&&p.mode==="100644");
 }
 const fwd={prepare_eight_union93_gate_py:input.baseline.controller,workflow:input.baseline.workflow};
 let c=input.baseline.controller,w=input.baseline.workflow;
 for(const f of built.frames){
  const v=f.file.endsWith(".py")?c:w;check("unique-forward:"+f.id,v.split(f.before).length===2);
  const n=v.replace(f.before,f.after);if(f.file.endsWith(".py"))c=n;else w=n;
 }
 check("whole-forward-controller",c===controller);check("whole-forward-workflow",w===workflow);
 for(const f of built.frames.slice().reverse()){
  const v=f.file.endsWith(".py")?c:w;check("unique-inverse:"+f.id,v.split(f.after).length===2);
  const n=v.replace(f.after,f.before);if(f.file.endsWith(".py"))c=n;else w=n;
 }
 check("whole-inverse-controller",c===input.baseline.controller);check("whole-inverse-workflow",w===input.baseline.workflow);
 check("same-callable-set",same(current.list.map(x=>x.name),before.list.map(x=>x.name)));
 const changed=["load_scope","bind_control_review","preflight","prepare","NativeGate"];
 check("exact-five-changed-blocks",same(built.functionBindings.changed_controller_callables,changed));
 for(const x of before.list)if(!changed.includes(x.name))check("unchanged-callable:"+x.name,cb(x.name)===x.body);
 const stage=b=>b.slice(b.indexOf("    def stage("),b.indexOf("    def execute(",b.indexOf("    def stage(")));
 check("native-stage-whole-exact",stage(cb("NativeGate"))===stage(before.list.find(x=>x.name==="NativeGate").body));
 for(const name of ["sources","objects","require_integrity","direct_dependencies"]){
  const method=(body,n)=>{const a=body.indexOf("    def "+n+"("),z=body.indexOf("\n    def ",a+1);return body.slice(a,z<0?undefined:z);};
  check("native-method-exact:"+name,method(cb("NativeGate"),name)===method(before.list.find(x=>x.name==="NativeGate").body,name));
 }
 for(const n of ["restore_original_members.py","restore_union91.py","original_provider.py"])check("unchanged-program:"+n,files[n]===input.baseline.support[n]);
 for(const n of ["restore_existing_git2.py","git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","PROVIDER_UNION93.json","EXTRA_PROVIDER_RESTORATION_PLAN.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json","scope.json","PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","FULL_PUBLIC_TYPES.json"])
   check("sealed-preparation-whole:"+n,files[n]===input.preparation[n]);
 check("base91-file-whole-exact",files["PROVIDER_UNION.json"]===input.preparation["BASE_PROVIDER_UNION91.json"]||files["PROVIDER_UNION.json"]===input.baseline.support["PROVIDER_UNION.json"]);
 check("base91-independent-guard",files["restore_union91.py"].includes('union["provider_count"] == 91')&&files["restore_union91.py"].includes('here / "PROVIDER_UNION.json"'));
 check("93-first91-rows-exact",same(union.providers.slice(0,91),base.providers)&&same(union.order.slice(0,91),base.order));
 check("union93-unique",union.provider_count===93&&union.providers.length===93&&new Set(union.order).size===93);
 check("two-extra-order",same(union.order.slice(91),plan.providers.map(p=>p.module)));
 check("fixed-scope",scope.new_module_count===8&&scope.new_endpoint_count===8&&scope.new_native_stages===24&&scope.old_module_count===93&&scope.provider_union_count===93);
 check("scope-inactive",scope.status==="PREPARED_INACTIVE");
 for(const k of ["source_commit","activation_base","root_control_review","independent_control_review"])check("null-scope:"+k,scope[k]===null);
 check("future-fields-null",Object.values(input.future).every(x=>x===null));
 check("contract-source-unbound",contract.reviewed_commit===null&&contract.source_identity_binding_pending===true);
 check("contract-counts",contract.new_module_count===8&&contract.new_endpoint_count===8&&contract.old_module_count===93&&contract.new_native_stages===24&&contract.legacy_graft_count===111);
 check("contract-future-null",contract.future_accepted_nine_result===null&&contract.future_retirement_commit===null&&contract.future_activation_base===null);
 check("24-current-role-pins",Object.keys(contract.roles).length===24&&Object.keys(built.roles).length===24);
 for(const[role,n]of Object.entries(built.roles))check("current-role:"+role,same(contract.roles[role],{path:prefix+"/"+n,...H(files[n])}));
 check("fresh-distinct-controls",same(contract.controls_required,["root","independent"])&&contract.current_approval===false&&contract.distinct_reviewer_strings_required===true);
 check("two-control-distinct-native-guard",cb("preflight").includes("len(reviewers)==len(set(reviewers))==2"));
 check("old-git-controls-retained",cb("preflight").includes('commits.update(pin["commit"] for _,pin in control_reviews)')&&cb("bind_control_review").includes('git("show",scope["source_commit"]+":"+tracked)==path.read_bytes()'));
 check("historical-mapped-only",cb("review_bytes")===before.list.find(x=>x.name==="review_bytes").body&&cb("preflight").includes("cache.read(origin,target[role+\"_bytes\"])"));
 check("review-schema-list-exact",same(schemas.allowed,["p196-independent-source-api-review-v1","p196-genuine-source-api-review-v1"]));
 check("review-schema-per-target",same(schemas.per_module,Object.fromEntries(scope.targets.map(t=>[t.module,t.source_review_schema]))));
 check("preflight-schema-target-authority",cb("preflight").includes('reviewed["schema"]==target["source_review_schema"]==schemas["per_module"][target["module"]]'));
 check("descriptor-canonical",built.descriptor===H(R.stable(scope.targets)).sha256&&controller.includes('TARGET_DESCRIPTOR_SHA="'+built.descriptor+'"'));
 const fullTypes=JSON.parse(files["FULL_TYPE_INVENTORY.json"]);
 const cache=JSON.parse(files["GIT_ORIGIN_CACHE_MANIFEST.json"]);
 const address=new Map(cache.entries.map(e=>[e.original_commit+"\0"+e.original_path,e]));
 check("exact-cache-counts",cache.entries.length===197&&Object.keys(cache.original_api_commits).length===46&&cache.entries.filter(x=>x.content_kind==="opaque_binary").length===16);
 for(const [index,t] of scope.targets.entries()){
  const sn=t.source_path.slice(prefix.length+1),an=t.audit_path.slice(prefix.length+1);
  const source=files[sn],audit=files[an],review=JSON.parse(files[t.original_source_review.local_file]);
  check("current-pair-exact:"+index,source===input.preparation[sn]&&audit===input.preparation[an]);
  for(const role of ["source","audit"]){
   const name=role==="source"?sn:an,pin=H(files[name]),e=address.get(t[role+"_origin_commit"]+"\0"+t[role+"_origin_path"]);
   check("source-pin:"+index+":"+role,pin.bytes===t[role+"_bytes"]&&pin.sha256===t[role+"_sha256"]&&pin.git_blob===t[role+"_git_blob"]);
   check("source-cache:"+index+":"+role,!!e&&e.expected.bytes===pin.bytes&&e.expected.sha256===pin.sha256&&e.expected.git_blob_sha1===pin.git_blob);
   const r=review[role];check("source-review-authority:"+index+":"+role,r.commit===t[role+"_origin_commit"]&&r.path===t[role+"_origin_path"]&&r.bytes===pin.bytes&&r.sha256===pin.sha256&&r.git_blob_sha1===pin.git_blob);
  }
  const rp=H(files[t.original_source_review.local_file]),re=address.get(t.original_source_review.commit+"\0"+t.original_source_review.path);
  check("review-cache:"+index,!!re&&re.expected.git_blob_sha1===rp.git_blob&&rp.git_blob===t.original_source_review.git_blob&&rp.bytes===t.original_source_review.bytes&&rp.sha256===t.original_source_review.sha256);
  check("source-review-schema:"+index,review.schema===t.source_review_schema&&review.schema===schemas.per_module[t.module]&&schemas.allowed.includes(review.schema));
  check("source-review-status:"+index,review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.native_acceptance===false&&review.blockers.length===0&&review.checks_failed===0&&review.reviewed_commit===t.source_origin_commit);
  check("public-full-types:"+index,same(review.endpoints,t.endpoints)&&same(review.full_public_types,review.full_expanded_types)&&same(fullTypes.modules[index].full_public_types,review.full_public_types)&&review.full_expanded_audit_matches_public_type_byte_for_byte===true);
  const imports=source.split("\n").map(x=>x.trim()).filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
  check("target-imports:"+index,same(imports,t.imports));
  check("source-axiom-print:"+index,same([...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.source_axiom_commands));
  check("audit-axiom-print:"+index,same([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.endpoints));
 }
 const project=JSON.parse(files["PROJECT_CLOSURE.json"]),seen=new Set();
 check("project-order",same(project.project_order,[...union.order,...scope.targets.map(t=>t.module)]));
 for(const node of [...project.old_modules,...project.new_modules]){
  const deps=node.imports.filter(m=>m.startsWith("P196."));
  check("dependency-order:"+node.module,deps.every(m=>seen.has(m))&&same(project.project_edges[node.module],deps));
  seen.add(node.module);
 }
 check("complete-project101",seen.size===101&&project.unselected_dependencies.length===0&&project.native_reexecution_of_old===0);
 const prepare=cb("prepare"),ng=cb("NativeGate");
 const baseCall=prepare.indexOf("restoration=union_module().restore("),baseCheck=prepare.indexOf('restoration["provider_count"]==91'),
 extraCall=prepare.indexOf("extra_result=restore_existing_git2.restore("),append=prepare.indexOf('old[module]={"source_bytes"'),finalCheck=prepare.indexOf("assert len(old)==93"),runtime=prepare.indexOf("runtime_root=provider.restore_runtime");
 check("restore-sequence",baseCall>=0&&baseCall<baseCheck&&baseCheck<extraCall&&extraCall<append&&append<finalCheck&&finalCheck<runtime);
 check("base-assertions91-182-preserved",prepare.includes('restoration["status"]=="VERIFIED" and restoration["provider_count"]==91 and restoration["source_object_files"]==182'));
 check("extra-call-exact",prepare.includes("restore_existing_git2.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration)"));
 check("extra-result-counts",prepare.includes('extra_result["base_provider_count"]==91 and extra_result["extra_provider_count"]==2')&&prepare.includes('extra_result["provider_count"]==93 and extra_result["source_object_files"]==4'));
 check("preserve-base-flat-map",prepare.includes('canonical_json({m:old[m] for m in EXPECTED_BASE_MODULES})==base_old'));
 check("complete-context93-186",prepare.includes('len(dependencies)==93')&&prepare.includes('"source_object_files":186'));
 check("flat-original-fields",["source_bytes","source_sha256","object_bytes","object_sha256","imports","restoration","accepted_key","acceptance_kind"].every(k=>prepare.includes('"'+k+'"')));
 check("native-base-still91-182",ng.includes('restored_result["status"]=="VERIFIED" and restored_result["provider_count"]==91')&&ng.includes('restored_result["source_object_files"]==182'));
 check("native-complete93-186",ng.includes('self.bound["provider_union_count"]==93')&&ng.includes('self.bound["source_object_files"]==186'));
 check("native-both-result-context-pins",ng.includes('for result in (restored_result,extra_result):')&&ng.includes('item[role]==self.bound["dependencies"][module][role]'));
 check("base-and-complete-files-distinct",prepare.includes('"base_provider_union_sha256":digest(HERE/"PROVIDER_UNION.json")')&&prepare.includes('"provider_union_sha256":digest(HERE/"PROVIDER_UNION93.json")'));
 check("extra-result-file-pinned",ng.includes('self.bound["existing_git_result_sha256"]==digest(extra_path)')&&prepare.includes('"existing_git_result_sha256":digest(EVIDENCE/"EXTRA_EXISTING_GIT2_RESULT.json")'));
 for(const line of ['FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]','CAP=8*1024**3','BUDGET=1200','VERIFIER_SHA="825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"'])
  check("native-guard:"+line,controller.includes(line)&&input.baseline.controller.includes(line));
 check("exact-full-stage-count",ng.includes('len(self.receipts)==24 and len(self.accepted)==8')&&ng.includes('"native_processes":24'));
 for(const line of ["permissions:\n  contents: read\n  actions: read","fetch-depth: 2","timeout-minutes: 40","cancel-in-progress: false","ulimit -v 8388608","ulimit -s 65536","ulimit -t 1200","timeout --signal=TERM --kill-after=10s 1200"])
  check("workflow-guard:"+line,workflow.includes(line)&&input.baseline.workflow.includes(line));
 check("no-active-workflow-output",!Object.keys(files).some(n=>n.startsWith(".github/")));
 check("workflow-extra-syntax-only",workflow.includes("python3 -m py_compile "+prefix+"/prepare_eight_union93_gate.py "+prefix+"/restore_union91.py "+prefix+"/restore_existing_git2.py"));
 check("no-original-fetch-extra",!/import (?:requests|urllib|subprocess|tarfile|zipfile)|\bsubprocess\./.test(extra)&&extra.includes("data = cache.read(origin, cap)"));
 check("extra-pins-plan",extra.includes(JSON.stringify(H(files["EXTRA_PROVIDER_RESTORATION_PLAN.json"])))&&extra.includes(JSON.stringify(H(files["PROVIDER_UNION93.json"]))));
 check("extra-original-acceptance-guard",extra.includes('record["status"] == "STANDALONE_ACCEPTED_MODULE"')&&extra.includes('record["explicit_imported_types"] == len(record["endpoints"]) == 2'));
 check("extra-original-three-stage-guard",extra.includes('len(record["stage_receipts"]) == 3')&&extra.includes('receipt["status"] == stage["status"] == "PASS"'));
 check("extra-dependency-identity-guard",extra.includes('dependency["dependencies"][dep][role] == base[dep][role]')&&extra.includes('stage["direct_dependency_bindings"][dep] == base[dep]["object"]'));
 check("extra-no-overwrite-no-symlink",extra.includes('not path.exists() and not path.is_symlink()')&&extra.includes('not any(p.is_symlink() for p in path.parents)')&&extra.includes('with path.open("xb")'));
 const flat=r=>({source_bytes:r.source.bytes,source_sha256:r.source.sha256,object_bytes:r.object.bytes,object_sha256:r.object.sha256,
   imports:r.imports,restoration:r.restoration,accepted_key:r.accepted_key,acceptance_kind:r.acceptance_kind});
 const baseRows=Object.fromEntries(base.providers.map(r=>[r.module,flat(r)]));
 const baseResult={status:"VERIFIED",provider_count:91,source_object_files:182,providers:Object.fromEntries(base.providers.map(r=>[r.module,{source:{bytes:r.source.bytes,sha256:r.source.sha256},object:{bytes:r.object.bytes,sha256:r.object.sha256},imports:r.imports}])),original_artifact_requests:0,accepted_proof_processes:0,native_processes:0,ref_mutations:0};
 const extraResult={status:"VERIFIED_EXISTING_GIT2_DATA_ONLY",base_provider_count:91,extra_provider_count:2,provider_count:93,source_object_files:4,
   providers:Object.fromEntries(union.providers.slice(91).map(r=>[r.module,{source:{bytes:r.source.bytes,sha256:r.source.sha256},object:{bytes:r.object.bytes,sha256:r.object.sha256},imports:r.imports}])),original_artifact_requests:0,accepted_proof_processes:0,native_processes:0,ref_mutations:0,canonical_keys_created:0,trace_files_created:0};
 function integrate(b,e) {
  const require=(p,s)=>{if(!p)throw Error(s);};
  require(b.status==="VERIFIED"&&b.provider_count===91&&b.source_object_files===182,"base counts");
  require(["original_artifact_requests","accepted_proof_processes","native_processes","ref_mutations"].every(k=>b[k]===0),"base operations");
  require(same(Object.keys(b.providers),base.order),"base members");
  for(const row of base.providers)for(const role of ["source","object"])require(same(b.providers[row.module][role],{bytes:row[role].bytes,sha256:row[role].sha256}),"base identity");
  require(e.status==="VERIFIED_EXISTING_GIT2_DATA_ONLY"&&e.base_provider_count===91&&e.extra_provider_count===2&&e.provider_count===93&&e.source_object_files===4,"extra counts");
  require(["original_artifact_requests","accepted_proof_processes","native_processes","ref_mutations","canonical_keys_created","trace_files_created"].every(k=>e[k]===0),"extra operations");
  require(same(Object.keys(e.providers),union.order.slice(91)),"extra members");
  const old=clone(baseRows);
  for(const row of union.providers.slice(91)){
   const entry=e.providers[row.module];require(!old[row.module],"duplicate");
   require(same(entry.imports,row.imports),"extra imports");
   for(const role of ["source","object"])require(same(entry[role],{bytes:row[role].bytes,sha256:row[role].sha256}),"extra identity");
   old[row.module]=flat(row);
  }
  require(Object.keys(old).length===93&&same(Object.keys(old),union.order),"completed membership");
  require(same(Object.fromEntries(base.order.map(m=>[m,old[m]])),baseRows),"base preserved");
  return old;
 }
 function model(id,edit,wantPass){let pass=false,error=null,b=clone(baseResult),e=clone(extraResult);edit(b,e);try{integrate(b,e);pass=true;}catch(x){error=String(x.message);}models.push({id,expected_accept:wantPass,actual_accept:pass,pass:pass===wantPass,reason:error});check("boundary:"+id,pass===wantPass);}
 model("exact91-plus2",()=>{},true);
 for(const[k,v]of Object.entries({status:"FAILED",provider_count:93,source_object_files:186,original_artifact_requests:1,accepted_proof_processes:1,native_processes:1,ref_mutations:1}))
  model("base-reject-"+k,b=>{b[k]=v;},false);
 for(const[k,v]of Object.entries({status:"VERIFIED",base_provider_count:93,extra_provider_count:1,provider_count:91,source_object_files:186,original_artifact_requests:1,accepted_proof_processes:1,native_processes:1,ref_mutations:1,canonical_keys_created:1,trace_files_created:1}))
  model("extra-reject-"+k,(b,e)=>{e[k]=v;},false);
 model("missing-base-provider",b=>{delete b.providers[base.order[0]];},false);
 model("missing-extra-provider",(b,e)=>{delete e.providers[union.order[91]];},false);
 model("extra-reorders-providers",(b,e)=>{e.providers=Object.fromEntries(Object.entries(e.providers).reverse());},false);
 for(const m of [base.order[0],"P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"])
  for(const role of ["source","object"])model("base-substitution:"+m+":"+role,b=>{b.providers[m][role].sha256="0".repeat(64);},false);
 for(const m of union.order.slice(91))for(const role of ["source","object"])for(const key of ["bytes","sha256"])
  model("extra-substitution:"+m+":"+role+":"+key,(b,e)=>{e.providers[m][role][key]=key==="bytes"?1:"0".repeat(64);},false);
 for(const m of union.order.slice(91))model("extra-import-substitution:"+m,(b,e)=>{e.providers[m].imports=[];},false);
 const integrated=integrate(baseResult,extraResult);
 for(const m of union.order.slice(91))check("extra-flat-eight-fields:"+m,same(Object.keys(integrated[m]).sort(),["source_bytes","source_sha256","object_bytes","object_sha256","imports","restoration","accepted_key","acceptance_kind"].sort()));
 const schemaAccept=(target,s)=>s===target.source_review_schema&&s===schemas.per_module[target.module]&&schemas.allowed.includes(s);
 for(const t of scope.targets){check("schema-model-correct:"+t.module,schemaAccept(t,t.source_review_schema));
  const wrong=schemas.allowed.find(s=>s!==t.source_review_schema);check("schema-model-other-allowed-rejected:"+t.module,!schemaAccept(t,wrong));
  check("schema-model-arbitrary-rejected:"+t.module,!schemaAccept(t,"p196-unapproved-review-v1"));}
 for(const g of input.original_grafts){const e=input.baseline.current_in_parent_entries[g.path];check("unchanged-graft:"+g.path,e.sha===g.sha&&e.size===g.size&&e.mode==="100644");}
 check("graft111",input.original_grafts.length===111&&new Set(input.original_grafts.map(x=>x.path)).size===111);
 check("executable-inputs-complete",built.executableFiles.every(n=>typeof files[n]==="string"));
 check("evidence-controls-complete-except-self-report",built.controlFiles.every(n=>n==="AUTHOR_CHECKS.json"||typeof files[n]==="string"));
 return {schema:"p196-eight-runtime-author-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAILED",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,
   checks,boundary_models:models,qualification:"Static whole-text/source-binding checks and metadata-only boundary models. Python, Lean, native restoration and original or opaque payload reads were not performed.",
   prior_source_preparation_checks:{source_and_boundary:1149,binding:23,reused_by_exact_bytes_only:true},python_executions:0,lean_executions:0,accepted_proof_replays:0,original_endpoint_requests:0,opaque_payload_reads:0,ref_mutations:0};
}
