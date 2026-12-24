
const norm=(base,key)=>{
 const root=/^(lean|reports|tools|research|\.github)\//.test(key);
 const parts=(root?key:base.slice(0,base.lastIndexOf("/")+1)+key).split("/");
 const out=[];for(const p of parts){if(!p||p===".")continue;if(p===".."){if(!out.length)throw Error("Path escapes root: "+key);out.pop();}else out.push(p);}
 return out.join("/");
};
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const result={};
for(const lane of ["facts","factoring"]){
 const project=lane==="facts"?"Native22CoreFacts":"NativeClosureFactoring", dir="reports/research/"+project;
 const fs=load("pin_validation_tree_files")[lane], rb=load("pin_validation_blob_results");
 const raw=p=>{if(!fs[p])throw Error("Unfetched path: "+p);const s=load("validated_blob_text_"+fs[p].sha);if(typeof s!=="string")throw Error("Missing text: "+p);return s;};
 const actual=p=>{if(!fs[p]||!rb[fs[p].sha])throw Error("Missing byte readback: "+p);return rb[fs[p].sha];};
 const source=JSON.parse(raw(dir+"/source_manifest.json")), pub=JSON.parse(raw(dir+"/publication_manifest.json"));
 const registry=JSON.parse(raw("lean/registry.d/"+project+".json"))[project];
 const dispatch=JSON.parse(raw(dir+"/dispatch.json"));
 const targets=JSON.parse(JSON.stringify(load(lane+"_pin_validation_targets")));
 const errors=[], crosschecks=[], endpointRequests=[];
 const check=(condition,label,details={})=>{crosschecks.push({check:label,passed:!!condition});if(!condition)errors.push({check:label,...details});};
 const add=(p,pin,origin)=>{targets[p]??={path:p,pins:[]};targets[p].pins.push({...pin,origin});};
 if(lane==="facts"){
  const gp=dir+"/generation_manifest.json", gm=JSON.parse(raw(gp));
  for(const [p,v] of Object.entries(gm.files))add(norm(gp,p),v,"generation_manifest.files");
  const rp=dir+"/failed_attempt_0002/receipt.json", receipt=JSON.parse(raw(rp));
  for(const [p,v]of Object.entries(receipt.files))add(norm(rp,p),v,"failed_attempt_0002/receipt.files");
  check(actual(dir+"/generate.py").sha256===source.generator_sha256&&source.generator_sha256===pub.generator_sha256,"generator direct hash");
  check(actual(gp).sha256===source.generation_manifest_sha256&&source.generation_manifest_sha256===pub.generation_manifest_sha256,"generation manifest direct hash");
  check(actual("lean/registry.d/"+project+".json").sha256===pub.registry_sha256,"registry direct hash");
  check(source.post_generation_proof_patch_count===2&&pub.post_generation_proof_patch_count===2,"two explicit proof-body repairs retained");
  check(dispatch.exact_provisional_cache_key===source.provisional_build_cache.exact_key&&source.provisional_build_cache.require_exact_hit===true,"mandatory original provisional cache");
 }
 for(const p of Object.keys(load(lane+"_nested_pin_files")))add(p,{}, "new immutable metadata actual readback");
 let pinRecords=0, scalarComparisons=0;
 const bindings=[];
 for(const [p,t] of Object.entries(targets)){
  let a;try{a=actual(p);}catch(e){errors.push({check:"actual blob readback",path:p,error:String(e)});continue;}
  for(const pin of t.pins){
   ++pinRecords;
   for(const field of ["sha256","bytes","git_blob"]){
    const v=pin[field]??(field==="sha256"?pin.source_sha256:undefined);
    if(v===undefined)continue;
    ++scalarComparisons;
    if(a[field]!==v)errors.push({check:"immutable file pin",path:p,field,expected:v,actual:a[field],origin:pin.origin});
   }
  }
  check(a.byte_count_matches===true,"Git byte count: "+p);
  bindings.push({path:p,git_blob:a.git_blob,sha256:a.sha256,bytes:a.bytes,pin_records:t.pins.length});
 }
 check(equal(source.modules,pub.modules),"identical source/publication module rows");
 check(equal(registry.modules,source.modules.map(x=>x.module)),"registry module order");
 check(equal(registry.endpoints,source.modules.flatMap(x=>x.endpoints)),"registry endpoint order");
 check(new Set(registry.modules).size===registry.modules.length,"unique owned modules");
 check(new Set(registry.endpoints).size===registry.endpoints.length,"unique owned endpoints");
 check(registry.roots.every(x=>registry.modules.includes(x)),"registry roots owned");
 check(Object.keys(registry.endpoint_modules).length===registry.endpoints.length,"endpoint mapping cardinality");
 for(const row of source.modules){
  const prints=actual(row.path).printed_axioms||[];
  for(const ep of row.endpoints){
   check(registry.endpoint_modules[ep]===row.module,"endpoint owner: "+ep);
   const names=prints.filter(n=>ep===n||ep.endsWith("."+n));
   const unique=names.length===1&&row.endpoints.filter(e=>e===names[0]||e.endsWith("."+names[0])).length===1;
   check(unique,"explicit source-local axiom request: "+ep,{printed:prints});
   if(unique)endpointRequests.push({endpoint:ep,module:row.module,source_request:names[0],scope:"Syntactic unique suffix match in the exact source file; Lean name resolution remains a canonical gate obligation."});
  }
  check(prints.length===row.endpoints.length,"source request count: "+row.module);
 }
 const baseline="2a50e3e31712c89ac8cd6cfa04626f0e423d6063";
 check(source.base_commit===baseline&&(typeof source.accepted_source_baseline==="string"?source.accepted_source_baseline:source.accepted_source_baseline.commit)===baseline&&pub.base_commit===baseline&&(typeof pub.accepted_source_baseline==="string"?pub.accepted_source_baseline:pub.accepted_source_baseline.commit)===baseline&&dispatch.accepted_source_baseline===baseline,"accepted immutable baseline");
 const branch=lane==="facts"?"research/41ada-native22-core-facts":"research/41ada-native-closure-factoring-snapshot";
 const wp=lane==="facts"?".github/workflows/research-41ada-native22-core-facts.yml":".github/workflows/research-41ada-native-closure-factoring.yml";
 const workflow=raw(wp);
 check(workflow.includes(branch),"exact workflow branch");
 check(!workflow.includes("git fetch origin main")&&!workflow.includes("git merge --"),"no live-main merge in verification gate");
 check(workflow.includes("python3 tools/verify.py")&&workflow.includes("--changed"),"unchanged canonical verifier invocation");
 check(workflow.includes("8388608")&&workflow.includes("1200"),"per-file resource limits retained");
 check(actual("tools/verify.py").git_blob==="10fbd2b28ebef21370adac7f9a18f0a91632b5d3","unchanged canonical verifier bytes");
 check(dispatch.source_manifest_sha256===actual(dir+"/source_manifest.json").sha256,"dispatch source-manifest hash");
 check(dispatch.publication_manifest_sha256===actual(dir+"/publication_manifest.json").sha256,"dispatch publication-manifest hash");
 check(dispatch.workflow_sha256===actual(wp).sha256,"dispatch workflow hash");
 const cache=source.genuine_import_cache;
 check(equal(cache,pub.genuine_import_cache),"identical source/publication imported-cache descriptor");
 check(cache.consumer_sha256===actual(dir+"/restore_import_cache.py").sha256&&cache.consumer_git_blob===actual(dir+"/restore_import_cache.py").git_blob,"actual consumer identity");
 if(lane==="facts"){
  check(dispatch.consumer_sha256===actual(dir+"/restore_import_cache.py").sha256,"dispatch consumer hash");
  check(dispatch.import_readback_caller_sha256===actual(dir+"/check_genuine_imports.py").sha256,"dispatch v3 caller hash");
  check(dispatch.hash_query_sha256===actual(dir+"/lake_file_hash.lean.txt").sha256,"dispatch SDK-only hash query");
  check(dispatch.owned_modules===260&&dispatch.owned_endpoints===307&&pub.source_count===260&&pub.audited_endpoint_count===307,"exact 260/307 scope");
 }else{
  check(dispatch.verification_branch===branch&&pub.publication_branch===branch,"snapshot branch metadata");
  check(dispatch.warm_preflight_sha256===actual(dir+"/warm_cache_preflight.py").sha256,"dispatch warm preflight hash");
  check(dispatch.prefix_consumer_unchanged===actual(dir+"/restore_import_cache.py").git_blob,"dispatch v2 consumer identity");
  check(dispatch.imported_prefix_sha256===cache.bundle_sha256,"dispatch exact prefix descriptor");
  check(dispatch.proof_sources===5&&dispatch.endpoint_audits===35&&pub.source_count===5&&pub.audited_endpoint_count===35,"exact 5/35 scope");
  check(source.current_main_acceptance_claim===false&&pub.current_main_acceptance_claim===false&&dispatch.current_main_acceptance_claim===false&&dispatch.main_mutation===false,"immutable snapshot-only acceptance scope");
  const policy=JSON.parse(raw(dir+"/verification_snapshot_policy.json"));
  check(policy.accepted_source_baseline===baseline&&policy.branch===branch&&policy.exact_source_count===5&&policy.exact_endpoint_count===35,"snapshot policy");
  check(equal(policy.source_blobs,source.modules.map(({path,git_blob,source_sha256})=>({path,git_blob,source_sha256}))),"snapshot mathematical source map");
 }
 result[lane]={
  schema:"p196-immutable-recursive-pin-validation-v1",
  status:errors.length?"FAILED":"PASS_EXACT_IMMUTABLE_FILE_PINS_AND_METADATA",
  project,commit:load(lane+"_nested_pin_commit"),tree:load(lane+"_nested_pin_tree"),
  accepted_baseline:baseline,branch,owned_modules:source.modules.length,owned_endpoints:registry.endpoints.length,
  files:bindings.length,pin_records:pinRecords,scalar_pin_comparisons:scalarComparisons,
  registry_mapping:!errors.some(x=>/registry|endpoint|source request/.test(x.check)),
  explicit_source_audit_requests:endpointRequests,
  scope:"Exact immutable Git bytes, nested file maps, registry ownership, dispatch/source/publication consistency and frozen execution metadata only. No Lean compilation, proof replay, SAT solve, trajectory, or mathematical acceptance.",
  historical_snapshot_policy:"Historical *.snapshot and prior-version report bodies retain their exact outer byte pins; they are not reinterpreted as current-source manifests.",
  checks:crosschecks,bindings,errors
 };
}
store("final_recursive_pin_validation_results",result);
text(Object.fromEntries(Object.entries(result).map(([k,v])=>[k,{status:v.status,files:v.files,pin_records:v.pin_records,scalar_pin_comparisons:v.scalar_pin_comparisons,checks:v.checks.length,errors:v.errors.slice(0,8),error_count:v.errors.length}])));
