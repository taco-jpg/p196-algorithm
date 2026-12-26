function sha256Bytes(input) {
  const bytes=Array.from(input);
  if(bytes.some(n=>!Number.isInteger(n)||n<0||n>255))throw Error('Invalid byte');
  const length=bytes.length;
  const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
  const ro=(n,b)=>(n>>>b)|(n<<(32-b));
  bytes.push(128);while(bytes.length%64!==56)bytes.push(0);
  const hi=Math.floor(length/536870912),lo=(length*8)>>>0;
  bytes.push((hi>>>24)&255,(hi>>>16)&255,(hi>>>8)&255,hi&255,(lo>>>24)&255,(lo>>>16)&255,(lo>>>8)&255,lo&255);
  for(let off=0;off<bytes.length;off+=64){
    const w=new Array(64);
    for(let i=0;i<16;i++)w[i]=((bytes[off+4*i]<<24)|(bytes[off+4*i+1]<<16)|(bytes[off+4*i+2]<<8)|bytes[off+4*i+3])>>>0;
    for(let i=16;i<64;i++){
      const x=w[i-15],y=w[i-2],s0=ro(x,7)^ro(x,18)^(x>>>3),s1=ro(y,17)^ro(y,19)^(y>>>10);
      w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;
    }
    let [a,b,c,d,e,f,g,z]=h;
    for(let i=0;i<64;i++){
      const t1=(z+(ro(e,6)^ro(e,11)^ro(e,25))+((e&f)^((~e)&g))+K[i]+w[i])>>>0;
      const t2=((ro(a,2)^ro(a,13)^ro(a,22))+((a&b)^(a&c)^(b&c)))>>>0;
      z=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
    }
    const v=[a,b,c,d,e,f,g,z];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])>>>0;
  }
  return {sha256:h.map(n=>n.toString(16).padStart(8,"0")).join(""),bytes:length};
}
function utf8Bytes(text){const out=[];for(const ch of text){const c=ch.codePointAt(0);if(c<128)out.push(c);else if(c<2048)out.push(192|(c>>6),128|(c&63));else if(c<65536)out.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else out.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return out;}
function sha256Text(text){return sha256Bytes(utf8Bytes(text));}

function auditNativeWitnessCompileRepair(P,V,aliases) {
 const checks=[],reads=[],H=sha256Text,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const canonical=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canonical):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]))):x;
 const same=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const ck=(name,ok)=>{checks.push({name,pass:ok===true});if(ok!==true)throw Error(name);};
 const take=(o,k,name)=>{ck("JSON field "+name+"."+k,Object.prototype.hasOwnProperty.call(o,k));reads.push(name+"."+k);return o[k];};
 const f=P.files,base=V.originalFiles,plan=JSON.parse(f["plan.json"]),peer=JSON.parse(V.reviewRaw),r=P.requirements,inputs=P.inputs,oldInputs=JSON.parse(base["compile_source/harness/execution_inputs.json"]),oldReq=JSON.parse(base["requirements.json"]);
 const src=V.newSource,oldSource=V.sourceOriginal,oldSHA=H(oldSource).sha256,newSHA=H(src).sha256;
 ck("one literal Lean repair",oldSource.split("(∀ w : Word,").length===2&&oldSource.replace("(∀ w : Word,","(∀ w : Agent107.FoldedTransducer.Word,")===src);
 ck("source byte counts",H(oldSource).bytes===4111&&H(src).bytes===4137&&newSHA==="23318a871c807bf6007641caea49080e5530e27bf5fe15ff00919de3ec5e24f1");
 const ep=JSON.parse(V.sourceFiles["endpoint_plan.json"]);
 const fullType=src.slice(src.indexOf("theorem original_invariant_has_compact_native_witness"),src.indexOf(" := by")).trimEnd();
 ck("recorded full theorem type equals actual source",ep.endpoints[0].full_type===fullType);
 for(const[k,x]of [["status","PASS_PROFILE_COMPACT_NATIVE_WITNESS_REPAIRED_SOURCE_API"],["source_commit",V.sourceCommit],["source_sha256",newSHA],["source_bytes",4137],["module",V.cfg.module],["module_count",1],["endpoint_count",1],["accepted_dependency_modules",90],["accepted_import_module_count",90],["prospective_total_module_closure",91],["complete_target_closure",91],["endpoint_plan_sha256",H(V.sourceFiles["endpoint_plan.json"]).sha256],["import_inventory_sha256",H(V.sourceFiles["import_inventory.json"]).sha256],["source_only",true],["execution_authorized",false],["compile_calls",0],["checker_calls",0],["proof_calls",0]])ck("genuine source peer "+k,take(peer,k,"source_peer")===x);
 ck("source peer endpoints",eq(take(peer,"endpoints","source_peer"),[V.cfg.qualified]));
 const oldRows=V.originalRows;
 for(const x of oldRows){const a=aliases.find(y=>y.path==="history/original_first_compile/"+x.path);ck("retained159 original source "+x.path,a?.git_blob===x.git_blob&&a?.sha256===x.sha256&&a?.bytes===x.bytes);}
 ck("original159 retained count",oldRows.length===159);
 for(const x of V.sourceRows){const a=aliases.find(y=>y.path==="history/source_preparation/"+x.path);ck("exact repaired source identity "+x.path,a?.git_blob===x.git_blob&&a?.sha256===x.sha256&&a?.bytes===x.bytes);}
 ck("exact56 source inventory",plan.parent_source_files===56&&P.parent_inventory.files.length===56&&same(P.parent_inventory.files,V.sourceRows.map(x=>({path:x.path,git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes}))));
 const positions=(s,n)=>{const a=[];for(let i=s.indexOf(n);i>=0;i=s.indexOf(n,i+n.length))a.push(i);return a;};
 let operations=0,replacements=0;
 for(const[path,d]of Object.entries(P.derivations)){
  let x=base[path];ck("derivation parent "+path,H(x).sha256===d.parent_sha256);
  ck("derivation declared counts "+path,d.operation_count===d.operations.length&&d.replacement_count===d.operations.reduce((n,o)=>n+o.count,0));
  for(let i=0;i<d.operations.length;i++){const o=d.operations[i];ck("source inverse input "+path+":"+i,H(x).sha256===o.input_sha256&&eq(positions(x,o.from),o.positions_in_input)&&o.positions_in_input.length===o.count);x=x.split(o.from).join(o.to);ck("source forward output "+path+":"+i,H(x).sha256===o.output_sha256);}
  ck("exact derived source "+path,x===f[path]&&H(x).sha256===d.source_sha256&&H(x).bytes===d.source_bytes);
  for(let i=d.operations.length-1;i>=0;i--){const o=d.operations[i];for(const pos of [...o.positions_in_output].reverse()){ck("source inverse slice "+path+":"+i+":"+pos,x.slice(pos,pos+o.to.length)===o.to);x=x.slice(0,pos)+o.from+x.slice(pos+o.to.length);}ck("source inverse restored input "+path+":"+i,H(x).sha256===o.input_sha256);}
  ck("source full inverse "+path,x===base[path]);operations+=d.operation_count;replacements+=d.replacement_count;
 }
 const oldMap=new Map(oldInputs.protected_files.map(x=>[x.path,x])),newMap=new Map(inputs.protected_files.map(x=>[x.path,x]));
 ck("old2807 and new2849 unique counts",oldMap.size===oldInputs.protected_files.length&&oldMap.size===2807&&newMap.size===2849&&newMap.size===inputs.protected_files.length);
 for(const[path,o]of oldMap){const n=newMap.get(path);ck("unchanged original input "+path,same(o,n));}
 ck("exact42 new protection entries",P.extras.length===42&&P.extras.every(x=>!oldMap.has(x.path)));
 for(const x of P.extras){ck("new pinned input "+x.path,same(newMap.get(x.path),{path:x.path,sha256:x.sha256,bytes:x.bytes}));ck("owned canonical new path "+x.path,x.path.startsWith(V.cfg.root+"/")&&!x.path.split("/").includes("..")&&!x.path.includes("\\")&&/^[0-9a-f]{64}$/.test(x.sha256)&&Number.isInteger(x.bytes)&&x.bytes>=0);}
 ck("original destinations unchanged",same(r.destinations.slice(0,oldReq.destinations.length),oldReq.destinations));
 for(const[key,value]of Object.entries(oldReq.contents))ck("unchanged old locator "+key,same(r.contents[key],value));
 ck("exact original artifacts and runtime",same(r.artifacts,oldReq.artifacts)&&same(r.runtime,oldReq.runtime));
 ck("exact2849/1600 restoration",r.required_paths===2849&&r.destinations.length===2849&&r.distinct_payloads===1600&&Object.keys(r.contents).length===1600);
 for(const row of r.destinations){const p=newMap.get(row.path),c=r.contents[row.content_key];ck("complete restoration destination "+row.path,p?.sha256===row.sha256&&p?.bytes===row.bytes&&row.content_key===row.sha256&&c?.sha256===row.sha256&&c?.bytes===row.bytes);}
 for(const[key,c]of Object.entries(r.contents)){ck("all payload integer bounds "+key,c.sha256===key&&Number.isInteger(c.bytes)&&c.bytes>=0);if(c.kind==="git_blob")ck("Git payload request scope "+key,c.repository==="taco-jpg/p196-algorithm"&&/^[0-9a-f]{40}$/.test(c.blob));}
 ck("byte total counters exact",r.required_bytes===r.destinations.reduce((n,x)=>n+x.bytes,0)&&r.unique_bytes===Object.values(r.contents).reduce((n,x)=>n+x.bytes,0));
 const inv=JSON.parse(f["compile_source/harness/import_inventory.json"]),oldInv=JSON.parse(base["compile_source/harness/import_inventory.json"]),sourceInv=JSON.parse(V.sourceFiles["import_inventory.json"]);
 ck("90 import rows unchanged",same(inv.modules,oldInv.modules)&&inv.modules.length===90&&same(inv.direct_imports,oldInv.direct_imports)&&same(inv.direct_p196_imports,oldInv.direct_p196_imports));
 ck("source inventory90 exact",sourceInv.modules.length===90&&inv.accepted_dependency_modules===90&&inv.prospective_total_module_closure===91);
 for(const row of inv.modules){const original=sourceInv.modules.find(x=>x.module===row.module);ck("source inventory accepted pair "+row.module,original?.source_sha256===row.source_sha256&&original?.object_sha256===row.object_sha256&&same(original?.direct_p196_imports,row.direct_p196_imports));for(const kind of ["source","object"]){const x=newMap.get(V.cfg.root+"/"+row[kind]);ck("accepted imported "+kind+" "+row.module,x?.sha256===row[kind+"_sha256"]&&x?.bytes===row[kind+"_bytes"]);}}
 const target=V.cfg.root+"/anchored_successor_normalization/native/lean/"+V.cfg.module.replaceAll(".","/")+".lean";
 ck("fresh target neither source nor object supplied",!newMap.has(target)&&!newMap.has(target.slice(0,-5)+".olean")&&r.new_target_object_in_inputs===false&&r.new_target_source_in_inputs===false);
 const prior=V.failureReceipt,m=V.failureManifest,expectedOld=Object.fromEntries(oldMap);for(const key of Object.keys(expectedOld))expectedOld[key]=expectedOld[key].sha256;expectedOld[target]=oldSHA;
 for(const[k,x]of [["schema","p196-owned-new-module-local-compile-v2"],["status","COMPILER_ERROR"],["returncode",1],["module",V.cfg.module],["source_sha256",oldSHA],["harness_sha256",H(base["compile_source/harness/compile_new_module.py"]).sha256],["compiler_sha256",plan.runtime.compiler_sha256],["timeout_seconds",60],["virtual_memory_limit_bytes",8589934592],["official_replay",false],["old_import_build",false],["compiler_log_sha256","6cf5bd896920d9b8f812cfdb29b92c15ab7a910a43999d2c8ec855d46b051517"],["protected_inputs_unchanged",true]])ck("exact prior failure "+k,take(prior,k,"prior_receipt")===x);
 ck("original2808 maps equal and unchanged",Object.keys(expectedOld).length===2808&&same(take(prior,"protected_inputs_before","prior_receipt"),expectedOld)&&same(take(prior,"protected_inputs_after","prior_receipt"),expectedOld));
 ck("prior receipt contains no target object",!("object_sha256" in prior)&&!("object_bytes" in prior));
 for(const[k,x]of [["schema","p196-profile-compact-native-witness-original-first-compile-custody-v1"],["status","ORIGINAL_RAW_CUSTODY_ONLY_NOT_PROOF_ACCEPTANCE"],["source_commit","c86ac5e2ae59c251577b719d028f08e7eb75089a"],["run_id",51866189308],["job_id",160352373152],["run_attempt",1],["original_intake_closed",true],["original_bodies_never_reserialized",true],["additional_compiler_calls",0],["additional_checker_calls",0],["additional_proof_calls",0]])ck("original custody "+k,take(m,k,"failure_manifest")===x);
 const bodies=take(m,"exact_original_bodies","failure_manifest"),preserved=plan.preserved_failed_compile_files;
 ck("19 bodies23 fixed preservation aliases",bodies.length===19&&preserved.length===23&&new Set(preserved.map(x=>x.role)).size===23);
 for(const row of bodies){const x=preserved.find(x=>x.role===row.role);ck("exact failed body descriptor "+row.role,x?.sha256===row.sha256&&x?.bytes===row.bytes&&x?.git_blob===row.git_blob&&x?.path==="prior_failed_compile/"+row.repository_path.split("/original_first_compile_failure_51866189308/")[1]);}
 for(const x of preserved){const a=aliases.find(z=>z.path===x.path);ck("preserved original Git identity "+x.role,a?.git_blob===x.git_blob&&a?.sha256===x.sha256&&a?.bytes===x.bytes);const expected=V.cfg.root+"/"+(x.role==="canonical_original_runtime_READY"?"profile_compact_native_witness/first_compile/hosted_runtime/NATIVE_RUNTIME_READY.json":"profile_compact_native_witness/compile_repair_0001/"+x.path);ck("preserved fixed destination "+x.role,x.workspace_path===expected&&newMap.get(expected)?.sha256===x.sha256);}
 ck("fresh runtime disjoint from every restored path",r.new_runtime_destination==="profile_compact_native_witness/compile_repair_0001/hosted_runtime"&&!r.destinations.some(x=>x.path.startsWith(V.cfg.root+"/"+r.new_runtime_destination+"/")));
 const delta=JSON.parse(V.sourceDerivationRaw);
 for(const[k,x]of [["schema","p196-compact-native-witness-word-qualification-repair-v1"],["parent_source_sha256",oldSHA],["parent_source_bytes",4111],["source_sha256",newSHA],["source_bytes",4137],["operation_count",1],["replacement_count",1],["forward_exact",true],["inverse_exact",true],["proof_statement_and_body_otherwise_byte_identical",true],["compiler_calls",0],["proof_calls",0]])ck("exact one-source delta "+k,take(delta,k,"source_derivation")===x);
 ck("source delta literal",same(take(delta,"operations","source_derivation"),[{from:"(∀ w : Word,",to:"(∀ w : Agent107.FoldedTransducer.Word,",count:1}]));
 const named=[
 ["workflow_sha256","workflow.yml.draft"],["parent_source_inventory_sha256","history/parent_source_inventory.json"],["source_sha256","compile_source/ProfileCompactNativeWitness.lean.txt"],
 ["harness_sha256","compile_source/harness/compile_new_module.py"],["execution_inputs_sha256","compile_source/harness/execution_inputs.json"],["inventory_sha256","compile_source/harness/import_inventory.json"],["endpoint_plan_sha256","compile_source/harness/endpoint_plan.json"],["compile_contract_sha256","compile_source/first_compile_contract.json"],
 ["dependency_guard_sha256","require_actual_dependencies.py"],["dependency_binding_sha256","dependency_binding.json"],["acceptance_contracts_sha256","acceptance_contracts.json"],["requirements_sha256","requirements.json"],["restorer_sha256","restore_inputs.py"],["installer_sha256","install_new_source.py"]
 ];
 for(const[key,path]of named)ck("named plan digest "+key,plan[key]===H(f[path]).sha256);
 ck("coordinator exact plan literal",f["run_first_compile.py"].includes("PLAN_SHA = '"+H(f["plan.json"]).sha256+"'"));
 ck("restorer exact requirements literal",f["restore_inputs.py"].includes("REQUIREMENTS_SHA = '"+H(f["requirements.json"]).sha256+"'"));
 ck("harness exact input pin",f["compile_source/harness/compile_new_module.py"].includes('if sha(extra_path)!="'+H(f["compile_source/harness/execution_inputs.json"]).sha256+'"'));
 ck("installer contract and new source pins",f["install_new_source.py"].includes(H(f["compile_source/first_compile_contract.json"]).sha256)&&f["install_new_source.py"].includes(newSHA)&&f["install_new_source.py"].includes(V.review.sha256)&&f["install_new_source.py"].includes(V.sourceCommit));
 const g=f["require_actual_dependencies.py"],oldGuard=base["require_actual_dependencies.py"];
 for(const[key,sha]of [["BOUNDARY_SHA",H(V.sourceFiles["endpoint_plan.json"]).sha256],["IMPORT_PINS_SHA",H(V.sourceFiles["import_inventory.json"]).sha256],["SOURCE_REVIEW_SHA",V.review.sha256]])ck("guard literal "+key,g.includes(key+" = '"+sha+"'"));
 for(const[key,path]of [["INVENTORY_SHA","history/accepted_compact_compile/import_inventory.json"],["BASE_REQUIREMENTS_SHA","history/accepted_compact_official/requirements.json"]]){const a=aliases.find(x=>x.path===path);ck("retained original guard file "+key,!!a&&g.includes(key+" = '"+a.sha256+"'"));}
 for(const[key,path]of [["DOWNLOADER_SHA","helpers/download_bootstrap_artifacts.py"],["RUNTIME_RESTORER_SHA","helpers/restore_runtime_portable.py"]]){const a=aliases.find(x=>x.path===path);ck("unchanged restorer helper "+key,!!a&&f["restore_inputs.py"].includes(key+" = '"+a.sha256+"'"));}
 ck("both source-size runtime gates4137",f["run_first_compile.py"].split("plan['source_sha256'], 4137)").length===3&&!f["run_first_compile.py"].includes("plan['source_sha256'], 4111)"));
 ck("source header sizes4137",inv.source_bytes===4137&&inputs.source_bytes===4137&&JSON.parse(f["compile_source/harness/endpoint_plan.json"]).source_bytes===4137&&JSON.parse(f["compile_source/first_compile_contract.json"]).source_bytes===4137&&plan.source_bytes===4137);
 for(const row of plan.compile_source_files){const raw=row.path==="independent_source_API_review.json"?V.reviewRaw:f["compile_source/"+row.path];ck("current compile source descriptor "+row.path,H(raw).sha256===row.sha256&&H(raw).bytes===row.bytes);}
 ck("current seven source files",plan.compile_source_files.length===7&&new Set(plan.compile_source_files.map(x=>x.path)).size===7);
 ck("first changed-source limits",plan.hosted_target_compile_limit===1&&plan.changed_source_compile_limit===1&&plan.first_timeout_seconds===60&&plan.address_space_limit_bytes===8589934592&&plan.lean_threads===1&&plan.stack_kib===262144&&plan.official_replays===0);
 ck("fresh command exact",same(plan.compiler_command,["python3","-B","profile_compact_native_witness/compile_repair_0001/harness/compile_new_module.py",V.cfg.module,"--group","ProfileCompactNativeWitness","--seconds","60","--stack-kib","262144"]));
 ck("fresh event and workflow",plan.branch==="research/41ada-profile-compact-native-witness-compile-repair1"&&plan.workflow_path===".github/workflows/research-41ada-profile-compact-native-witness-compile-repair1.yml"&&f["workflow.yml.draft"].includes("branches: ["+plan.branch+"]")&&f["workflow.yml.draft"].includes(plan.package));
 ck("repaired source pending fields",plan.actual_compile_receipt===null&&plan.actual_object===null&&plan.actual_compiled_only_report===null&&plan.first_compile_run_id===null&&plan.first_compile_job_id===null&&plan.first_compile_source_commit===null&&plan.first_compile_artifact_id===null&&plan.independent_hosted_review_sha256===null);
 const functions=(s)=>{const lines=s.split("\n"),out={};for(let i=0;i<lines.length;i++){const m=/^( *)(def|class) ([A-Za-z0-9_]+)/.exec(lines[i]);if(!m)continue;let e=i+1;while(e<lines.length){if(lines[e].trim()&&!lines[e].trim().startsWith("#")){const n=/^( *)(def|class|if __name__)/.exec(lines[e]);if(n&&n[1].length<=m[1].length)break;}e++;}out[m[1].length+":"+m[2]+":"+m[3]]=lines.slice(i,e).join("\n");}return out;};
 const unchanged=[];
 for(const[path]of Object.entries(P.derivations)){if(!path.endsWith(".py"))continue;const before=functions(base[path]),after=functions(f[path]);for(const[name,body]of Object.entries(before))if(after[name]===body)unchanged.push({path,name,...H(body)});}
 const adapterStart="def accepted_primary_view(",adapterEnd="def require_dependencies(";
 const oldAdapter=oldGuard.slice(oldGuard.indexOf(adapterStart),oldGuard.indexOf(adapterEnd)).trim();
 const currentAdapter=g.slice(g.indexOf(adapterStart),g.indexOf("def original_failed_compile_protections(")).trim();
 ck("accepted Image Compact adapter exactly unchanged",currentAdapter===oldAdapter);
 ck("old parent proof-body validation unchanged",g.slice(g.indexOf("    pairs, protected = {}, {}"),g.indexOf("    original_rows ="))===oldGuard.slice(oldGuard.indexOf("    pairs, protected = {}, {}"),oldGuard.indexOf("    original_rows =")));
 ck("new failure metadata helper included once",g.split("def original_failed_compile_protections(").length===2&&g.includes("add_protected(protected, original_failed_compile_protections(package, plan))"));
 ck("dispatcher reviewed changed-source mode",f["run_first_compile.py"].includes("dispatch['mode'] == 'FIRST_CHANGED_SOURCE_COMPILE_ONLY'")&&plan.dispatch_schema==="p196-profile-compact-native-witness-hosted-compile-repair-dispatch-v1"&&plan.required_review_status==="PASS_PROFILE_COMPACT_NATIVE_WITNESS_HOSTED_COMPILE_REPAIR_PACKET");
 return {schema:"p196-native-witness-word-repair-operations-metadata-checks-v1",status:"PASS_SOURCE_ONLY_METADATA",checks,check_count:checks.length,JSON_reads:reads,JSON_read_count:reads.length,
  exact_operations:operations,exact_substitutions:replacements,unchanged_function_or_class_blocks:unchanged,unchanged_block_count:unchanged.length,
  accepted_imports:90,target_closure:91,retained_original_paths:2807,new_paths:42,protected_paths:2849,payloads:1600,original_failed_protection_keys:2808,
  original_target_compile_status:"COMPILER_ERROR",new_target_compile_status:null,subject_calls:0,Python_calls:0,AST_calls:0,runtime_calls:0,compiler_calls:0,checker_calls:0,proof_calls:0,original_job_log_calls:0,archive_calls:0};
}
