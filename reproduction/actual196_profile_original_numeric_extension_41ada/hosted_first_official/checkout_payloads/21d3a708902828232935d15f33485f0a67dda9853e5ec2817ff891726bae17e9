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

function deriveNativeWitnessCompileRepair(V) {
 const H=sha256Text,J=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x));
 const cfg=V.cfg,base=V.originalFiles,oldPlan=JSON.parse(base["plan.json"]),oldInputs=JSON.parse(base["compile_source/harness/execution_inputs.json"]),oldReq=JSON.parse(base["requirements.json"]);
 if(!V.review||!V.review.git_blob||!V.review.sha256||!V.reviewRaw)throw Error("Actual repaired source/API review required");
 if(H(V.reviewRaw).sha256!==V.review.sha256)throw Error("Source review raw mismatch");
 const review=JSON.parse(V.reviewRaw);
 if(review.status!=="PASS_PROFILE_COMPACT_NATIVE_WITNESS_REPAIRED_SOURCE_API"||review.source_sha256!==H(V.newSource).sha256||review.source_bytes!==4137)throw Error("Actual repaired source review contract");
 const files={},derivations={},oldD="profile_compact_native_witness/first_compile",newD="profile_compact_native_witness/compile_repair_0001";
 const oldStage="p196_profile_compact_native_witness_first_compile_staging",newStage="p196_profile_compact_native_witness_compile_repair_0001_staging";
 const newPrefix="reproduction/actual196_profile_compact_native_witness_41ada/hosted_compile_repair_0001";
 const oldPrefix="reproduction/actual196_profile_compact_native_witness_41ada/hosted_first_compile";
 const newBranch="research/41ada-profile-compact-native-witness-compile-repair1",oldBranch=oldPlan.branch;
 const positions=(s,n)=>{const a=[];for(let i=s.indexOf(n);i>=0;i=s.indexOf(n,i+n.length))a.push(i);return a;};
 function edit(path){
  const original=base[path];if(typeof original!=="string")throw Error("Missing parent "+path);
  let value=original;const ops=[];
  return {replace(from,to,count){if(from===to)throw Error("Empty change "+path);const ps=positions(value,from);if(ps.length!==count)throw Error(path+" expected "+count+" occurrences, got "+ps.length+": "+from.slice(0,80));const before=value;value=value.split(from).join(to);ops.push({from,to,count,positions_in_input:ps,positions_in_output:ps.map((p,i)=>p+i*(to.length-from.length)),input_sha256:H(before).sha256,output_sha256:H(value).sha256});},
   finish(){let inverse=value;for(const o of [...ops].reverse()){if(H(inverse).sha256!==o.output_sha256)throw Error("Inverse output "+path);for(const p of [...o.positions_in_output].reverse()){if(inverse.slice(p,p+o.to.length)!==o.to)throw Error("Inverse slice "+path);inverse=inverse.slice(0,p)+o.from+inverse.slice(p+o.to.length);}if(H(inverse).sha256!==o.input_sha256)throw Error("Inverse input "+path);}if(inverse!==original)throw Error("Full inverse "+path);files[path]=value;derivations[path]={schema:"p196-native-witness-compile-repair-exact-source-derivation-v1",path,parent_sha256:H(original).sha256,source_sha256:H(value).sha256,source_bytes:H(value).bytes,operations:ops,operation_count:ops.length,replacement_count:ops.reduce((n,o)=>n+o.count,0),forward_exact:true,inverse_exact:true,subject_calls:0};return value;}};
 }
 const bindings=JSON.parse(base["dependency_binding.json"]);bindings.source_sha256=H(V.newSource).sha256;files["dependency_binding.json"]=J(bindings);
 const contracts=JSON.parse(base["acceptance_contracts.json"]);
 contracts.source_boundary_commit=contracts.mathematical_source_commit=V.sourceCommit;
 contracts.source_sha256=H(V.newSource).sha256;
 contracts.source_API_review={...V.review,status:review.status};delete contracts.source_API_review.path;delete contracts.source_API_review.readback_commit;
 files["acceptance_contracts.json"]=J(contracts);
 const inv=JSON.parse(base["compile_source/harness/import_inventory.json"]);inv.source_sha256=H(V.newSource).sha256;inv.source_bytes=4137;files["compile_source/harness/import_inventory.json"]=J(inv);
 const ep=JSON.parse(base["compile_source/harness/endpoint_plan.json"]);ep.source_sha256=H(V.newSource).sha256;ep.source_bytes=4137;files["compile_source/harness/endpoint_plan.json"]=J(ep);
 const priorFiles=V.failureManifest.exact_original_bodies.map(x=>({role:x.role,path:"prior_failed_compile/"+x.repository_path.split("/original_first_compile_failure_51866189308/")[1],git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes}));
 priorFiles.push({role:"custody_manifest",path:"prior_failed_compile/manifest.json",...V.failureManifestDescriptor});
 priorFiles.push({role:"original_execution_inputs",path:"prior_failed_compile/original_execution_inputs.json",...V.originalInputsDescriptor});
 priorFiles.push({role:"source_derivation",path:"prior_failed_compile/source_derivation.json",...V.sourceDerivationDescriptor});
 const ready=priorFiles.find(x=>x.role==="native_runtime_ready");
 priorFiles.push({...ready,role:"canonical_original_runtime_READY"});
 for(const x of priorFiles)x.workspace_path=cfg.root+"/"+(x.role==="canonical_original_runtime_READY"?oldD+"/hosted_runtime/NATIVE_RUNTIME_READY.json":newD+"/"+x.path);
 if(priorFiles.length!==23)throw Error("Prior fixed evidence count");
 const extras=[];
 for(const[group,records]of Object.entries(bindings.groups))for(const[key,r]of Object.entries(records)){
  const d=V.originalRows.find(x=>x.path===r.path);if(!d||d.sha256!==r.sha256||d.bytes!==r.bytes)throw Error("Actual parent alias "+r.path);
  const suffix=["primary","official","invocation","compile","independent_review"].includes(key)?".json":key==="audit_query"?".lean.txt":".log";
  extras.push({path:cfg.root+"/"+newD+"/actual_dependency_evidence/"+group+"/"+key+suffix,sha256:r.sha256,bytes:r.bytes,git_blob:d.git_blob});
 }
 extras.push({path:cfg.root+"/"+newD+"/source_api_review.json",sha256:V.review.sha256,bytes:V.review.bytes,git_blob:V.review.git_blob});
 for(const x of priorFiles)extras.push({path:x.workspace_path,sha256:x.sha256,bytes:x.bytes,git_blob:x.git_blob});
 if(extras.length!==42)throw Error("Exactly42 additional original-evidence and review paths");
 const pins=clone(oldInputs.protected_files),known=new Set(pins.map(x=>x.path));
 for(const x of extras){if(known.has(x.path))throw Error("Additional path collision "+x.path);known.add(x.path);pins.push({path:x.path,sha256:x.sha256,bytes:x.bytes});}
 const inputs=clone(oldInputs);inputs.source_sha256=H(V.newSource).sha256;inputs.source_bytes=4137;inputs.import_inventory_sha256=H(files["compile_source/harness/import_inventory.json"]).sha256;inputs.protected_files=pins;
 inputs.original_first_compile_input_paths=2807;inputs.preserved_failed_compile_evidence_copies=23;inputs.current_additional_protection_paths=42;inputs.changed_source_compile_executed=false;
 files["compile_source/harness/execution_inputs.json"]=J(inputs);
 const req=clone(oldReq);
 req.source_preparation_commit=V.sourceCommit;req.execution_inputs_sha256=H(files["compile_source/harness/execution_inputs.json"]).sha256;req.new_runtime_destination=newD+"/hosted_runtime";
 for(const x of extras){
  req.destinations.push({path:x.path,sha256:x.sha256,bytes:x.bytes,content_key:x.sha256});
  if(req.contents[x.sha256]){if(req.contents[x.sha256].bytes!==x.bytes)throw Error("Existing payload size");}
  else req.contents[x.sha256]={kind:"git_blob",repository:"taco-jpg/p196-algorithm",blob:x.git_blob,sha256:x.sha256,bytes:x.bytes};
 }
 req.required_paths=req.destinations.length;req.distinct_payloads=Object.keys(req.contents).length;
 req.required_bytes=req.destinations.reduce((n,x)=>n+x.bytes,0);req.unique_bytes=Object.values(req.contents).reduce((n,x)=>n+x.bytes,0);
 req.original_parent_requirements_sha256=H(base["requirements.json"]).sha256;
 req.original_parent_required_paths=2807;req.original_parent_distinct_payloads=1582;
 req.original_first_compile_destinations_and_locators_unchanged=true;req.current_source_review_paths=1;req.current_parent_evidence_paths=18;req.preserved_failed_compile_evidence_paths=23;
 req.original_failed_runtime_READY_retained_at=cfg.root+"/"+oldD+"/hosted_runtime/NATIVE_RUNTIME_READY.json";
 files["requirements.json"]=J(req);
 if(req.required_paths!==2849||pins.length!==2849)throw Error("Repair exact protection2849");
 const h=edit("compile_source/harness/compile_new_module.py");
 h.replace(oldD,newD,2);h.replace(oldStage,newStage,1);h.replace(oldPlan.execution_inputs_sha256,H(files["compile_source/harness/execution_inputs.json"]).sha256,1);h.finish();
 const contract=JSON.parse(base["compile_source/first_compile_contract.json"]);
 contract.source_boundary_commit=V.sourceCommit;contract.source_review_commit=V.review.commit;contract.source_review_sha256=V.review.sha256;
 contract.source_sha256=H(V.newSource).sha256;contract.source_bytes=4137;contract.harness_sha256=H(files["compile_source/harness/compile_new_module.py"]).sha256;
 contract.execution_inputs_sha256=H(files["compile_source/harness/execution_inputs.json"]).sha256;contract.inventory_sha256=H(files["compile_source/harness/import_inventory.json"]).sha256;contract.endpoint_plan_sha256=H(files["compile_source/harness/endpoint_plan.json"]).sha256;
 contract.protected_paths=2849;contract.command=contract.command.map(x=>typeof x==="string"?x.replace(oldD,newD):x);
 contract.original_failed_compile={source_commit:"c86ac5e2ae59c251577b719d028f08e7eb75089a",run_id:51866189308,job_id:160352373152,receipt_sha256:V.failureReceiptDescriptor.sha256,status:"COMPILER_ERROR",original_protected_paths:2808,old_source_sha256:"15cca6f24d7ae5316a67ff2dc48471ba70b381642c5c321cd61069e0d1611428"};
 contract.original_first_compile_input_paths=2807;contract.additional_preserved_and_current_paths=42;contract.changed_source_compile_limit=1;contract.source_repair_sha256=V.sourceDerivationDescriptor.sha256;
 files["compile_source/first_compile_contract.json"]=J(contract);
 files["compile_source/ProfileCompactNativeWitness.lean.txt"]=V.newSource;
 const install=edit("install_new_source.py");
 install.replace(oldD,newD,1);install.replace(oldPlan.compile_contract_sha256,H(files["compile_source/first_compile_contract.json"]).sha256,1);
 install.replace(oldPlan.compile_preparation_commit,V.sourceCommit,1);install.replace(oldPlan.source_api_review_sha256,V.review.sha256,1);install.replace("contract['protected_paths']==2807","contract['protected_paths']==2849",1);install.replace(oldPlan.source_sha256,H(V.newSource).sha256,1);install.finish();
 const g=edit("require_actual_dependencies.py");
 g.replace("BOUNDARY_SHA = 'ad3cb0ed6dd9f8575c882a9e65a554c0a418450737484705879d7297a3b4892d'","BOUNDARY_SHA = '"+H(V.sourceFiles["endpoint_plan.json"]).sha256+"'",1);
 g.replace("IMPORT_PINS_SHA = '55b313ab718c0bb6210b4c0d99b706ce4af6d9c7e88fc2b7e526db67d9477fba'","IMPORT_PINS_SHA = '"+H(V.sourceFiles["import_inventory.json"]).sha256+"'",1);
 g.replace(oldPlan.source_api_review_sha256,V.review.sha256,1);
 g.replace("== 4111","== 4137",2);g.replace("PASS_PROFILE_COMPACT_NATIVE_WITNESS_SOURCE_API","PASS_PROFILE_COMPACT_NATIVE_WITNESS_REPAIRED_SOURCE_API",1);
 g.replace(oldPlan.compile_preparation_commit,V.sourceCommit,1);g.replace("plan['protected_paths'] == 2807","plan['protected_paths'] == 2849",1);
 g.replace(oldD,newD,2);
 const anchor="    need(canonical(actual) == canonical(protected),\n         'Exact original accepted and actual-binding protection union')";
 g.replace(anchor,"    add_protected(protected, original_failed_compile_protections(package, plan))\n"+anchor,1);
 g.replace("def require_dependencies(package, plan):",V.failureGuardTemplate.split("__SOURCE_DERIVATION_SHA__").join(V.sourceDerivationDescriptor.sha256)+"def require_dependencies(package, plan):",1);
 g.finish();
 const r=edit("restore_inputs.py");r.replace(oldD,newD,2);r.replace(oldPlan.requirements_sha256,H(files["requirements.json"]).sha256,1);r.replace("int('2807')","int('2849')",2);r.replace("int('1582')","int('"+req.distinct_payloads+"')",1);r.finish();
 const printer=edit("print_retained_diagnostics.py");printer.replace(oldPrefix,newPrefix,1);printer.replace(oldD,newD,1);printer.replace(oldStage,newStage,1);printer.finish();
 const wf=edit("workflow.yml.draft");
 wf.replace("First ProfileCompactNativeWitness compile from exact accepted imports","Changed-source ProfileCompactNativeWitness compile after preserved type-name failure",1);
 wf.replace(oldBranch,newBranch,1);
 wf.replace(oldPrefix,newPrefix,1);
 wf.replace("reproduction/actual196_profile_compact_native_witness_41ada/source_preparation",V.sourcePrefix,2);
 wf.replace("research-41ada-profile-compact-native-witness-first-compile","research-41ada-profile-compact-native-witness-compile-repair1",2);
 wf.replace("p196-profile-compact-native-witness-first-compile-","p196-profile-compact-native-witness-compile-repair1-",1);
 wf.replace(oldD,newD,12);wf.replace(oldStage,newStage,1);wf.finish();
 const parentInventory={schema:"p196-native-witness-reviewed-repaired-source-inventory-v1",commit:V.sourceCommit,prefix:V.sourcePrefix,files:V.sourceRows.map(x=>({path:x.path,git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes})),subject_calls:0};
 files["history/parent_source_inventory.json"]=J(parentInventory);
 const plan=clone(oldPlan);
 plan.status="BOUND_REPAIRED_SOURCE_PRIOR_ERROR_FIRST_COMPILE_PENDING_ACTIVATION";
 plan.branch=newBranch;plan.workflow_path=".github/workflows/research-41ada-profile-compact-native-witness-compile-repair1.yml";plan.workflow_sha256=H(files["workflow.yml.draft"]).sha256;
 plan.package=newPrefix;plan.parent_source_prefix=V.sourcePrefix;plan.compile_preparation_commit=V.sourceCommit;plan.parent_source_inventory_sha256=H(files["history/parent_source_inventory.json"]).sha256;plan.parent_source_files=V.sourceRows.length;
 plan.source_sha256=H(V.newSource).sha256;plan.source_bytes=4137;plan.source_api_review_sha256=plan.source_preparation_review_sha256=V.review.sha256;
 plan.harness_sha256=H(files["compile_source/harness/compile_new_module.py"]).sha256;
 plan.execution_inputs_sha256=H(files["compile_source/harness/execution_inputs.json"]).sha256;plan.inventory_sha256=H(files["compile_source/harness/import_inventory.json"]).sha256;plan.endpoint_plan_sha256=H(files["compile_source/harness/endpoint_plan.json"]).sha256;
 plan.compile_contract_sha256=H(files["compile_source/first_compile_contract.json"]).sha256;plan.dependency_guard_sha256=H(files["require_actual_dependencies.py"]).sha256;plan.dependency_binding_sha256=H(files["dependency_binding.json"]).sha256;plan.acceptance_contracts_sha256=H(files["acceptance_contracts.json"]).sha256;
 plan.requirements_sha256=H(files["requirements.json"]).sha256;plan.restorer_sha256=H(files["restore_inputs.py"]).sha256;plan.installer_sha256=H(files["install_new_source.py"]).sha256;
 plan.compile_source_files=oldPlan.compile_source_files.map(x=>x.path==="independent_source_API_review.json"?{path:x.path,sha256:V.review.sha256,bytes:V.review.bytes}:{path:x.path,...H(files["compile_source/"+x.path])});
 plan.protected_paths=2849;plan.distinct_payloads=req.distinct_payloads;plan.prospective_compile_protection_entries=2850;
 plan.compiler_command=contract.command;plan.required_review_status="PASS_PROFILE_COMPACT_NATIVE_WITNESS_HOSTED_COMPILE_REPAIR_PACKET";
 plan.dispatch_schema="p196-profile-compact-native-witness-hosted-compile-repair-dispatch-v1";
 plan.stdout_diagnostic.sha256=H(files["print_retained_diagnostics.py"]).sha256;
 plan.mathematical_source_commit=V.sourceCommit;plan.mathematical_source_review_commit=V.review.commit;plan.reused_operational_source_commit="cdb9b41db94c37056b0d561753e381f8407c8b59";
 plan.source_preparation_review_role="INDEPENDENT_REPAIRED_SOURCE_API_REVIEW; historical Root source review is retained separately";
 plan.original_failed_compile=contract.original_failed_compile;plan.original_first_compile_input_paths=2807;plan.preserved_failed_compile_files=priorFiles;
 plan.original_failed_source_snapshot_preserved=true;plan.original_failed_runtime_READY_retained=true;
 plan.original_failed_compile_repeated=false;plan.changed_source_compile_limit=1;plan.original_artifact_reacquisition=false;
 files["plan.json"]=J(plan);
 const co=edit("run_first_compile.py");
 co.replace(oldD,newD,2);co.replace(oldStage,newStage,1);co.replace(H(base["plan.json"]).sha256,H(files["plan.json"]).sha256,1);
 co.replace("PROTECTED_COUNT = int('2807')","PROTECTED_COUNT = int('2849')",1);
 co.replace("dispatch['mode'] == 'FIRST_NEW_TARGET_COMPILE_ONLY'","dispatch['mode'] == 'FIRST_CHANGED_SOURCE_COMPILE_ONLY'",1);
 co.replace("len(parent_inventory['files']) == 20","len(parent_inventory['files']) == 56",1);
 co.replace("'Original twenty reviewed source-preparation files'","'Exactly56 repaired source-preparation identities with original failure history'",1);
 co.replace("plan['source_sha256'], 4111)","plan['source_sha256'], 4137)",2);
 co.replace("plan['status'] == 'BOUND_ACTUAL_PARENTS_FIRST_COMPILE_PENDING_ACTIVATION'","plan['status'] == 'BOUND_REPAIRED_SOURCE_PRIOR_ERROR_FIRST_COMPILE_PENDING_ACTIVATION'",1);
 co.replace("checked(package / 'history/root_source_api_review.json', plan['source_preparation_review_sha256'])","checked(package / 'history/repaired_source_api_review.json', plan['source_preparation_review_sha256'])",1);
 co.finish();
 for(const[path,d]of Object.entries(derivations))files["derivations/repair1__"+path.replaceAll("/","__")+".json"]=J(d);
 return {files,derivations,plan,contracts,bindings,inputs,requirements:req,extras,preserved_failure_files:priorFiles,parent_inventory:parentInventory,scope:{imports:90,closure:91,protected_paths:2849,distinct_payloads:req.distinct_payloads},subject_calls:0};
}
