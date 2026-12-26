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


function auditNativeWitnessOfficialSource(I) {
 const checks=[],ck=(n,b)=>{checks.push({name:n,pass:b===true});if(b!==true)throw Error(n);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), canonical=x=>JSON.stringify(x,Object.keys(x).sort());
 const raw=I.raws,scope=raw["source_scope.py.inc"],wrapper=raw["run_first_replay.py.template"];
 const parentScope=raw["history/accepted_parent/source_scope.py.inc"],parentWrapper=raw["history/accepted_parent/run_first_replay.py.template"];
 const prep=JSON.parse(raw["source_preparation.json"]),bind=JSON.parse(raw["official_binding.unbound.json"]);
 const contract=JSON.parse(raw["accepted_dependency_contracts.json"]),inputs=JSON.parse(raw["reference/original_compile_execution_inputs.json"]);
 const inv=JSON.parse(raw["reference/import_inventory.json"]),sourceInv=JSON.parse(raw["reference/original_source_import_inventory.json"]);
 const ep=JSON.parse(raw["reference/endpoint_plan.json"]),firstPlan=JSON.parse(raw["reference/first_compile_plan.json"]);
 const requirements=JSON.parse(raw["reference/original_compile_requirements.json"]),peer=JSON.parse(raw["reference/first_compile_operations_review.json"]);
 const sourceAPI=JSON.parse(raw["reference/source_API_review.json"]),priorPeer=JSON.parse(raw["history/accepted_parent_scope_review.json"]);
 const current=I.current_compile_rows,retained=JSON.parse(raw["retained_compile_packet.json"]);
 ck("reviewed repaired compile rows preserved",eq(retained.files,current)&&current.length===395);
 ck("same source boundary",prep.source_boundary_commit===bind.source_boundary_commit&&bind.source_boundary_commit==="d01cb3cc30b27664bd79c54db104a5d210cd3f5c");
 for(const [label,path,expected]of [
 ["scope","source_scope.py.inc",prep.scope_sha256],
 ["wrapper","run_first_replay.py.template",prep.template_sha256],
 ["helper","replay_owned_module.py",prep.helper_sha256],
 ["harness","reference/compile_new_module.py",prep.compile_harness_sha256],
 ["endpoint","reference/endpoint_plan.json",prep.endpoint_plan_sha256],
 ["inventory","reference/import_inventory.json",prep.inventory_sha256],
 ["inputs","reference/original_compile_execution_inputs.json",prep.execution_inputs_sha256],
 ["contracts","accepted_dependency_contracts.json",prep.acceptance_contracts_sha256]
 ])ck("named source pin "+label,sha256Text(raw[path]).sha256===expected);
 ck("source unchanged",sha256Text(raw["reference/ProfileCompactNativeWitness.lean.txt"]).sha256===prep.source_sha256&&prep.source_sha256==="23318a871c807bf6007641caea49080e5530e27bf5fe15ff00919de3ec5e24f1");
 ck("source size4137",sha256Text(raw["reference/ProfileCompactNativeWitness.lean.txt"]).bytes===4137&&bind.source_bytes===4137);
 ck("source API unchanged",sourceAPI.status==="PASS_PROFILE_COMPACT_NATIVE_WITNESS_REPAIRED_SOURCE_API"&&sourceAPI.source_sha256===prep.source_sha256&&sha256Text(raw["reference/source_API_review.json"]).sha256===prep.source_API_review_sha256);
 ck("accepted parent scope pins",priorPeer.status==="PASS_PROFILE_COMPACT_CLAUSE_CHARACTERIZATION_FIRST_OFFICIAL_SCOPE_TEMPLATE_SOURCE"&&priorPeer.scope_sha256===sha256Text(parentScope).sha256&&priorPeer.template_sha256===sha256Text(parentWrapper).sha256&&priorPeer.helper_sha256===prep.helper_sha256);
 ck("real firstcompile peer",peer.status==="PASS_PROFILE_COMPACT_NATIVE_WITNESS_HOSTED_COMPILE_REPAIR_PACKET"&&peer.compile_status==="PASS_PROFILE_COMPACT_NATIVE_WITNESS_REPAIRED_FIRST_COMPILE_SOURCE"&&peer.reviewed_commit===bind.source_boundary_commit&&peer.subject_calls===0);
 ck("peer current input boundary",peer.accepted_dependencies===90&&peer.target_closure===91&&peer.protected_paths===2849&&peer.distinct_payloads===1600&&peer.dependency_guard_sha256===sha256Text(raw["reference/require_actual_dependencies.py"]).sha256);
 const positions=(s,n)=>{const a=[];for(let j=s.indexOf(n);j>=0;j=s.indexOf(n,j+n.length))a.push(j);return a;};
 for(const [kind,path,parent,target]of [["scope","scope_derivation.json",parentScope,scope],["wrapper","wrapper_derivation.json",parentWrapper,wrapper]]){
   const d=JSON.parse(raw[path]);ck(kind+" parent hash",d.parent_sha256===sha256Text(parent).sha256);ck(kind+" target hash",d.target_sha256===sha256Text(target).sha256);
   ck(kind+" declared counts",d.operations.length===d.operation_count&&d.operations.reduce((n,o)=>n+o.count,0)===d.replacement_count);
   let x=parent;
   for(let i=0;i<d.operations.length;i++){const o=d.operations[i],ps=positions(x,o.from);ck(kind+" position "+i,eq(ps,o.positions_in_input)&&ps.length===o.count);ck(kind+" intermediate old "+i,sha256Text(x).sha256===o.input_sha256);x=x.split(o.from).join(o.to);ck(kind+" intermediate new "+i,sha256Text(x).sha256===o.output_sha256);}
   ck(kind+" forward exact",x===target);
   for(let i=d.operations.length-1;i>=0;i--){const o=d.operations[i];for(const p of [...o.positions_in_output].reverse()){ck(kind+" inverse slice "+i+":"+p,x.slice(p,p+o.to.length)===o.to);x=x.slice(0,p)+o.from+x.slice(p+o.to.length);}ck(kind+" inverse old "+i,sha256Text(x).sha256===o.input_sha256);}
   ck(kind+" inverse exact",x===parent);
 }
 const def=(s,n)=>{const i=s.indexOf("def "+n+"("),e=s.indexOf("\ndef ",i+1);return s.slice(i,e<0?s.length:e+1);};
 for(const h of prep.unchanged_helpers){ck("unchanged helper "+h.name,def(wrapper,h.name)===def(parentWrapper,h.name));ck("helper recorded hash "+h.name,sha256Text(def(wrapper,h.name)).sha256===h.sha256);}
 const adapter=raw["reference/require_actual_dependencies.py"].split("def accepted_primary_view(")[1].split("\ndef require_dependencies(")[0];
 ck("exact current primary schema adapter",scope.split("def accepted_primary_view(")[1].split("\ndef source_scope(")[0].trimEnd()===adapter.trimEnd());
 const legacy=s=>s.slice(s.indexOf("    inherited = dict(accepted['accepted_module_pins'])"),s.indexOf("    contracts_path = G /"));
 ck("all old79 ancestor guards unchanged",legacy(scope)===legacy(parentScope));
 ck("current helper6060 unchanged",prep.helper_sha256==="6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c");
 ck("single unbound plan sentinel",wrapper.split("__ACTUAL_PLAN_SHA__").length===2&&wrapper.includes("re.fullmatch(r'[0-9a-f]{64}', PLAN_SHA) is not None"));
 ck("strict source provider not invoked",bind.execution_authorized===false&&bind.compiler_calls===0&&bind.checker_calls===0&&bind.proof_calls===0);
 const nullKeys=Object.entries(bind).filter(([,v])=>v===null).map(([k])=>k);ck("all30 actual fields null",nullKeys.length===30);
 for(const k of ["actual_object","actual_compile_receipt","actual_compile_execution_source","actual_compile_run_id","actual_compile_job_id","actual_compile_artifact","actual_official_receipt","actual_official_run_id","actual_official_job_id","actual_official_artifact"])ck("actual null "+k,bind[k]===null);
 ck("one new sameobject replay audit",bind.future_official_calls===1&&bind.future_fresh_audit_count===1&&bind.source_recompile===false&&bind.accepted_import_replays===0);
 ck("limits unchanged",bind.per_step_seconds===1200&&bind.address_space_limit_bytes===8589934592&&wrapper.includes("rec['address_space_limit_bytes'] == 8*1024**3 and rec['timeout_per_step'] == 1200"));
 ck("runtime paths disjoint",bind.isolated_runtime_destination!==bind.original_runtime_destination&&bind.isolated_runtime_destination.endsWith("/hosted_official_runtime")&&bind.original_runtime_READY_path===bind.original_runtime_destination+"/NATIVE_RUNTIME_READY.json");
 ck("endpoint source scope",ep.module===bind.module&&ep.namespace===bind.namespace&&eq(ep.endpoints,bind.endpoints)&&ep.module_count===1&&ep.endpoint_count===1);
 ck("current exact90 inventory",inv.modules.length===90&&inv.accepted_dependency_modules===90&&inv.prospective_total_module_closure===91&&inv.module===bind.module);
 ck("source exact90 inventory",sourceInv.modules.length===90&&sourceInv.accepted_dependency_modules===90&&sourceInv.source_sha256===bind.source_sha256);
 ck("same direct parents",eq(inv.direct_imports,["P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileTransitionImage","P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator"])&&eq(ep.direct_imports,inv.direct_imports));
 ck("contracts unchanged from reviewed repaired compile",sha256Text(raw["accepted_dependency_contracts.json"]).sha256===firstPlan.acceptance_contracts_sha256);
 ck("actual parent contract status",contract.status==="BOUND_ACTUAL_IMAGE_COMPACT_ACCEPTANCE"&&contract.dependency_count===90&&contract.target_closure===91);
 const closures={},accessed=[];
 function take(obj,key,label){ck("present JSON field "+label+"."+key,Object.prototype.hasOwnProperty.call(obj,key));accessed.push(label+"."+key);return obj[key];}
 for(const group of ["image","compact"]){
   const c=contract.groups[group],rp="reference/actual_parent/"+group+"/primary.json",rv="reference/actual_parent/"+group+"/independent_review.json";
   const original=JSON.parse(raw[rp]),review=JSON.parse(raw[rv]);
   ck(group+" original hashes",sha256Text(raw[rp]).sha256===c.primary_sha256&&sha256Text(raw[rv]).sha256===c.independent_review_sha256);
   ck(group+" genuine schema",take(original,"schema",group)===c.primary_schema&&take(original,"status",group)===c.primary_status);
   const originalRow=take(original,"modules",group)[0],r={...original},row={...originalRow};
   if(group==="image") {
     ck("Image original acceptance",take(review,"status","image-review")==="PASS_PROFILE_TRANSITION_IMAGE_ORIGINAL_FULL_ACCEPTANCE");
     ck("Image original top level plan",take(original,"plan_sha256",group)===take(review,"official_plan_sha256","image-review"));
     ck("Image original top level wrapper",take(original,"wrapper_sha256",group)===take(review,"wrapper_sha256","image-review"));
   } else {
     ck("Compact original full status",take(originalRow,"status","compact-row")==="FULL_KERNEL_PASS"&&take(original,"full_kernel_acceptance",group)===true&&take(original,"source_recompile",group)===false);
     ck("Compact incomplete modules empty",eq(take(original,"incomplete_official_modules",group),[]));
     ck("Compact independent full acceptance",take(review,"status","compact-review")==="PASS_PROFILE_COMPACT_TRANSITION_SEPARATOR_ORIGINAL_FULL_ACCEPTANCE");
     ck("Compact recovery map count",take(original,"complete_recovery_protected_key_count",group)===Object.keys(take(original,"complete_recovery_protected_inputs",group)).length&&original.complete_recovery_protected_key_count===take(review,"recovery_protected_paths","compact-review"));
     ck("Compact original map count",take(original,"original_official_protected_key_count",group)===Object.keys(take(original,"protected_inputs",group)).length&&original.original_official_protected_key_count===take(review,"original_official_protection_entries","compact-review"));
     Object.assign(r,{status:"PASS",accepted_dependency_modules:take(original,"accepted_import_module_count",group),accepted_dependency_compiles:take(original,"old_import_compiles",group),accepted_dependency_replays:take(original,"old_proof_replays",group),source_recompiles_during_official_gate:0,incomplete_modules:0,protected_file_count:original.original_official_protected_key_count,plan_sha256:take(review,"original_plan_sha256","compact-review"),wrapper_sha256:take(review,"recovery_wrapper_sha256","compact-review")});
     row.endpoints=take(originalRow,"endpoints","compact-row").map(n=>take(originalRow,"namespace","compact-row")+"."+n);
     row.invocation_receipt_sha256=take(originalRow,"official_invocation_sha256","compact-row");
   }
   for(const [key,expected]of [["module_count",1],["fresh_kernel_replays",1],["fresh_endpoint_audits",c.endpoints.length],["incomplete_modules",0],["accepted_dependency_compiles",0],["accepted_dependency_replays",0],["source_recompiles_during_official_gate",0]])ck(group+" scope count "+key,take(r,key,group+"-view")===expected);
   ck(group+" tools and plan",take(r,"compiler_sha256",group+"-view")===I.runtime_pins.compiler_sha256&&take(r,"checker_sha256",group+"-view")===I.runtime_pins.checker_sha256&&r.plan_sha256===c.plan_sha256&&r.wrapper_sha256===c.wrapper_sha256);
   const pins=take(r,"accepted_module_pins",group+"-view");
   ck(group+" distinct target",!(c.module in pins));
   ck(group+" original dependency count",Object.keys(pins).length===c.accepted_dependencies&&c.accepted_dependencies===(group==="image"?83:84));
   for(const key of ["module","source_sha256","object_sha256","object_bytes","compile_receipt_sha256"])ck(group+" original target field "+key,take(row,key,group+"-row")===c[key]);
   const inventoryRows=inv.modules.filter(x=>x.module===c.module);
   ck(group+" unique direct parent inventory row",inventoryRows.length===1);
   for(const key of ["source_sha256","source_bytes","object_sha256","object_bytes"])ck(group+" genuine inventory field "+key,take(inventoryRows[0],key,group+"-inventory")===c[key]);
   if(group==="compact")ck("Compact original source byte count",take(row,"source_bytes","compact-row")===c.source_bytes);
   ck(group+" original ordered endpoints",eq(take(row,"endpoints",group+"-row"),c.endpoints));
   closures[group]={...pins,[c.module]:{source:row.source_sha256,object:row.object_sha256}};
 }
 const shared=Object.keys(closures.image).filter(k=>k in closures.compact);
 ck("exact84/85/79 closures",Object.keys(closures.image).length===84&&Object.keys(closures.compact).length===85&&shared.length===79);
 for(const k of shared)ck("identical original common pair "+k,eq(closures.image[k],closures.compact[k]));
 const union={...closures.image,...closures.compact};
 ck("exact90 union",Object.keys(union).length===90);
 const frozen=new Map(inputs.protected_files.map(r=>[r.path,r]));
 ck("exact2849 frozen inputs",inputs.protected_files.length===2849&&frozen.size===2849);
 for(const row of inputs.protected_files){
  ck("canonical pinned input "+row.path,row.path.startsWith("/workspace/scratch/41adaf5a294f/")&&!row.path.split("/").includes("..")&&/^[0-9a-f]{64}$/.test(row.sha256)&&Number.isInteger(row.bytes)&&row.bytes>=0);
 }
 for(const r of inv.modules){
  ck("exact union source/object "+r.module,eq(union[r.module],{source:r.source_sha256,object:r.object_sha256}));
  const original=sourceInv.modules.find(q=>q.module===r.module);
  ck("original source inventory pair "+r.module,original?.source_sha256===r.source_sha256&&original?.object_sha256===r.object_sha256&&eq(original.direct_p196_imports,r.direct_p196_imports));
  for(const kind of ["source","object"]){const f=frozen.get("/workspace/scratch/41adaf5a294f/"+r[kind]);ck("protected import "+kind+" "+r.module,f?.sha256===r[kind+"_sha256"]&&f?.bytes===r[kind+"_bytes"]);}
 }
 ck("original protection boundary count",bind.original_compile_input_boundary.protected_paths===2849&&bind.original_compile_input_boundary.inherited_original_union===2788&&bind.original_compile_input_boundary.actual_parent_evidence_copies===18&&bind.original_compile_input_boundary.repaired_source_review_paths===1);
 ck("same restoration maps",requirements.required_paths===2849&&requirements.destinations.length===2849&&requirements.distinct_payloads===1600&&Object.keys(requirements.contents).length===1600);
 for(const r of requirements.destinations){const f=frozen.get(r.path),c=requirements.contents[r.content_key];ck("unchanged restoration input "+r.path,f?.sha256===r.sha256&&f?.bytes===r.bytes&&c.sha256===r.sha256&&c.bytes===r.bytes);}
 ck("runtime guard contains all-input plan comparison",scope.includes("len(original_inputs['protected_files']) == 2849")&&scope.includes("frozen = plan['files'].get(str(path.relative_to(ROOT)))")&&scope.includes("frozen['sha256'] == pin['sha256']")&&scope.includes("frozen['bytes'] == pin['bytes']"));
 ck("plan input hash literal",scope.includes("sha(original_inputs_path) == '"+sha256Text(raw["reference/original_compile_execution_inputs.json"]).sha256+"'"));
 for(const [constant,path]of [["SOURCE_PLAN_SHA","reference/endpoint_plan.json"],["INVENTORY_SHA","reference/import_inventory.json"],["COMPILE_HARNESS_SHA","reference/compile_new_module.py"],["HELPER_SHA","replay_owned_module.py"]])ck("wrapper constant "+constant,wrapper.includes(constant+" = '"+sha256Text(raw[path]).sha256+"'"));
 ck("contract hash literal",scope.includes("sha(contracts_path) == '"+sha256Text(raw["accepted_dependency_contracts.json"]).sha256+"'"));
 ck("own one target and independent gate",wrapper.includes("choices=['ProfileCompactNativeWitness']")&&wrapper.includes("PASS_PROFILE_COMPACT_NATIVE_WITNESS_FIRST_REPLAY_SOURCE_REVIEW")&&wrapper.includes("AnchoredReachableOrder.InactiveTail.ProfileWitness.CompactNativeWitness"));
 ck("no stale Family target in executable sources",!wrapper.includes("ProfileCompactClauseCharacterization")&&!wrapper.includes("profile_compact_clause_characterization"));
 ck("new source-size consumer uses actual inventory",scope.includes("dependency_identity['source_bytes'] == contract['source_bytes']")&&scope.includes("if group == 'compact':\n            need(record['source_bytes'] == contract['source_bytes']"));
 ck("inventory actual schema fields",inv.schema==="p196-profile-compact-native-witness-accepted-import-inventory-v1"&&inv.status==="BOUND_ACTUAL_ACCEPTED_DEPENDENCIES"&&inv.source_sha256===bind.source_sha256&&eq(inv.direct_imports,inv.direct_p196_imports)&&inv.old_import_compiles===0&&inv.old_import_replays===0);
 ck("exact original input schema fields",inputs.schema==="p196-profile-compact-native-witness-execution-inputs-v1"&&inputs.status==="FROZEN_ACCEPTED_IMPORTS_ONLY"&&inputs.module===bind.module&&inputs.source_sha256===bind.source_sha256&&inputs.dependency_count===90&&inputs.complete_closure_count===91&&inputs.import_inventory_sha256===prep.inventory_sha256&&inputs.old_import_compiles===0&&inputs.old_import_replays===0&&inputs.new_target_compile_executed===false);
 ck("actual contract target source",contract.module===bind.module&&contract.source_sha256===bind.source_sha256&&eq(Object.keys(contract.groups).sort(),["compact","image"]));
 ck("180 imports protected",scope.includes("len(protected_files) == 180"));
 return {schema:"p196-native-witness-official-source-metadata-checks-v1",status:"PASS_INERT_SCOPE_TEMPLATE_METADATA",checks,check_count:checks.length,
  actual_parent_JSON_accesses:accessed,actual_parent_JSON_access_count:accessed.length,accepted_dependency_modules:90,target_closure:91,original_compile_inputs:2849,original_payloads:1600,imported_protection_entries:180,
  parent_proof_bodies_replayed:0,subject_calls:0,AST_calls:0,compiler_calls:0,checker_calls:0,runtime_calls:0,original_log_reads:0,archive_reads:0,proof_calls:0,actual_plan_bound:false};
}
