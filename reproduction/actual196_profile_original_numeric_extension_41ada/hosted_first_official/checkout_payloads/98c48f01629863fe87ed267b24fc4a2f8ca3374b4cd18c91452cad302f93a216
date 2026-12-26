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

function auditRepairedNativeWitnessOfficialBoundary(I,core) {
 const H=sha256Text,checks=[],ck=(name,v)=>{checks.push({name,pass:v===true});if(v!==true)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),R=I.raws,P=JSON.parse(R["source_preparation.json"]),B=JSON.parse(R["official_binding.unbound.json"]),C=JSON.parse(R["consumer_JSON_contract.json"]);
 ck("core metadata PASS",core.status==="PASS_INERT_SCOPE_TEMPLATE_METADATA"&&core.subject_calls===0&&core.actual_plan_bound===false);
 const input=JSON.parse(R["reference/original_compile_execution_inputs.json"]),prior=JSON.parse(R["history/first_source_scope/reference/original_compile_execution_inputs.json"]);
 const requirements=JSON.parse(R["reference/original_compile_requirements.json"]),priorRequirements=JSON.parse(R["history/first_source_scope/reference/original_compile_requirements.json"]);
 const byPath=new Map(input.protected_files.map(r=>[r.path,r]));
 ck("old and current input counts",prior.protected_files.length===2807&&input.protected_files.length===2849&&byPath.size===2849);
 for(const x of prior.protected_files)ck("original input unchanged "+x.path,eq(byPath.get(x.path),x));
 const priorDest=new Map(priorRequirements.destinations.map(x=>[x.path,x])),newDest=new Map(requirements.destinations.map(x=>[x.path,x]));
 for(const [p,d]of priorDest)ck("original destination unchanged "+p,eq(newDest.get(p),d));
 for(const [key,value]of Object.entries(priorRequirements.contents))ck("original payload locator unchanged "+key,eq(requirements.contents[key],value));
 ck("42 exact additive protections",byPath.size-prior.protected_files.length===42&&input.current_additional_protection_paths===42&&input.preserved_failed_compile_evidence_copies===23);
 const cp=JSON.parse(R["reference/first_compile_plan.json"]);
 for(const x of cp.preserved_failed_compile_files){const r=byPath.get(x.workspace_path);ck("retained failed-stage input "+x.role,r?.sha256===x.sha256&&r?.bytes===x.bytes);}
 const ready=B.prior_failed_compile.canonical_READY;
 ck("historical READY same canonical path",byPath.get("/workspace/scratch/41adaf5a294f/"+ready.path)?.sha256===ready.sha256&&ready.sha256==="ec77ca1c6fbf486941046c7fd14cbb1dc70cea4b27619a86c9c5c93e5ca1430c");
 ck("new READY unbound",B.actual_original_runtime_READY===null&&B.original_runtime_READY_path==="profile_compact_native_witness/compile_repair_0001/hosted_runtime/NATIVE_RUNTIME_READY.json");
 ck("new official runtime distinct",B.isolated_runtime_destination!==B.original_runtime_destination&&B.isolated_runtime_destination!==ready.path.slice(0,ready.path.lastIndexOf("/")));
 const oldManifest=JSON.parse(R["reference/original_failed_compile_custody_manifest.json"]),failed=JSON.parse(R["reference/original_failed_compile_receipt.json"]);
 ck("old intake stays closed",oldManifest.original_intake_closed===true&&oldManifest.exact_original_bodies.length===19&&oldManifest.original_artifact.unread===true&&B.prior_failed_compile.object_created===false);
 ck("no historical proof inference",failed.status==="COMPILER_ERROR"&&B.prior_failed_compile.official_replays===0);
 ck("actual fields all null",C.future_required_actuals.length===30&&C.future_required_actuals.every(k=>Object.prototype.hasOwnProperty.call(B,k)&&B[k]===null));
 ck("no current successful strict acceptance asserted",P.actual_target_result===null&&B.independent_compiled_evidence_acceptance===null&&B.observed_original_compile===null);
 const aliasMap=new Map(I.aliases.map(x=>[x.path,x]));
 ck("unique aliases",aliasMap.size===I.aliases.length);
 for(const x of I.oldScopeRows){const a=aliasMap.get("history/first_source_scope/"+x.path);ck("all old inert scope identity retained "+x.path,a?.git_blob===x.git_blob&&a?.sha256===x.sha256&&a?.bytes===x.bytes);}
 const compileMap=new Map(I.current_compile_rows.map(x=>[x.path,x]));
 for(const [path,currentPath]of Object.entries(I.currentAliasBindings)){const a=aliasMap.get(path),q=compileMap.get(currentPath);ck("current exact compile alias "+path,a?.git_blob===q?.git_blob&&a?.sha256===q?.sha256&&a?.bytes===q?.bytes);}
 for(const [path,raw]of Object.entries(R)){const a=aliasMap.get(path);if(a){const h=H(raw);ck("retained raw alias "+path,h.sha256===a.sha256&&h.bytes===a.bytes);}}
 ck("guard byte count comes from actual raw",B.original_first_compile_guard.bytes===H(R["reference/require_actual_dependencies.py"]).bytes&&B.original_first_compile_guard.sha256===H(R["reference/require_actual_dependencies.py"]).sha256);
 ck("requirements byte count comes from actual raw",B.original_first_compile_requirements.bytes===H(R["reference/original_compile_requirements.json"]).bytes);
 ck("contracts byte count comes from actual raw",B.required_frozen_acceptance_contract.bytes===H(R["accepted_dependency_contracts.json"]).bytes);
 for(const [label,path,parentPath,targetPath,count,subs]of [
   ["scope","repaired_scope_derivation.json","history/first_source_scope/source_scope.py.inc","source_scope.py.inc",7,7],
   ["wrapper","repaired_wrapper_derivation.json","history/first_source_scope/run_first_replay.py.template","run_first_replay.py.template",10,11]
 ]){
  const d=JSON.parse(R[path]);let x=R[parentPath];
  ck(label+" declared immediate counts",d.operation_count===count&&d.replacement_count===subs&&d.operations.length===count);
  ck(label+" immediate parent hash",H(x).sha256===d.parent_sha256);
  for(const op of d.operations){ck(label+" immediate input hash "+op.input_sha256,H(x).sha256===op.input_sha256);ck(label+" immediate count "+op.from.slice(0,40),x.split(op.from).length-1===op.count);x=x.split(op.from).join(op.to);ck(label+" immediate output hash "+op.output_sha256,H(x).sha256===op.output_sha256);}
  ck(label+" forward exact",x===R[targetPath]);
  for(const op of [...d.operations].reverse()){for(const pos of [...op.positions_in_output].reverse()){ck(label+" inverse slice "+pos,x.slice(pos,pos+op.to.length)===op.to);x=x.slice(0,pos)+op.from+x.slice(pos+op.to.length);}ck(label+" inverse hash "+op.input_sha256,H(x).sha256===op.input_sha256);}
  ck(label+" inverse exact",x===R[parentPath]);
 }
 const inv=JSON.parse(R["reference/import_inventory.json"]),rows=new Map(inv.modules.map(x=>[x.module,x]));
 ck("ninety unique accepted modules",rows.size===90);
 for(const r of inv.modules)for(const n of r.direct_p196_imports)ck("accepted graph edge "+r.module+" -> "+n,rows.has(n));
 const visited=new Set(),queue=[...inv.direct_imports];
 while(queue.length){const n=queue.pop();if(visited.has(n))continue;ck("reachable graph input "+n,rows.has(n));visited.add(n);queue.push(...rows.get(n).direct_p196_imports);}
 ck("exact transitive union90 and target91",visited.size===90&&[...rows.keys()].every(n=>visited.has(n))&&B.expected_target_closure===91);
 const exportContract=JSON.parse(R["evidence_export_contract.json"]);
 ck("strict stdout coverage verified",exportContract.strict_archive_coverage.length===23&&exportContract.strict_archive_coverage.every(x=>x.upload_patterns.length>0)&&exportContract.check_count===32);
 ck("future FULL export remains unbound",exportContract.future_official_producer===null&&exportContract.future_official_decoder===null&&exportContract.actual_full_export_budget===null&&exportContract.all_required_actual_bodies_available===null);
 ck("derivation consumer keys exact",C.derivations.scope==="scope_derivation.json.scope_sha256"&&C.derivations.template==="wrapper_derivation.json.template_sha256"&&C.derivations.operations==="operations"&&C.derivations.forward==="forward_exact"&&C.derivations.inverse==="inverse_exact");
 ck("schema actual strings",C.current_repaired_compile_json_schemas.execution_inputs===input.schema&&input.status==="FROZEN_ACCEPTED_IMPORTS_ONLY"&&inv.status==="BOUND_ACTUAL_ACCEPTED_DEPENDENCIES");
 ck("source only gate",B.execution_authorized===false&&B.source_recompile===false&&P.scope_only_no_freezer_or_workflow===true);
 return {schema:"p196-native-witness-repaired-official-source-metadata-audit-v1",status:"PASS_REPAIRED_INERT_SCOPE_TEMPLATE_METADATA",core_check_count:core.check_count,additional_check_count:checks.length,total_check_count:core.check_count+checks.length,checks,actual_parent_JSON_accesses:core.actual_parent_JSON_accesses,actual_parent_JSON_access_count:core.actual_parent_JSON_access_count,old_scope_identities_retained:I.oldScopeRows.length,current_compile_identities:I.current_compile_rows.length,accepted_imports:90,target_closure:91,protected_compile_inputs:2849,distinct_compile_payloads:1600,original_protections_retained:2807,failed_input_paths_retained:23,future_actual_fields:30,subject_calls:0,AST_calls:0,runtime_calls:0,compiler_calls:0,checker_calls:0,decoder_calls:0,original_log_reads:0,archive_reads:0,proof_calls:0,actual_plan_bound:false};
}
