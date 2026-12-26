/* Data-only C29-fix01 original evidence verifier. No network, project helper, Lean, replay, or registry mutation. The sole new .olean is decoded once for length/SHA-256/Git identity; old accepted binaries are never decoded. */
const createDataHelpers = function A0InnerReviewHelpers() {
  const utf8 = eval("("+load("cap_analysis_utf8_function")+")");
  const utf8decode = eval("("+load("cap_analysis_utf8decode_function")+")");
  const base64decode = eval("("+load("cap_analysis_base64decode_function")+")");
  const inflate = eval("("+load("cap_analysis_inflateZlib_function")+")");
  const sha256 = eval("("+load("cap_analysis_sha256_bytes_function")+")");
  function sha1(a) {
    const n=a.length, size=Math.ceil((n+9)/64)*64, b=new Uint8Array(size);b.set(a);b[n]=128;
    const bit=n*8;for(let i=0;i<8;i++)b[size-1-i]=Math.floor(bit/2**(i*8))&255;
    let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
    const w=new Int32Array(80),rol=(x,k)=>(x<<k)|(x>>>(32-k));
    for(let p=0;p<size;p+=64){for(let j=0;j<16;j++)w[j]=(b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);
      let a0=h0,b0=h1,c0=h2,d0=h3,e0=h4;
      for(let j=0;j<80;j++){const f=j<20?((b0&c0)|(~b0&d0)):j<40?(b0^c0^d0):j<60?((b0&c0)|(b0&d0)|(c0&d0)):(b0^c0^d0);const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a0,5)+f+e0+k+w[j])|0;e0=d0;d0=c0;c0=rol(b0,30);b0=a0;a0=t;}
      h0=(h0+a0)|0;h1=(h1+b0)|0;h2=(h2+c0)|0;h3=(h3+d0)|0;h4=(h4+e0)|0;
    }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
  }
  function git(a){const hdr=utf8("blob "+a.length+"\0"),b=new Uint8Array(hdr.length+a.length);b.set(hdr);b.set(a,hdr.length);return sha1(b);}
  function pin(body){const a=typeof body==="string"?utf8(body):body;return {blob:git(a),sha256:sha256(a),bytes:a.length};}
  function stable(x){if(Array.isArray(x))return "["+x.map(stable).join(",")+"]";if(x&&typeof x==="object")return "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";return JSON.stringify(x);}
  function equal(a,b){return stable(a)===stable(b);}
  function assert(checks,id,passed,detail={}){checks.push({id,passed:!!passed,...detail});if(!passed)throw Error("A0 review failed: "+id+" "+JSON.stringify(detail));}
  function matchPin(checks,id,body,p){const got=pin(body);for(const k of ["blob","sha256","bytes"])assert(checks,id+"."+k,got[k]===p[k],{expected:p[k],actual:got[k]});return got;}
  function decode(rec){if(rec.encoding!=="zlib+base64")throw Error("encoding");const a=inflate(base64decode(rec.data),rec.bytes);const body=utf8decode(a);if(utf8(body).length!==a.length||sha256(utf8(body))!==sha256(a))throw Error("UTF-8 roundtrip");return {body,pin:pin(a)};}
  return {utf8,utf8decode,base64decode,inflate,sha256,sha1,git,pin,stable,equal,assert,matchPin,decode};
};
const decodeOriginalPrefixExactlyOnce = function decodeOriginalPrefixExactlyOnce(H,prefix,subtree){
 const tree=new Map(subtree.tree.map(x=>[x.path,x])),decoded={},checks=[];
 for(const [path,r]of Object.entries(prefix.files)){
  if(r.encoding!=="zlib+base64")throw Error("wrong encoding");
  if(path.startsWith("/")||path.split("/").some(x=>x===".."||x===""))throw Error("unsafe path");
  const bytes=H.inflate(H.base64decode(r.data),r.bytes),pin=H.pin(bytes),leaf=tree.get("51920691273_1/phase9_five_six/"+path);
  if(pin.bytes!==r.bytes||pin.sha256!==r.sha256||!leaf||leaf.sha!==pin.blob||leaf.size!==pin.bytes||leaf.type!=="blob"||leaf.mode!=="100644")throw Error("raw identity mismatch "+path);
  if(path.endsWith(".olean"))decoded[path]={pin,binary_decoded_once:true};
  else {const body=H.utf8decode(bytes),again=H.utf8(body);if(again.length!==pin.bytes||H.sha256(again)!==pin.sha256)throw Error("UTF8 mismatch");decoded[path]={pin,body,...(path.endsWith(".json")?{json:JSON.parse(body)}:{})};}
 }
 return decoded;
};
const verifyC29Fix01Original = function verifyC29Fix01Original(H,I){
 const C=[],A=(id,v,details)=>H.assert(C,id,v,details),eq=(a,b)=>H.equal(a,b);
 const {plan,hosted,receipt,prefix,decoded:D,subtree,sourceCommit,reportCommit,run,jobs,bootstrap,driverLog,rootOuter}=I;
 const module="P196.NeutralNineCap.EightBulkPhaseNineFiveSixOneProfile",group="phase9_five_six",source="4348020873e6b877f4d541d14cc554169cff0197",report="522d58a321e69d5d930aedb72c6b7ec2653fa3ab";
 const pathBase="51920691273_1/"+group+"/",tree=new Map(subtree.tree.map(x=>[x.path,x])),target=Object.values(plan.targets)[0],master=D["context/original-master.json"].json,T=D["gate/target-0.json"].json;
 const registry=D["context/runtime-controls/ACCEPTED_PAIR_REGISTRY.json"].json,artifact=D["context/original-artifact-files.json"].json,driver=D["context/driver-result.json"].json;
 const sp="gate/payload/"+target.source,op="gate/payload/"+target.object,src=D[sp],obj=D[op],limits=plan.strict_limits;
 A("run_identity",run.id===51920691273&&run.run_attempt===1&&run.head_sha===source&&run.head_branch==="research/2fda-hosted-registry-continuation29-fix01"&&run.event==="push");
 A("run_terminal_success",run.status==="completed"&&run.conclusion==="success"&&run.workflow_id===468936266&&run.run_number===1);
 A("one_original_job",jobs.jobs.length===1&&jobs.jobs[0].id===160526968405&&jobs.jobs[0].status==="completed"&&jobs.jobs[0].conclusion==="success"&&jobs.jobs[0].run_id===run.id);
 A("original_steps_success",jobs.jobs[0].steps.every(x=>x.status==="completed"&&x.conclusion==="success"));
 A("source_parent",sourceCommit.sha===source&&sourceCommit.parents.length===1&&sourceCommit.parents[0].sha==="6b2be902caad20d3ebe1c78bafc28455ce562af7"&&sourceCommit.tree.sha==="a8ffe74715b478114ec5031402a921b33a91825e");
 A("report_parent",reportCommit.sha===report&&reportCommit.parents.length===1&&reportCommit.parents[0].sha===source&&reportCommit.tree.sha==="39404f283b904d9ca1b6f9781ad355dd7ef31096");
 A("report_tree_complete",subtree.truncated===false&&subtree.sha==="f434e89a26461f81d15b6d8cf6851922934fd86d");
 A("group_tree",tree.get("51920691273_1/"+group).sha==="84665fd291b4a36b760132728e5b8f6438d663d4");
 A("gate_tree",tree.get(pathBase+"gate").sha==="c5734241492634a35a6581ac85090dbce2600a81");
 const oldRoot=new Map(I.sourceRoot.tree.map(x=>[x.path,x])),newRoot=new Map(I.reportRoot.tree.map(x=>[x.path,x]));
 A("root_same_names",eq([...oldRoot.keys()].sort(),[...newRoot.keys()].sort()));
 for(const [k,v]of oldRoot)if(k!=="reports")A("root_unchanged."+k,eq(v,newRoot.get(k)));
 A("root_only_report_changed",oldRoot.get("reports").sha!==newRoot.get("reports").sha);
 A("independent_outer_authority",rootOuter.all_checks_pass===true&&rootOuter.checks===355&&rootOuter.findings.length===0);
 A("reviewed_hosted_pins",eq(rootOuter.pins,I.hostedPin));
 A("reviewed_scope",eq(rootOuter.scope,{accepted_pairs:372,accepted_members:744,accepted_raw_bytes:261640078,target_sources:1,endpoint_symbols:2,source_bytes:15106,accepted_target_closure_modules:149,accepted_internal_edges:235}));
 A("frozen_source_target",Object.keys(plan.targets).length===1&&target.module===module&&target.source_blob==="6333610e4fe01c2341701da9d5843768c73ab192"&&target.source_sha256==="4d49921123bb59c274e2f4456a09cd6c6f4014e7aa8d5cc2be95b3e9e3504423"&&target.source_bytes===15106);
 A("target_not_accepted_input",!Object.hasOwn(plan.modules,module));
 A("source_exact_original_decoded",src.pin.blob===target.source_blob&&src.pin.sha256===target.source_sha256&&src.pin.bytes===target.source_bytes&&src.body===I.currentSourceBody);
 A("original_object_exact",obj.pin.blob==="94572cc9baf9abe0dafc1dbcf19253f704f1f66b"&&obj.pin.sha256==="434f74814e4617a5888076736298f5a0cfa58d75e1df5bb8ce05f0505a3d7d5f"&&obj.pin.bytes===1960792&&obj.binary_decoded_once===true);
 A("target_order",eq(plan.target_order,[module])&&eq(master.target_order,[module]));
 A("prefix_single_complete",prefix.captured_complete_targets.length===1&&prefix.captured_complete_pairs.length===1&&eq(prefix.captured_complete_targets,[module])&&prefix.captured_endpoint_count===2);
 A("prefix_preservation_flags",prefix.accepted_dependency_payloads_embedded===false&&prefix.acceptance_claimed===false&&prefix.original_master_was_not_rewritten===true&&prefix.terminal_or_missing_outcomes_were_not_synthesized===true&&Object.keys(prefix.unaccepted_object_inventory).length===0);
 for(const [label,x]of [["prefix",prefix],["receipt",receipt],["bootstrap",bootstrap]]){
   A(label+".identity",x.source_commit===source&&String(x.run_id)==="51920691273"&&String(x.run_attempt)==="1"&&x.group===group);
 }
 A("collector_actual",receipt.collector_sha256===rootOuter.runtime["collect.py"].sha256&&receipt.runtime_plan_hash_verified===true&&receipt.plan_context_role==="OBSERVED_RUNTIME_PLAN");
 A("receipt_clean",receipt.capture_errors.length===0&&receipt.validation_errors.length===0&&receipt.captured_originals_still_match===true);
 A("receipt_no_source_mutation",receipt.original_files_modified===false&&receipt.full_original_output_is_artifact_source===true&&receipt.acceptance_claimed===false);
 A("collector_no_proof_calls",receipt.proof_tool_invocations===0&&receipt.project_helper_invocations===0&&receipt.query_invocations===0);
 A("prefix_plan_hash",prefix.source_plan_sha256===I.planPin.sha256&&receipt.expected_plan_sha256===I.planPin.sha256&&D["context/runtime-plan.json"].body===I.planBody);
 A("receipt_no_old_binary_exports",receipt.accepted_dependency_binary_copies_in_report===0&&receipt.accepted_input_count_expected===372);
 A("exact_limits",eq(limits,{cpu_seconds:1200,wall_seconds:1210,address_space_bytes:8589934592,threads:1,min_free_output_bytes:67108864}));
 A("master_single_complete",master.status==="passed"&&master.group===group&&eq(master.completed_targets,[module])&&eq(Object.keys(master.targets),[module]));
 A("master_target_exact",eq(master.targets[module],T));
 A("master_input_scope",master.accepted_input_count===372&&master.all_preflight_inputs_verified===true&&master.all_input_bytes_unchanged===true&&master.all327_inputs_bound_to_root_registry===true&&master.all654_readonly_inputs_verified===true);
 A("master_no_accepted_rebuild",master.existing_modules_recompiled===false&&master.existing_modules_replayed===false&&master.census_or_solver_invocations===0&&master.p196_status==="UNRESOLVED");
 A("master_materialization",master.accepted_inputs_materialization==="verified_readonly_copies"&&master.accepted_input_hardlinks_claimed===false&&master.all_new_outputs_in_ram===false&&master.all_new_outputs_under_runner_temp===true);
 for(const k of ["controller_sha256","registry_sha256","compiler_sha256","checker_sha256","checker_commit"])A("master_bound."+k,master[k]===plan[k]);
 A("utility_bound",master.strict_utility_sha256===plan.utility_sha256);
 A("master_plan_limits",master.source_plan_sha256===I.planPin.sha256&&eq(master.strict_limits,limits)&&eq(master.preflight_cpu_affinity,[0])&&master.strict_objects_and_replayed_objects_identical===true);
 A("target_complete",T.status==="passed"&&T.stage==="complete"&&T.module===module&&T.completed_predecessors.length===0&&Object.keys(T.predecessor_objects).length===0);
 A("target_source_object_hashes",T.source_sha256===src.pin.sha256&&T.object_sha256===obj.pin.sha256&&T.audit_source_sha256===D["gate/AuditTarget0.lean"].pin.sha256);
 A("target_same_object_flags",T.source_unchanged===true&&T.object_unchanged===true&&T.object_unchanged_after_replay===true&&T.strict_object_and_replayed_object_identical===true);
 A("exact_target_endpoints",eq(T.endpoints,target.endpoints)&&target.endpoints.length===2);
 const expectedAudit="import "+module+"\n"+target.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n";
 A("audit_source_exact_import_prints",D["gate/AuditTarget0.lean"].body===expectedAudit);
 const parseAxioms=s=>{const out={};for(const m of s.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g))out[m[1]]=m[2].split(",").map(x=>x.trim()).filter(Boolean);return out;};
 const expectedAxioms=Object.fromEntries(target.endpoints.map(x=>[x,["propext","Classical.choice","Quot.sound"]]));
 const stages=[["strict-build-0","build"],["official-same-object-replay-0","replay"],["audit-imported-endpoints-0","endpoint_audit"]];
 const parsedDriver=driverLog.trim().split("\n").map(x=>JSON.parse(x));
 A("exact_three_actions",master.actions.length===3&&parsedDriver.length===3);
 for(let i=0;i<stages.length;i++){
   const [name,field]=stages[i],s=D["gate/"+name+".json"].json,log=D["gate/"+name+".log"];
   A(name+".same_original_stage",eq(master.actions[i],s)&&eq(T[field],s)&&eq(parsedDriver[i],s));
   A(name+".success",s.status==="passed"&&s.exit_code===0&&s.wall_timeout===false&&s.name===name);
   A(name+".limits",s.cpu_limit_seconds===limits.cpu_seconds&&s.wall_limit_seconds===limits.wall_seconds&&s.address_space_limit_bytes===limits.address_space_bytes&&s.LEAN_NUM_THREADS==="1"&&eq(s.cpu_affinity,[0]));
   A(name+".within_limits",s.seconds>=0&&s.seconds<limits.wall_seconds&&s.cpu_user_seconds+s.cpu_system_seconds<limits.cpu_seconds);
   A(name+".log_hash",s.log_sha256===log.pin.sha256&&s.log===receipt.gate_output_path+"/"+name+".log");
   A(name+".paths",s.cwd===receipt.gate_output_path+"/payload/sources"&&s.LEAN_PATH===receipt.gate_output_path+"/payload/lib");
   A(name+".prefix_stage",eq(prefix.captured_complete_pairs[0].stages[i],{name,receipt_sha256:D["gate/"+name+".json"].pin.sha256,log_sha256:log.pin.sha256,exit_code:0}));
 }
 const runtimeRoot="/home/runner/work/_temp/p196-hosted-registry-continuation29-fix01/";
 A("strict_build_command",eq(T.build.command,[runtimeRoot+plan.compiler_path,"-j1","-DwarningAsError=true","-o",T.object,T.source]));
 A("replay_command_same_object_namespace",eq(T.replay.command,[runtimeRoot+plan.checker_path,module]));
 A("import_audit_command",eq(T.endpoint_audit.command,[runtimeRoot+plan.compiler_path,"-j1","-DwarningAsError=true",receipt.gate_output_path+"/AuditTarget0.lean"]));
 A("target_paths",T.source===receipt.gate_output_path+"/payload/"+target.source&&T.object===receipt.gate_output_path+"/payload/"+target.object);
 A("build_axioms_exact",eq(parseAxioms(D["gate/strict-build-0.log"].body),expectedAxioms)&&eq(T.build_axioms,expectedAxioms));
 A("imported_axioms_exact",eq(parseAxioms(D["gate/audit-imported-endpoints-0.log"].body),expectedAxioms)&&eq(T.axioms,expectedAxioms)&&eq(prefix.captured_complete_pairs[0].axioms,expectedAxioms));
 A("no_error_warning_sorry_in_actual_logs",stages.every(([n])=>!/\bsorryAx\b|\berror:|\bwarning:/.test(D["gate/"+n+".log"].body)));
 A("replay_log_empty",D["gate/official-same-object-replay-0.log"].body==="");
 A("driver_identity",driver.group===group&&driver.source_commit===source&&driver.source_plan_sha256===I.planPin.sha256&&driver.controller_sha256===plan.controller_sha256&&driver.original_master_sha256===D["context/original-master.json"].pin.sha256);
 A("driver_original_once",driver.returncode===0&&driver.gate_invocation_count===1&&driver.old_native_attempt_reinvoked===false&&driver.log_sha256===H.pin(driverLog).sha256);
 A("bootstrap_original_once",bootstrap.invocation_count===1&&bootstrap.returncode===0&&bootstrap.accepted_pairs===372&&bootstrap.restored_accepted_pairs===372&&bootstrap.base_accepted_pairs===299&&bootstrap.separate_added_pairs===73);
 A("bootstrap_no_rebuild",bootstrap.accepted_proofs_rebuilt===false&&bootstrap.old_native_controller_invoked===false&&bootstrap.original_outcomes_changed===false&&bootstrap.root_acceptance_claimed===false);
 A("bootstrap_pins",bootstrap.bootstrap_sha256===rootOuter.runtime["bootstrap.py"].sha256&&bootstrap.hosted_pins_sha256===I.hostedPin.sha256&&bootstrap.driver_result_sha256===D["context/driver-result.json"].pin.sha256&&bootstrap.source_plan_sha256===I.planPin.sha256);
 A("bootstrap_no_transport_retry",bootstrap.accepted299_transport_retries_started===0&&bootstrap.accepted299_transport_diagnostics.length===0);
 A("nineteen_stage_frozen_counts",eq(plan.restoration_stage_counts,[299,310,312,316,318,322,327,331,334,335,339,343,345,357,360,361,364,369,372])&&Object.keys(plan.hydration_layers).filter(k=>k!=="final").length===19&&hosted.restoration_stage_count===19);
 A("registry_plan_hash",D["context/runtime-controls/ACCEPTED_PAIR_REGISTRY.json"].pin.sha256===plan.registry_sha256&&registry.count===372&&registry.pairs.length===372);
 A("input_keysets",eq(Object.keys(plan.modules).sort(),registry.pairs.map(x=>x.module).sort())&&eq(Object.keys(plan.modules).sort(),Object.keys(receipt.data_validation.input_pairs).sort()));
 let oldRawBytes=0;
 const regMap=new Map(registry.pairs.map(x=>[x.module,x]));
 for(const [name,m]of Object.entries(plan.modules)){
   const reg=regMap.get(name),pair=receipt.data_validation.input_pairs[name];
   A("input.registry."+name,m.source_sha256===reg.source_sha256&&m.object_sha256===reg.object_sha256&&m.new_compilation===false);
   for(const kind of ["source","object"]){
     const x=pair[kind],sha=m[kind+"_sha256"],bytes=m[kind+"_bytes"],gpath="payload/"+m[kind],inv=receipt.original_gate_inventory[gpath];
     oldRawBytes+=bytes;
     A("input.observed."+name+"."+kind,x.expected_sha256===sha&&x.original.sha256===sha&&x.payload.sha256===sha&&x.original.bytes===bytes&&x.payload.bytes===bytes&&x.original.mode===292&&x.payload.mode===292);
     A("input.copy."+name+"."+kind,x.input_path===runtimeRoot+"accepted_inputs/"+m[kind]&&x.payload_path===receipt.gate_output_path+"/"+gpath&&(x.original.device!==x.payload.device||x.original.inode!==x.payload.inode));
     A("input.artifact."+name+"."+kind,!!inv&&inv.sha256===sha&&inv.bytes===bytes&&inv.mode===292&&inv.type==="regular"&&artifact[gpath]===sha);
     A("input.not_exported."+name+"."+kind,!tree.has(pathBase+"gate/"+gpath)&&!Object.hasOwn(prefix.files,"gate/"+gpath)&&!Object.hasOwn(receipt.raw_exports,"gate/"+gpath));
   }
 }
 A("old_raw_metadata_sum",oldRawBytes===261640078);
 const controlMap={...plan.control_hashes,...plan.provenance_hashes};
 A("control_maps_disjoint",Object.keys(controlMap).length===Object.keys(plan.control_hashes).length+Object.keys(plan.provenance_hashes).length&&Object.keys(controlMap).length===1283);
 A("control_observation_keys",eq(Object.keys(controlMap).sort(),Object.keys(receipt.data_validation.control_files).sort()));
 A("hosted_control_count",Object.keys(hosted.controls).length===1284);
 const actualControlLeaves=[...tree].filter(([k,v])=>k.startsWith(pathBase+"context/runtime-controls/")&&v.type==="blob");
 A("all_runtime_control_leaves",actualControlLeaves.length===1284);
 for(const [path,pin]of Object.entries(hosted.controls)){
   const leaf=tree.get(pathBase+"context/runtime-controls/"+path),exp=receipt.raw_exports["context/runtime-controls/"+path],obs=receipt.observations["runtime-controls/"+path];
   A("control.tree."+path,!!leaf&&leaf.type==="blob"&&leaf.mode==="100644"&&leaf.sha===pin.blob&&leaf.size===pin.bytes);
   A("control.original."+path,!!obs&&obs.present===true&&obs.bytes===pin.bytes&&obs.sha256===pin.sha256&&obs.mode===292&&!!exp&&exp.kind==="RAW"&&exp.bytes===pin.bytes&&exp.sha256===pin.sha256);
   if(path!=="plans/phase9_five_six.json"){
     const dv=receipt.data_validation.control_files[path];
     A("control.plan."+path,controlMap[path]===pin.sha256&&dv.sha256===pin.sha256&&dv.bytes===pin.bytes&&dv.mode===292);
   }else A("control.plan_self",pin.blob===I.planPin.blob&&pin.sha256===I.planPin.sha256&&pin.bytes===I.planPin.bytes);
 }
 A("artifact_inventory_count",Object.keys(artifact).length===755&&Object.keys(receipt.original_gate_inventory).length===756&&receipt.original_artifact_manifest_check.declared_entries===755);
 for(const [path,sha]of Object.entries(artifact)){
   const inv=receipt.original_gate_inventory[path];
   A("original_artifact."+path,!!inv&&inv.type==="regular"&&inv.sha256===sha&&inv.preserved_in_original_artifact===true);
 }
 A("artifact_unchanged",receipt.original_artifact_manifest_check.mismatches.length===0&&receipt.original_artifact_manifest_check.original_bytes_preserved===true);
 const oldObjects=Object.keys(receipt.original_gate_inventory).filter(k=>k.endsWith(".olean"));
 A("exact_original_object_inventory",oldObjects.length===373&&receipt.original_object_inventory_count===373&&oldObjects.includes("payload/"+target.object));
 for(const [path,x]of Object.entries(D)){
   const exp=receipt.raw_exports[path],sha=receipt.sha256[path];
   A("decoded.receipt."+path,!!exp&&exp.kind==="RAW"&&exp.sha256===x.pin.sha256&&exp.bytes===x.pin.bytes&&sha===x.pin.sha256);
 }
 const cp=prefix.captured_complete_pairs[0];
 A("complete_pair_exact",cp.module===module&&cp.index===0&&cp.source_sha256===src.pin.sha256&&cp.object_sha256===obj.pin.sha256&&cp.receipt_sha256===D["gate/target-0.json"].pin.sha256&&cp.source_path===sp&&cp.object_path===op&&cp.receipt_path==="gate/target-0.json"&&eq(cp.endpoints,target.endpoints));
 for(const [name,expected]of [["compiler",plan.compiler_sha256],["checker",plan.checker_sha256]])A("runtime."+name,receipt.data_validation.runtime[name].sha256===expected&&receipt.data_validation.runtime[name].mode===493);
 A("job_log_source",I.joblog.includes(source)&&I.joblog.includes("43480208..522d58a3")&&I.joblog.includes("51920691273_1/phase9_five_six"));
 A("job_log_artifact",I.joblog.includes("Artifact ID 17901138855")&&I.joblog.includes("1d826180d1fe5c823287ad45bbfffb6c8337e00d188ad05903cfd1b340f9fd3c")&&I.joblog.includes("Final size is 127705956 bytes"));
 return {checks:C,summary:{new_pair_raw_bytes:src.pin.bytes+obj.pin.bytes,old_input_pairs:372,old_raw_metadata_bytes:oldRawBytes,old_binary_decodes:0,new_binary_decodes:1,control_leaves:actualControlLeaves.length,completed_targets:1,endpoint_count:2,strict_stage_seconds:stages.map(([n])=>({name:n,seconds:D["gate/"+n+".json"].json.seconds})),axioms:expectedAxioms,source:src.pin,object:obj.pin,legacy_receipt_labels:["all327_inputs_bound_to_root_registry","all654_readonly_inputs_verified"]}};
};

const verifyFinalOriginalPairBinding = function verifyFinalOriginalPairBinding(H,D,receipt,prefix,plan,prefixPin){
 const C=[],target=Object.values(plan.targets)[0],A=(id,v)=>H.assert(C,id,v);
 for(const kind of ["source","object"]){const path="payload/"+target[kind],pin=D["gate/"+path].pin,x=receipt.original_gate_inventory[path],artifact=D["context/original-artifact-files.json"].json[path];A("new_pair.original_inventory."+kind,x.sha256===pin.sha256&&x.bytes===pin.bytes&&x.mode===292&&x.type==="regular"&&x.preserved_in_original_artifact===true&&x.report_bytes_exported===true&&artifact===pin.sha256);}
 A("terminal_header_cross_binding",prefix.original_master_status==="passed"&&receipt.original_master_status==="passed"&&prefix.original_process_returncode===0&&receipt.original_process_returncode===0&&H.equal(prefix.original_completed_targets,[target.module])&&H.equal(receipt.original_completed_targets,[target.module])&&H.equal(receipt.exported_complete_targets,[target.module]));
 A("prefix_packet_receipt_identity",receipt.complete_prefix_packet.bytes===prefixPin.bytes&&receipt.complete_prefix_packet.sha256===prefixPin.sha256&&receipt.complete_prefix_packet.path==="complete-prefix.json");
 A("three_original_siblings_excluded",["EightBulkPhaseThreeTenOneOneProfile","EightBulkPhaseNineFiveOneZeroObstruction","EightBulkPhaseFifteenSevenEightDoubleNine"].every(n=>!Object.hasOwn(plan.modules,"P196.NeutralNineCap."+n)&&!Object.hasOwn(plan.targets,"P196.NeutralNineCap."+n)));
 return C;
};
