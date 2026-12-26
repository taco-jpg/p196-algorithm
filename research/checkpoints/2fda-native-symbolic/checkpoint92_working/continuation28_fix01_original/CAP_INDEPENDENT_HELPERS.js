/* Data-only C28-fix01 original receipt review. The14 new source/object records remain encoded for Root's once-only raw verification. No binary decoding or proof invocation occurs here. */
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
const decodeOnlyOriginalTexts = function decodeOnlyOriginalTexts(H,prefix,subtree){
 const D={},pairMetadata=[],tree=new Map(subtree.tree.map(x=>[x.path,x])),base="51922977112_1/five_five/";
 for(const [path,r]of Object.entries(prefix.files)){
  const leaf=tree.get(base+path);if(r.encoding!=="zlib+base64"||!leaf||leaf.mode!=="100644"||leaf.type!=="blob"||leaf.size!==r.bytes)throw Error("record metadata mismatch");
  if(path.startsWith("/")||path.split("/").some(x=>x===".."||x===""))throw Error("unsafe path");
  if(/gate\/payload\/(?:lib|sources)\//.test(path)){pairMetadata.push({path,blob:leaf.sha,sha256:r.sha256,bytes:r.bytes,encoding:r.encoding,raw_decode_performed:false});continue;}
  const bytes=H.inflate(H.base64decode(r.data),r.bytes),pin=H.pin(bytes),body=H.utf8decode(bytes),again=H.utf8(body);
  if(pin.sha256!==r.sha256||pin.blob!==leaf.sha||again.length!==r.bytes||H.sha256(again)!==pin.sha256)throw Error("text raw binding mismatch "+path);
  D[path]={body,pin,...(path.endsWith(".json")?{json:JSON.parse(body)}:{})};
 }
 return {texts:D,pairMetadata};
};
const verifyC28Fix01Original = function verifyC28Fix01Original(H,I){
 const C=[],A=(id,v,details)=>H.assert(C,id,v,details),eq=(a,b)=>H.equal(a,b),D=I.texts;
 const {plan,hosted,receipt,prefix,run,bootstrap}=I,order=plan.target_order,targets=order.map(n=>plan.targets[n]),tree=new Map(I.subtree.tree.map(x=>[x.path,x]));
 const base="51922977112_1/five_five/",source="12401900dc6e37c24f057ee27194527afe752f4d",report="4ccc3d7977203c7bec35775b6f50f4fe48494e38";
 const rootDir="/home/runner/work/_temp/p196-hosted-registry-continuation28-fix01/",master=D["context/original-master.json"].json,driver=D["context/driver-result.json"].json,registry=D["context/runtime-controls/ACCEPTED_PAIR_REGISTRY.json"].json,artifact=D["context/original-artifact-files.json"].json;
 A("original_run_exact",run.id===51922977112&&run.run_attempt===1&&run.run_number===1&&run.head_sha===source&&run.event==="push"&&run.head_branch==="research/2fda-hosted-registry-continuation28-fix01"&&run.workflow_id===468953830);
 A("original_run_success",run.status==="completed"&&run.conclusion==="success");
 const job=I.jobs.jobs[0];A("original_single_job",I.jobs.jobs.length===1&&job.id===160534407889&&job.run_id===run.id&&job.status==="completed"&&job.conclusion==="success");
 A("job_steps_success",job.steps.every(x=>x.status==="completed"&&x.conclusion==="success"));
 A("source_parent",I.sourceCommit.sha===source&&I.sourceCommit.tree.sha==="d85275c1803e685d397ce830788c573f23cd154b"&&I.sourceCommit.parents.length===1&&I.sourceCommit.parents[0].sha==="5c6c2c8d03172b87347de425b8bcc44063ef4393");
 A("report_parent",I.reportCommit.sha===report&&I.reportCommit.commit.tree.sha==="78a94779dae24466c252a753a213144228fe6325"&&I.reportCommit.parents.length===1&&I.reportCommit.parents[0].sha===source);
 A("group_tree",I.subtree.truncated===false&&I.subtree.sha==="f9349447e46d7c83cd350ef61bcfe0ab27ab009a"&&tree.get(base.slice(0,-1)).sha==="5419cb1ac98a568b3559ce263f7308278b48ae98"&&tree.get(base+"gate").sha==="aba6ec2089d37ecef47a629c35aaaf226721ef36");
 const oldRoot=new Map(I.sourceRoot.tree.map(x=>[x.path,x])),newRoot=new Map(I.reportRoot.tree.map(x=>[x.path,x]));
 A("root_names_same",eq([...oldRoot.keys()].sort(),[...newRoot.keys()].sort()));
 for(const [path,x]of oldRoot)if(path!=="reports")A("root_preserved."+path,eq(x,newRoot.get(path)));
 A("report_only_root_change",oldRoot.get("reports").sha!==newRoot.get("reports").sha);
 A("prior_outer366",I.outer.checks.total===366&&I.outer.checks.all_pass===true&&I.outer.findings.length===0&&I.sourceCommit.message.includes(I.outerPin.blob));
 A("pins_bound",I.outer.current_pins.blob===I.hostedPin.blob&&I.outer.current_pins.sha256===I.hostedPin.sha256&&I.outer.current_pins.bytes===I.hostedPin.bytes);
 A("scope_original373",I.outer.scope.accepted_pairs===373&&I.outer.scope.accepted_members===746&&I.outer.scope.accepted_raw_bytes===262850592&&I.outer.scope.target_sources===7&&I.outer.scope.endpoint_symbols===22);
 A("plan_exact",D["context/runtime-plan.json"].body===I.planBody&&plan.group==="five_five"&&order.length===7&&Object.keys(plan.targets).length===7);
 A("master_plan_header",master.source_plan_sha256===I.planPin.sha256&&master.registry_sha256===plan.registry_sha256&&master.accepted_input_count===373&&master.status==="passed"&&master.group==="five_five");
 for(const k of ["controller_sha256","compiler_sha256","checker_sha256","checker_commit"])A("master."+k,master[k]===plan[k]);
 A("master_utility",master.strict_utility_sha256===plan.utility_sha256);
 A("master_exact_completed",eq(master.completed_targets,order)&&eq(master.target_order,order)&&eq(Object.keys(master.targets),order)&&master.actions.length===21);
 A("master_no_old_execution",master.existing_modules_recompiled===false&&master.existing_modules_replayed===false&&master.census_or_solver_invocations===0&&master.p196_status==="UNRESOLVED");
 A("master_preflight",master.all_preflight_inputs_verified===true&&master.all327_inputs_bound_to_root_registry===true&&master.all654_readonly_inputs_verified===true&&master.all_input_bytes_unchanged===true&&master.strict_objects_and_replayed_objects_identical===true);
 A("materialization",master.accepted_inputs_materialization==="verified_readonly_copies"&&master.accepted_input_hardlinks_claimed===false&&master.all_new_outputs_in_ram===false&&master.all_new_outputs_under_runner_temp===true);
 const limits=plan.strict_limits;
 A("strict_limits",eq(limits,{cpu_seconds:1200,wall_seconds:1210,address_space_bytes:8589934592,threads:1,min_free_output_bytes:67108864})&&eq(master.strict_limits,limits)&&eq(master.preflight_cpu_affinity,[0]));
 for(const [name,x]of [["receipt",receipt],["prefix",prefix],["bootstrap",bootstrap]])A(name+".identity",x.source_commit===source&&String(x.run_id)==="51922977112"&&String(x.run_attempt)==="1"&&x.group==="five_five");
 A("complete_prefix_scope",eq(prefix.original_completed_targets,order)&&eq(prefix.captured_complete_targets,order)&&prefix.captured_complete_pairs.length===7&&prefix.captured_endpoint_count===22&&prefix.accepted_input_count===373&&prefix.original_master_status==="passed"&&prefix.original_process_returncode===0);
 A("collector_exact",receipt.collector_sha256===I.outer.current_runtime["collect.py"].sha256&&receipt.expected_plan_sha256===I.planPin.sha256&&receipt.runtime_plan_hash_verified===true&&receipt.plan_context_role==="OBSERVED_RUNTIME_PLAN");
 A("collector_clean",receipt.validation_errors.length===0&&receipt.capture_errors.length===0&&receipt.captured_originals_still_match===true&&receipt.original_files_modified===false&&receipt.full_original_output_is_artifact_source===true);
 A("collector_no_proof_invocations",receipt.proof_tool_invocations===0&&receipt.project_helper_invocations===0&&receipt.query_invocations===0);
 A("collector_complete",eq(receipt.exported_complete_targets,order)&&receipt.exported_endpoint_count===22&&receipt.original_master_status==="passed"&&receipt.original_process_returncode===0);
 A("capture_not_admission",prefix.acceptance_claimed===false&&receipt.acceptance_claimed===false&&prefix.accepted_dependency_payloads_embedded===false&&prefix.original_master_was_not_rewritten===true&&prefix.terminal_or_missing_outcomes_were_not_synthesized===true);
 A("no_incomplete_object",Object.keys(prefix.unaccepted_object_inventory).length===0);
 A("prefix_pin",receipt.complete_prefix_packet.sha256===I.prefixPin.sha256&&receipt.complete_prefix_packet.bytes===I.prefixPin.bytes&&receipt.complete_prefix_packet.path==="complete-prefix.json");
 const driverStages=I.driverLog.trim().split("\n").map(x=>JSON.parse(x)),pairMap=new Map(I.pairMetadata.map(x=>[x.path,x])),outcomes=[];
 A("driver_stage_count",driverStages.length===21);
 const parse=s=>Object.fromEntries([...s.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g)].map(m=>[m[1],m[2].split(",").map(x=>x.trim()).filter(Boolean)]));
 const allowed=new Set(["propext","Classical.choice","Quot.sound"]),prior={};
 for(let i=0;i<targets.length;i++){
  const target=targets[i],module=target.module,T=D["gate/target-"+i+".json"].json,cp=prefix.captured_complete_pairs[i],sourceRec=pairMap.get("gate/payload/"+target.source),objectRec=pairMap.get("gate/payload/"+target.object),priorNames=order.slice(0,i);
  A("target."+i+".order",T.module===module&&cp.module===module&&cp.index===i&&order[i]===module);
  A("target."+i+".complete",T.status==="passed"&&T.stage==="complete"&&eq(master.targets[module],T));
  A("target."+i+".not_old_input",!Object.hasOwn(plan.modules,module));
  A("target."+i+".earlier_objects",eq(T.completed_predecessors,priorNames)&&eq(T.predecessor_objects,prior));
  A("target."+i+".closed_imports",target.imports.filter(x=>x.startsWith("P196.")).every(x=>Object.hasOwn(plan.modules,x)||priorNames.includes(x)));
  A("target."+i+".reviewed_source_metadata",sourceRec.blob===target.source_blob&&sourceRec.sha256===target.source_sha256&&sourceRec.bytes===target.source_bytes&&T.source_sha256===target.source_sha256);
  A("target."+i+".pair_metadata",cp.source_sha256===sourceRec.sha256&&cp.object_sha256===objectRec.sha256&&T.object_sha256===objectRec.sha256&&cp.receipt_sha256===D["gate/target-"+i+".json"].pin.sha256&&cp.source_path===sourceRec.path&&cp.object_path===objectRec.path&&cp.receipt_path==="gate/target-"+i+".json");
  A("target."+i+".same_object",T.source_unchanged===true&&T.object_unchanged===true&&T.object_unchanged_after_replay===true&&T.strict_object_and_replayed_object_identical===true);
  A("target."+i+".endpoints",eq(T.endpoints,target.endpoints)&&eq(cp.endpoints,target.endpoints));
  const auditSource=D["gate/AuditTarget"+i+".lean"],expectedSource="import "+module+"\n"+target.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n";
  A("target."+i+".audit_source",auditSource.body===expectedSource&&T.audit_source_sha256===auditSource.pin.sha256);
  const ax=parse(D["gate/audit-imported-endpoints-"+i+".log"].body),buildAx=parse(D["gate/strict-build-"+i+".log"].body);
  A("target."+i+".axiom_exact",eq(ax,T.axioms)&&eq(ax,cp.axioms)&&eq(buildAx,T.build_axioms)&&eq(ax,buildAx)&&eq(Object.keys(ax),target.endpoints));
  for(const endpoint of target.endpoints)A("target."+i+".allowed_axioms."+endpoint,ax[endpoint].length>0&&ax[endpoint].every(a=>allowed.has(a))&&!ax[endpoint].includes("sorryAx"));
  const localStages=[["strict-build-"+i,"build"],["official-same-object-replay-"+i,"replay"],["audit-imported-endpoints-"+i,"endpoint_audit"]];
  for(let j=0;j<3;j++){
   const [n,field]=localStages[j],s=D["gate/"+n+".json"].json,log=D["gate/"+n+".log"];
   A(n+".original_equal",eq(s,T[field])&&eq(s,master.actions[3*i+j])&&eq(s,driverStages[3*i+j]));
   A(n+".success",s.name===n&&s.status==="passed"&&s.exit_code===0&&s.wall_timeout===false);
   A(n+".strict_limits",s.cpu_limit_seconds===1200&&s.wall_limit_seconds===1210&&s.address_space_limit_bytes===8589934592&&s.LEAN_NUM_THREADS==="1"&&eq(s.cpu_affinity,[0]));
   A(n+".within_limits",s.seconds>=0&&s.seconds<1210&&s.cpu_user_seconds+s.cpu_system_seconds<1200);
   A(n+".same_paths",s.cwd===receipt.gate_output_path+"/payload/sources"&&s.LEAN_PATH===receipt.gate_output_path+"/payload/lib"&&s.log===receipt.gate_output_path+"/"+n+".log");
   A(n+".original_log_hash",s.log_sha256===log.pin.sha256&&!/\bsorryAx\b|\berror:|\bwarning:/.test(log.body));
   A(n+".captured_stage",eq(cp.stages[j],{name:n,receipt_sha256:D["gate/"+n+".json"].pin.sha256,log_sha256:log.pin.sha256,exit_code:0}));
  }
  A("target."+i+".strict_command",eq(T.build.command,[rootDir+plan.compiler_path,"-j1","-DwarningAsError=true","-o",T.object,T.source]));
  A("target."+i+".replay_command",eq(T.replay.command,[rootDir+plan.checker_path,module]));
  A("target."+i+".audit_command",eq(T.endpoint_audit.command,[rootDir+plan.compiler_path,"-j1","-DwarningAsError=true",receipt.gate_output_path+"/AuditTarget"+i+".lean"]));
  A("target."+i+".payload_paths",T.source===receipt.gate_output_path+"/payload/"+target.source&&T.object===receipt.gate_output_path+"/payload/"+target.object);
  A("target."+i+".empty_replay_log",D["gate/official-same-object-replay-"+i+".log"].body==="");
  for(const [kind,record]of [["source",sourceRec],["object",objectRec]]){
   const inv=receipt.original_gate_inventory["payload/"+target[kind]],exp=receipt.raw_exports[record.path];
   A("target."+i+".original_inventory."+kind,inv.sha256===record.sha256&&inv.bytes===record.bytes&&inv.mode===292&&inv.type==="regular"&&inv.report_bytes_exported===true&&inv.preserved_in_original_artifact===true&&artifact["payload/"+target[kind]]===record.sha256);
   A("target."+i+".raw_export_metadata."+kind,exp.kind==="RAW"&&exp.sha256===record.sha256&&exp.bytes===record.bytes&&receipt.sha256[record.path]===record.sha256&&record.raw_decode_performed===false);
  }
  prior[module]=objectRec.sha256;
  outcomes.push({index:i,module,source:sourceRec,object:objectRec,target_receipt:D["gate/target-"+i+".json"].pin,endpoints:target.endpoints,axioms:ax,stages:localStages.map(([n])=>({name:n,receipt:D["gate/"+n+".json"].pin,log:D["gate/"+n+".log"].pin,seconds:D["gate/"+n+".json"].json.seconds,exit_code:0}))});
 }
 A("total_prints",outcomes.reduce((s,x)=>s+x.endpoints.length,0)===22);
 A("driver_original_once",driver.returncode===0&&driver.gate_invocation_count===1&&driver.old_native_attempt_reinvoked===false&&driver.source_commit===source&&driver.source_plan_sha256===I.planPin.sha256&&driver.controller_sha256===plan.controller_sha256&&driver.original_master_sha256===D["context/original-master.json"].pin.sha256&&driver.log_sha256===H.pin(I.driverLog).sha256);
 A("bootstrap_once",bootstrap.invocation_count===1&&bootstrap.returncode===0&&bootstrap.accepted_pairs===373&&bootstrap.restored_accepted_pairs===373&&bootstrap.base_accepted_pairs===299&&bootstrap.separate_added_pairs===74&&bootstrap.gate_invoked===true);
 A("bootstrap_not_old",bootstrap.accepted_proofs_rebuilt===false&&bootstrap.old_native_controller_invoked===false&&bootstrap.original_outcomes_changed===false&&bootstrap.root_acceptance_claimed===false);
 A("bootstrap_runtime_bound",bootstrap.bootstrap_sha256===I.outer.current_runtime["bootstrap.py"].sha256&&bootstrap.hosted_pins_sha256===I.hostedPin.sha256&&bootstrap.controller_sha256===plan.controller_sha256&&bootstrap.driver_result_sha256===D["context/driver-result.json"].pin.sha256);
 A("restoration20",eq(plan.restoration_stage_counts,[299,310,312,316,318,322,327,331,334,335,339,343,345,357,360,361,364,369,372,373])&&Object.keys(plan.hydration_layers).filter(k=>k!=="final").length===20&&hosted.restoration_stage_count===20);
 A("old_registry_hash",D["context/runtime-controls/ACCEPTED_PAIR_REGISTRY.json"].pin.sha256===plan.registry_sha256&&registry.count===373&&registry.pairs.length===373);
 A("old_input_names",eq(Object.keys(plan.modules).sort(),registry.pairs.map(x=>x.module).sort())&&eq(Object.keys(plan.modules).sort(),Object.keys(receipt.data_validation.input_pairs).sort()));
 const regMap=new Map(registry.pairs.map(x=>[x.module,x]));let oldBytes=0;
 for(const [module,m]of Object.entries(plan.modules)){
  const reg=regMap.get(module),pair=receipt.data_validation.input_pairs[module];
  A("old.registry."+module,reg.source_sha256===m.source_sha256&&reg.object_sha256===m.object_sha256&&m.new_compilation===false);
  for(const kind of ["source","object"]){
   const obs=pair[kind],sha=m[kind+"_sha256"],bytes=m[kind+"_bytes"],rel="payload/"+m[kind],inv=receipt.original_gate_inventory[rel];oldBytes+=bytes;
   A("old.observed."+module+"."+kind,obs.expected_sha256===sha&&obs.original.sha256===sha&&obs.payload.sha256===sha&&obs.original.bytes===bytes&&obs.payload.bytes===bytes&&obs.original.mode===292&&obs.payload.mode===292);
   A("old.copy."+module+"."+kind,obs.input_path===rootDir+"accepted_inputs/"+m[kind]&&obs.payload_path===receipt.gate_output_path+"/"+rel&&(obs.original.device!==obs.payload.device||obs.original.inode!==obs.payload.inode));
   A("old.artifact."+module+"."+kind,inv.sha256===sha&&inv.bytes===bytes&&inv.mode===292&&inv.type==="regular"&&artifact[rel]===sha);
   A("old.no_raw_export."+module+"."+kind,!tree.has(base+"gate/"+rel)&&!Object.hasOwn(prefix.files,"gate/"+rel)&&!Object.hasOwn(receipt.raw_exports,"gate/"+rel));
  }
 }
 A("old_metadata_byte_sum",oldBytes===262850592);
 const controls={...plan.control_hashes,...plan.provenance_hashes};A("plan_maps_disjoint",Object.keys(controls).length===1290&&Object.keys(plan.control_hashes).length===148&&Object.keys(plan.provenance_hashes).length===1142);
 A("all_observed_control_keys",eq(Object.keys(controls).sort(),Object.keys(receipt.data_validation.control_files).sort()));
 A("full_control_count",Object.keys(hosted.controls).length===1291&&I.subtree.tree.filter(x=>x.type==="blob"&&x.path.startsWith(base+"context/runtime-controls/")).length===1291);
 for(const [path,pin]of Object.entries(hosted.controls)){
  const leaf=tree.get(base+"context/runtime-controls/"+path),obs=receipt.observations["runtime-controls/"+path],exp=receipt.raw_exports["context/runtime-controls/"+path];
  A("control.tree."+path,!!leaf&&leaf.sha===pin.blob&&leaf.size===pin.bytes&&leaf.mode==="100644"&&leaf.type==="blob");
  A("control.original."+path,!!obs&&obs.present===true&&obs.sha256===pin.sha256&&obs.bytes===pin.bytes&&obs.mode===292&&exp.kind==="RAW"&&exp.sha256===pin.sha256&&exp.bytes===pin.bytes);
  if(path!=="plans/five_five.json"){const x=receipt.data_validation.control_files[path];A("control.plan."+path,controls[path]===pin.sha256&&x.sha256===pin.sha256&&x.bytes===pin.bytes&&x.mode===292);}
  else A("control.self_plan",pin.sha256===I.planPin.sha256&&pin.blob===I.planPin.blob&&pin.bytes===I.planPin.bytes);
 }
 A("artifact_count",Object.keys(artifact).length===817&&Object.keys(receipt.original_gate_inventory).length===818&&receipt.original_artifact_manifest_check.declared_entries===817);
 for(const [path,sha]of Object.entries(artifact)){const x=receipt.original_gate_inventory[path];A("artifact."+path,x.sha256===sha&&x.type==="regular"&&x.preserved_in_original_artifact===true);}
 A("artifact_preserved",receipt.original_artifact_manifest_check.mismatches.length===0&&receipt.original_artifact_manifest_check.original_bytes_preserved===true);
 A("object_inventory",Object.keys(receipt.original_gate_inventory).filter(p=>p.endsWith(".olean")).length===380&&receipt.original_object_inventory_count===380);
 for(const [path,x]of Object.entries(D)){const e=receipt.raw_exports[path];A("decoded_text.receipt."+path,e&&e.kind==="RAW"&&e.sha256===x.pin.sha256&&e.bytes===x.pin.bytes&&receipt.sha256[path]===x.pin.sha256);}
 A("no_admitted_late_sibling",!Object.hasOwn(plan.targets,"P196.NeutralNineCap.EightBulkPhaseFifteenLatePredecessors")&&!Object.hasOwn(plan.modules,"P196.NeutralNineCap.EightBulkPhaseFifteenLatePredecessors"));
 A("actual_tool_hashes",receipt.data_validation.runtime.compiler.sha256===plan.compiler_sha256&&receipt.data_validation.runtime.checker.sha256===plan.checker_sha256);
 A("joblog_source_report",I.joblog.includes(source)&&I.joblog.includes("12401900..4ccc3d79")&&I.joblog.includes("51922977112_1/five_five"));
 A("joblog_artifact",I.joblog.includes("Artifact ID 17901683430")&&I.joblog.includes("c220b04d86e24fdff67b4fa8a0f1dc23c1cd587687a7fab826de863ca5beb4a5")&&I.joblog.includes("Final size is 130850911 bytes"));
 return{checks:C,outcomes,summary:{original_completed_targets:7,original_failed_targets:0,original_blocked_targets:0,original_prints:22,strict_stages:21,old_input_pairs:373,old_members:746,old_raw_metadata_bytes:oldBytes,controls:1291,text_records_decoded:71,text_bytes_decoded:1390582,new_pair_records_preserved_encoded:14,new_pair_raw_bytes_deferred:5008829,new_source_or_object_raw_decodes:0,old_binary_decodes:0,all_new_raw_verification_owner:"root"}};
};
