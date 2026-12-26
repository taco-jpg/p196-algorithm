async function assembleRemaining03Controls(){
const P=eval("("+load("p196_put_raw_helper")+")"),H=eval("("+load("p196_hash_utf8_function")+")");
const copy=x=>JSON.parse(JSON.stringify(x)),dump=x=>JSON.stringify(x,null,2)+"\n",same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pkg="research/ci/d13_inherited_codecs_remaining",binary="P196.UniformSixRelaxationProbe.FiniteBinaryLastIntervalCodec";
const rt=load("remaining03_baseline_runtime"),base=load("remaining03_baseline_caller"),oldCaller=load("remaining03_baseline_caller_text");
const source=load("remaining03_source_identity"),oldSource=rt.artifacts["sources/P196/UniformSixRelaxationProbe/FiniteBinaryLastIntervalCodec.lean"];
const peer=load("binary03_root_peer_identity"),checks=[],changed={};
const ck=(id,pass)=>{checks.push({id,pass:!!pass});if(!pass)throw Error(id);};
const pin=(name,id)=>({path:pkg+"/"+name,...id});
async function emit(name,value){const raw=typeof value==="string"?value:dump(value);await P("remaining03_emit_"+name,raw);const id=pin(name,load("remaining03_emit_"+name+"_identity"));changed[name]=id;return id;}
function delta(name,a,b,before,after){const at=a.indexOf(before);ck(name+"_unique",at>=0&&a.indexOf(before,at+1)<0);ck(name+"_forward",a.slice(0,at)+after+a.slice(at+before.length)===b);ck(name+"_inverse",b.slice(0,at)+before+b.slice(at+after.length)===a);return{name,original:{...H(a)},current:{...H(b)},edit_groups:[{original_start:at,original_end:at+before.length,current_start:at,current_end:at+after.length,before,after}],forward_exact:true,inverse_exact:true};}
const historical={
 "history/faf1222f/gate.py":rt.artifacts["gate.py"],
 "history/faf1222f/workflow.yml":rt.artifacts["workflow.yml"],
 "history/faf1222f/source_pins_remaining.json":load("remaining03_baseline_caller_identity"),
 "history/faf1222f/CONTROLLER_DELTA.json":rt.artifacts["CONTROLLER_DELTA.json"],
 "history/faf1222f/SOURCE_MANIFEST.json":rt.artifacts["SOURCE_MANIFEST.json"],
 "history/faf1222f/STATIC.json":rt.artifacts["STATIC.json"],
 "history/faf1222f/SYNTAX.json":rt.artifacts["SYNTAX.json"],
 "history/faf1222f/FiniteBinaryLastIntervalCodec_SOURCE02.lean":oldSource,
 "history/faf1222f/binary_source02_peer.json":rt.artifacts["source_peers/binary.json"],
 "history/faf1222f/FULL_INTAKE.json":load("remaining03_original_failure_identity"),
 "history/faf1222f/INTAKE_HANDOFF.json":{blob:"6634c9d583d4784ec41a2c1d6b19932071cd083c",sha256:"18ed827f0f67055792ae904de2ae4eb06af08d82a1228494c665ae3db14bbc06",bytes:3383},
 "source_history/BINARY_SOURCE03_DELTA.json":load("remaining03_source_delta_identity"),
 "source_peers/binary.json":peer,
 "sources/P196/UniformSixRelaxationProbe/FiniteBinaryLastIntervalCodec.lean":source
};
for(const [name,id]of Object.entries(historical))changed[name]=pin(name,{blob:id.blob,sha256:id.sha256,bytes:id.bytes});
const oldManifest=load("remaining03_base_SOURCE_MANIFEST.json"),manifest=copy(oldManifest);
ck("binary_first_manifest_component",manifest.components[0].module===binary);
manifest.components[0].source=source;manifest.components[0].existing_source_peer=peer;
manifest.components[0].status="SOURCE03_REPAIR_PEER_PASS_NATIVE_PENDING";
manifest.source03_adoption={source,root_peer:peer,exact_delta:load("remaining03_source_delta_identity"),prior_source:oldSource,original_failed_receipt:"d15ec9c5a6399cd217002736769a6477354405da",original_failure:load("remaining03_original_failure_identity"),unchanged_other_three_sources:true};
const manifestPin=await emit("SOURCE_MANIFEST.json",manifest);
const gate0=load("remaining03_base_gate.py_text"),gate=gate0.replace(oldSource.sha256,source.sha256);
ck("gate_single_source_pin",gate0.split(oldSource.sha256).length===2);
const gatePin=await emit("gate.py",gate);
const gateDelta=delta("gate.py",gate0,gate,oldSource.sha256,source.sha256);
const controlDelta=await emit("CONTROLLER_DELTA.json",{schema:"p196-codecs-remaining-source03-controller-delta.v1",basis_runtime:load("remaining03_baseline_runtime_identity"),parts:[gateDelta,...["make_report.py","publish_lane.py","restore_accepted547.py"].map(name=>({name,original:rt.artifacts[name],current:rt.artifacts[name],edit_groups:[],forward_exact:true,inverse_exact:true}))],proof_routines_unchanged:true,resource_limits_unchanged:true,validator_unchanged:true,native_calls:0,ref_actions:0});
const c=copy(base);c.parent_commit="d15ec9c5a6399cd217002736769a6477354405da";c.original_source_commit="faf1222f63ad1d84a856fc5bdf02aead4f4c4199";
c.targets[binary].source_blob=source.blob;c.targets[binary].source_sha256=source.sha256;c.targets[binary].source_bytes=source.bytes;
c.files[c.targets[binary].source]={sha256:source.sha256,bytes:source.bytes};
c.controller_sha256=gatePin.sha256;
c.source_split.version="binary-source03-plus-original-unstarted3";c.source_split.source_manifest=manifestPin;
c.current_source_factoring.source_peers[0]=changed["source_peers/binary.json"];c.current_source_factoring.controller_delta=controlDelta;
c.scope=base.scope.replaceAll("Binary SOURCE02","Binary SOURCE03");
c.original_remaining4_attempt={source_commit:"faf1222f63ad1d84a856fc5bdf02aead4f4c4199",run_id:51886585074,job_id:160418076020,receipt_commit:"d15ec9c5a6399cd217002736769a6477354405da",status:"failed",new_accepted_modules:0,failed_module:binary,unstarted_modules:c.target_order.slice(1),full_intake:changed["history/faf1222f/FULL_INTAKE.json"],source02_preserved:true,guard_not_reset:true};
for(const row of Object.values(changed))c.public_files[row.path]={sha256:row.sha256,bytes:row.bytes};
ck("status_exact",c.status==="PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT");
ck("module547_unchanged",same(c.modules,base.modules)&&Object.keys(c.modules).length===547);
ck("context547_unchanged",same(c.accepted_context,base.accepted_context));
ck("target_order_unchanged",same(c.target_order,base.target_order)&&c.target_order.length===4);
ck("twenty_endpoints_unchanged",c.target_order.reduce((n,m)=>n+c.targets[m].endpoints.length,0)===20&&c.target_order.every(m=>same(c.targets[m].endpoints,base.targets[m].endpoints)));
ck("other3_exact",c.target_order.slice(1).every(m=>same(c.targets[m],base.targets[m])));
ck("one_current_source_file_changed",Object.keys(c.files).length===1278&&Object.keys(base.files).filter(n=>!same(base.files[n],c.files[n])).join()===c.targets[binary].source);
ck("all_accepted_files_exact",Object.values(c.modules).every(row=>["source","object"].every(k=>same(base.files[row[k]],c.files[row[k]]))));
ck("no_current_target_accepted",c.target_order.every(m=>!c.modules[m]));
ck("closure150_unchanged",c.target_reachable_project_dependency_count===150&&same(c.target_reachable_project_dependencies,base.target_reachable_project_dependencies));
ck("helper_exact",same(c.restoration_helper,base.restoration_helper)&&same(c.copy_plan,base.copy_plan));
ck("runtime_identity_exact",["expected_compiler_sha256","expected_checker_sha256","checker_source_commit"].every(k=>c[k]===base[k]));
const caller=await emit("source_pins_remaining.json",c),newCaller=dump(c);
const workflow0=load("remaining03_base_workflow.yml_text");
let workflow=workflow0;
const replacements=[[load("remaining03_baseline_caller_identity").sha256,caller.sha256],[rt.artifacts["CONTROLLER_DELTA.json"].sha256,controlDelta.sha256]];
const edits=[];
for(const[before,after]of replacements){const at=workflow.indexOf(before);ck("workflow_unique_"+at,at>=0&&workflow.indexOf(before,at+1)<0);edits.push({original_start:at,original_end:at+before.length,current_start:at,current_end:at+after.length,before,after});workflow=workflow.slice(0,at)+after+workflow.slice(at+before.length);}
edits.sort((a,b)=>a.original_start-b.original_start);
let inverse=workflow;for(const e of edits.slice().reverse())inverse=inverse.slice(0,e.current_start)+e.before+inverse.slice(e.current_end);
ck("workflow_two_hash_inverse",inverse===workflow0&&edits.length===2);
const workflowPin=await emit("workflow.yml",workflow);
const workflowDelta=await emit("WORKFLOW_DELTA.json",{schema:"p196-codecs-remaining-source03-workflow-delta.v1",original:rt.artifacts["workflow.yml"],current:workflowPin,edit_groups:edits,forward_exact:true,inverse_exact:true});
const ops=[];
function diff(a,b,path=[]){if(a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b)){const remaining=Object.keys(a);for(const k of Object.keys(a)){if(!(k in b)){ops.push({op:"remove",path:[...path,k],index:remaining.indexOf(k),before:a[k]});remaining.splice(remaining.indexOf(k),1);}else diff(a[k],b[k],[...path,k]);}for(const k of Object.keys(b))if(!(k in a))ops.push({op:"add",path:[...path,k],index:Object.keys(b).indexOf(k),after:b[k]});}else if(!same(a,b))ops.push({op:"replace",path,before:a,after:b});}
function apply(doc,op,reverse){let par=doc;for(const k of op.path.slice(0,-1))par=par[k];const k=op.path.at(-1),kind=reverse?{add:"remove",remove:"add",replace:"replace"}[op.op]:op.op;if(kind==="replace"){ck("caller_operation_"+checks.length,same(par[k],op[reverse?"after":"before"]));par[k]=copy(op[reverse?"before":"after"]);}else if(kind==="remove"){ck("caller_remove_"+checks.length,same(par[k],op[reverse?"after":"before"]));delete par[k];}else{ck("caller_insert_absent_"+checks.length,!(k in par));const entries=Object.entries(par);entries.splice(op.index,0,[k,copy(op[reverse?"before":"after"])]);for(const key of Object.keys(par))delete par[key];Object.assign(par,Object.fromEntries(entries));}}
diff(base,c);const f=copy(base),inv=copy(c);for(const op of ops)apply(f,op,false);for(const op of ops.slice().reverse())apply(inv,op,true);
ck("caller_forward_byte_exact",dump(f)===newCaller);ck("caller_inverse_byte_exact",dump(inv)===oldCaller);
const pinsDelta=await emit("PINS_DELTA.json",{schema:"p196-codecs-remaining-source03-caller-delta.v1",original:load("remaining03_baseline_caller_identity"),current:caller,operations:ops,operation_count:ops.length,forward_exact:true,inverse_exact:true});
const routines=["sha","utc","atomic","query","imports","run","audit_axioms","download_pinned_artifact","verify_input_files","run_targets"];
const ftext=(s,name)=>{const a=s.indexOf("\ndef "+name+"(");if(a<0)throw Error("function "+name);const b=s.indexOf("\ndef ",a+1);return s.slice(a,b<0?s.length:b);};
const routinePins={};for(const n of routines){ck("unchanged_proof_"+n,ftext(gate0,n)===ftext(gate,n));routinePins[n]=H(ftext(gate,n));}
const changedOldPublic=Object.keys(base.public_files).filter(p=>!same(base.public_files[p],c.public_files[p]));
ck("exact_five_existing_public_pins_changed",changedOldPublic.length===5&&changedOldPublic.every(p=>[pkg+"/gate.py",pkg+"/SOURCE_MANIFEST.json",pkg+"/CONTROLLER_DELTA.json",pkg+"/source_peers/binary.json",c.targets[binary].public_source_path].includes(p)));
ck("all_other_public_pins_exact",Object.keys(base.public_files).every(p=>changedOldPublic.includes(p)||same(base.public_files[p],c.public_files[p])));
ck("current_output_unchanged",workflow.includes("d13-inherited-codecs-remaining-$P196_LANE")&&gate.includes("'d13-inherited-codecs-remaining-' + lane"));
ck("workflow_old_report_publisher_hashes_retained",["make_report.py","publish_lane.py"].every(n=>workflow.includes(rt.artifacts[n].sha256)));
ck("source03_inverse_exact",(()=>{const d=load("remaining03_source_delta"),s=load("remaining03_source_text"),e=d.regions[0];return s.slice(0,e.char_offset)+e.before+s.slice(e.char_offset+e.after.length)===load("remaining03_base_sources/P196/UniformSixRelaxationProbe/FiniteBinaryLastIntervalCodec.lean_text");})());
const syntax=await emit("SYNTAX.json",{schema:"p196-source03-syntax-preservation.v1",status:"SYNTAX_PRESERVED_BY_EXACT_HASH_LITERAL_SUBSTITUTIONS",previous_syntax:rt.artifacts["SYNTAX.json"],gate_changes:"One 64-character hexadecimal source-pin string only.",workflow_changes:"Two 64-character hexadecimal digest strings only.",unchanged:["make_report.py","publish_lane.py","restore_accepted547.py"],fresh_parser_invocations:0,host_status:"offline",qualification:"No new local parser or Lean acceptance is claimed. Every non-literal executable byte is preserved."});
const counts={accepted_modules:547,accepted_files:1274,input_files:1278,reachable_accepted:150,targets:4,audits:20,old_public_pins:Object.keys(base.public_files).length,current_public_pins:Object.keys(c.public_files).length};
const staticPin=await emit("STATIC.json",{schema:"p196-codecs-remaining-source03-static.v1",status:"PASS_NATIVE_UNINVOKED",checks,passed:checks.length,failed:0,proof_routines:routinePins,counts,source_peer:peer,unchanged_restorer:rt.artifacts["restore_accepted547.py"],prior_independent_controls_peer:{blob:"ed8fad5ff5a339d98ebf55d1932e3419f866d6e2",sha256:"ae1d3ea3d4e516c139d2491a5e6685b6d03f40609f7a05a9ac28a7a656deeee2",bytes:3277,checks:10551},current_source_change_groups:1,current_gate_change_groups:1,current_workflow_change_groups:2,caller_operations:ops.length,changed_old_public_paths:changedOldPublic,scope:{native_calls:0,restoration_calls:0,decoder_calls:0,accepted_proof_calls:0,ref_actions:0}});
const artifacts={...rt.artifacts,...changed};
const runtime={schema:"p196-codecs-remaining-source03-runtime.v1",status:"FROZEN_DERIVATIVE_PENDING_ROOT_REVIEW",package:pkg,branch:rt.branch,lane:rt.lane,parent_receipt:"d15ec9c5a6399cd217002736769a6477354405da",parent_tree:"e4bd9c662bb94894c0c35268f09e3a7e8cbee662",target_order:c.target_order,counts,artifacts,source_peers:c.current_source_factoring.source_peers,accepted_context:c.accepted_context,unchanged_wrapper:rt.artifacts["restore_accepted547.py"],current_output:rt.current_output,original_output_roots:rt.original_output_roots,original_failure:load("remaining03_original_failure_identity"),root_source_peer:peer,native_calls:0,restoration_calls:0,ref_actions:0};
const runtimePin=await emit("RUNTIME_INDEX.json",runtime);
store("remaining03_controls_result",{package:pkg,counts,changed,caller,gate:gatePin,workflow:workflowPin,controller_delta:controlDelta,workflow_delta:workflowDelta,pins_delta:pinsDelta,syntax,static:staticPin,runtime:runtimePin});
store("remaining03_current_caller",c);store("remaining03_changed_artifacts",changed);store("remaining03_runtime",runtime);
return{runtime:runtimePin,caller,gate:gatePin,counts,checks:checks.length,caller_operations:ops.length,changed_artifacts:Object.keys(changed).length};
}
