async function buildW12BoundControls(){
const rawPut=eval("("+load("p196_put_raw_helper")+")"),P=async(k,t)=>load(k+"_text")===t&&load(k+"_identity")?load(k+"_identity"):await rawPut(k,t),H=eval("("+load("p196_hash_utf8_function")+")");
const cp=x=>JSON.parse(JSON.stringify(x)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pkg=load("w12_bound_metadata").package,meta=load("w12_bound_metadata"),old=load("w12_unbound_caller");
const checks=[],ok=(name,v)=>{checks.push({name,pass:!!v});if(!v)throw Error(name);};
const rows=new Map(meta.rows.map(x=>[x.path,x])),artifacts={...meta.artifacts};
async function put(file,value,key){const raw=typeof value==="string"?value:JSON.stringify(value,null,2)+"\n",id=await P(key||"w12_bound_"+file.replace(/[^A-Za-z0-9]+/g,"_"),raw),pin={path:pkg+"/"+file,...id};artifacts[file]=pin;rows.set(pin.path,{...pin,mode:"100644"});return pin;}
function preserve(file,id){const pin={path:pkg+"/history/unbound/"+file,...id};rows.set(pin.path,{...pin,mode:"100644"});artifacts["history/unbound/"+file]=pin;return pin;}
preserve("source_pins_monitors.json",load("w12_unbound_caller_identity"));preserve("gate.py",load("w12_unbound_gate_identity"));preserve("restore_accepted550.py",load("w12_unbound_wrapper_identity"));preserve("workflow.yml",load("w12_unbound_workflow_identity"));
preserve("PREPARED.json",load("w12_unbound_prepared_identity"));preserve("HANDOFF.json",load("w12_unbound_handoff_identity"));preserve("RUNTIME_INDEX.json",load("w12_unbound_runtime_identity"));preserve("FILE_TABLE.json",load("w12_unbound_file_table_identity"));
const token="UNBOUND_ACTUAL_CONTEXT550_SHA256",changes=[];
const controls={};
for(const[k,file]of [["w12_unbound_wrapper","restore_accepted550.py"],["w12_unbound_gate","gate.py"]]){
const before=load(k+"_text");ok("one context token in "+file,before.split(token).length===2);
const at=before.indexOf(token),after=before.replace(token,meta.contextPin.sha256);ok("inverse "+file,after.replace(meta.contextPin.sha256,token)===before);
const pin=await put(file,after,k==="w12_unbound_gate"?"w12_bound_gate":"w12_bound_wrapper");controls[file]=pin;
changes.push({file,before:load(k+"_identity"),after:pin,edits:[{offset:at,before:token,after:meta.contextPin.sha256}],forward_exact:true,inverse_exact:true});
ok("all function bytes unchanged "+file,before.slice(before.indexOf("\ndef "))===after.slice(after.indexOf("\ndef ")));
}
const unchanged=["sha","utc","atomic","query","imports","run","audit_axioms","download_pinned_artifact","verify_input_files","run_targets"];
const delta={schema:"p196-w12-actual-context-control-binding-delta.v1",status:"PASS_TWO_IDENTITY_SUBSTITUTIONS_ONLY",baseline_runtime:load("w12_unbound_runtime_identity"),reviewed_wrapper_peer:load("w12_copy550_peer_identity"),actual_context:meta.contextPin,changes,report_unchanged:load("w12_unbound_report_identity"),publisher_unchanged:load("w12_unbound_publisher_identity"),original_controller_delta_unchanged:load("w12_unbound_runtime").controller,proof_functions_unchanged:unchanged,original_receipt_validator_bytes:8187,original_receipt_validator_changed:false,operations:{helper_calls:0,proof_calls:0,native_calls:0,object_decodes:0}};
const deltaPin=await put("CONTROL_BINDING_DELTA.json",delta,"w12_bound_control_delta");
const peerPin={path:pkg+"/source_peers/COPY550_UNBOUND_FRONTIER.json",...load("w12_copy550_peer_identity")};rows.set(peerPin.path,{...peerPin,mode:"100644"});artifacts["source_peers/COPY550_UNBOUND_FRONTIER.json"]=peerPin;
const metadataBuilderPin=await put("recovery/build_bound_metadata.js",load("w12_bind_metadata_builder")+"\n","w12_bind_metadata_builder_published");
const c=cp(old);c.status="PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT";c.verified_dependency_count=550;c.accepted_context=meta.contextPin;c.w12_core_acceptance=cp(meta.acceptance);c.copy_plan=meta.planPin;c.restoration_helper=controls["restore_accepted550.py"];c.controller_sha256=controls["gate.py"].sha256;
c.modules=cp(meta.context.modules);
const core=meta.acceptance.entry;for(const kind of ["source","object"])c.files[core[kind]]=cp(meta.context.files[core[kind]]);
c.target_reachable_project_dependencies=meta.reachable;c.target_reachable_project_dependency_count=149;c.pending_target_reachable_project_dependencies=[];
c.prospective_counts=cp(meta.counts);
c.scope="Three unchanged W12 monitor sources only. All550 actual accepted pairs, including the original SOURCE02 core output, are copy-only. This packet permits no old proof replay; native activation remains Root-owned.";
c.current_preparation={...c.current_preparation,status:"ACTUAL_CORE_BOUND_PREPARED_PENDING_ROOT_ACTIVATION",actual_core_handoff:load("w12_core_actual_handoff_identity"),actual_core_acceptance:meta.acceptancePin,context550:meta.contextPin,copy550_peer:load("w12_copy550_peer_identity"),control_binding_delta:deltaPin,actual_native_invocations:0,guard:null};
for(const row of rows.values()){c.public_files[row.path]={sha256:row.sha256,bytes:row.bytes};}
ok("caller module equality",same(c.modules,meta.context.modules));ok("550 modules and1283 inputs",Object.keys(c.modules).length===550&&Object.keys(c.files).length===1283);
ok("only three pending sources",same(c.target_order,old.target_order)&&same(c.targets,old.targets)&&Object.keys(c.targets).length===3);
ok("27 exact audit names",c.target_order.reduce((n,k)=>n+c.targets[k].endpoints.length,0)===27);
for(const[k,v]of Object.entries(old.modules))ok("old module exact "+k,same(v,c.modules[k]));
for(const[k,v]of Object.entries(old.files))ok("old input exact "+k,same(v,c.files[k]));
const allowedChanged=new Set([controls["gate.py"].path,controls["restore_accepted550.py"].path]);let oldPinsKept=0;
for(const[k,v]of Object.entries(old.public_files)){if(allowedChanged.has(k)){ok("expected prior current control "+k,!same(v,c.public_files[k]));}else{ok("old public pin exact "+k,same(v,c.public_files[k]));oldPinsKept++;}}
ok("same copied original caller",same(c.base547_original_caller,old.base547_original_caller));
ok("same prior accepted counts",same(c.base547_context,old.base547_context)&&same(c.known549_context,old.known549_context)&&same(c.original326_context,old.original326_context));
ok("no target overlaps accepted",c.target_order.every(n=>!c.modules[n]));
ok("no changed limits",same(c.expected_compiler_sha256,old.expected_compiler_sha256)&&same(c.expected_checker_sha256,old.expected_checker_sha256)&&c.dependency_compilation_permitted===false&&c.dependency_replay_repeated===false);
const ops=[],keyOrders=[];function diff(a,b,path=[]){if(same(a,b))return;if(a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b)){const ak=Object.keys(a),bk=Object.keys(b);if(ak.some(k=>!(k in b))||!same(ak.filter(k=>k in b),bk.filter(k=>k in a)))keyOrders.push({path,before:ak,after:bk});for(const k of Object.keys(a)){if(!(k in b))ops.push({path:[...path,k],before_exists:true,after_exists:false,before:a[k]});else diff(a[k],b[k],[...path,k]);}for(const k of Object.keys(b))if(!(k in a))ops.push({path:[...path,k],before_exists:false,after_exists:true,after:b[k]});}else ops.push({path,before_exists:true,after_exists:true,before:a,after:b});}
diff(old,c);
function apply(v,reverse){let out=cp(v);for(const op of reverse?[...ops].reverse():ops){const p=op.path;let parent=out;for(const k of p.slice(0,-1))parent=parent[k];const present=reverse?op.before_exists:op.after_exists,value=reverse?op.before:op.after;if(present)parent[p[p.length-1]]=cp(value);else delete parent[p[p.length-1]];}for(const item of [...keyOrders].sort((a,b)=>b.path.length-a.path.length)){const order=reverse?item.before:item.after;let parent=out;for(const k of item.path.slice(0,-1))parent=parent[k];const value=item.path.length?parent[item.path[item.path.length-1]]:out,reordered=Object.fromEntries(order.map(k=>[k,value[k]]));if(item.path.length)parent[item.path[item.path.length-1]]=reordered;else out=reordered;}return out;}
ok("caller ordered forward exact",JSON.stringify(apply(old,false),null,2)+"\n"===JSON.stringify(c,null,2)+"\n");
ok("caller ordered inverse original bytes",JSON.stringify(apply(c,true),null,2)+"\n"===load("w12_unbound_caller_text"));
const callerPin=await put("source_pins_monitors.json",c,"w12_bound_caller");
const pinsDelta={schema:"p196-w12-actual-binding-caller-delta.v1",status:"PASS",before:load("w12_unbound_caller_identity"),after:callerPin,operations:ops,object_key_orders:keyOrders,operation_count:ops.length,forward_exact:true,inverse_exact:true,old_modules_preserved:549,old_input_files_preserved:1281,old_public_pins_preserved:oldPinsKept,changed_existing_public_paths:[...allowedChanged],new_public_pin_count:Object.keys(c.public_files).length,actual_core_handoff:load("w12_core_actual_handoff_identity")};
const pinsDeltaPin=await put("PINS_BINDING_DELTA.json",pinsDelta,"w12_bound_pins_delta");
const oldWorkflow=load("w12_unbound_workflow_text"),oldSHA=load("w12_unbound_caller_identity").sha256;
ok("one workflow caller token",oldWorkflow.split(oldSHA).length===2);
const workflow=oldWorkflow.replace(oldSHA,callerPin.sha256);ok("workflow exact inverse",workflow.replace(callerPin.sha256,oldSHA)===oldWorkflow);
const workflowPin=await put("workflow.yml",workflow,"w12_bound_workflow");
const workflowDeltaPin=await put("WORKFLOW_BINDING_DELTA.json",{schema:"p196-w12-actual-binding-workflow-delta.v1",status:"PASS",before:load("w12_unbound_workflow_identity"),after:workflowPin,edits:[{offset:oldWorkflow.indexOf(oldSHA),before:oldSHA,after:callerPin.sha256}],forward_exact:true,inverse_exact:true,only_matrix_pins_digest_changed:true},"w12_bound_workflow_delta");
const report={schema:"p196-w12-actual-binding-controls-static.v1",status:"PASS_SOURCE_STATIC_NATIVE_UNINVOKED",counts:meta.counts,caller:callerPin,wrapper:controls["restore_accepted550.py"],gate:controls["gate.py"],control_delta:deltaPin,pins_delta:pinsDeltaPin,workflow:workflowPin,workflow_delta:workflowDeltaPin,original_wrapper_peer:load("w12_copy550_peer_identity"),checks,check_count:checks.length,all_pass:checks.every(x=>x.pass),unchanged_proof_functions:unchanged,native_calls:0,helper_calls:0,compiler_calls:0,object_decodes:0,ref_actions:0};
const staticPin=await put("BOUND_STATIC.json",report,"w12_bound_controls_static");
store("w12_bound_controls",{package:pkg,caller:c,callerPin,controls,controlDelta:deltaPin,pinsDelta:pinsDeltaPin,workflow:workflowPin,workflowDelta:workflowDeltaPin,static:staticPin,artifacts,rows:[...rows.values()],checks:checks.length,public_pins:Object.keys(c.public_files).length,operation_count:ops.length});
return{caller:callerPin,wrapper:controls["restore_accepted550.py"],gate:controls["gate.py"],workflow:workflowPin,static:staticPin,public_pins:Object.keys(c.public_files).length,caller_operations:ops.length,checks:checks.length,rows:rows.size};
}
