async function buildW12UnboundControls(){
 const P=eval("("+load("p196_put_raw_helper")+")"),H=eval("("+load("p196_hash_utf8_function")+")");
 const m=load("w12_cloud_metadata"),w=load("w12_cloud_wrapper_result"),base=load("remaining03_baseline_caller"),baseRt=load("remaining03_baseline_runtime"),pkg=m.package;
 const dump=x=>JSON.stringify(x,null,2)+"\n",copy=x=>JSON.parse(JSON.stringify(x));
 const checks=[],artifacts={...m.rows,"restore_accepted550.py":w.source,"WRAPPER_DELTA.json":w.delta},changes={};
 const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 async function emit(name,value){const raw=typeof value==="string"?value:dump(value);if(load("w12_control_"+name+"_text")!==raw)await P("w12_control_"+name,raw);const p={path:pkg+"/"+name,...load("w12_control_"+name+"_identity")};artifacts[name]=p;return p;}
 function transform(name,original,ops){
   let s=original; const edits=[];
   for(const op of ops){const [label,before,after]=op;let at=s.indexOf(before);ck(name+"_"+label+"_present",at>=0);const initialCount=s.split(before).length-1;const count=op.length>3?initialCount:1;for(let k=0;k<count;k++){at=s.indexOf(before, k?at+after.length:0);ck(name+"_"+label+"_"+k,at>=0);edits.push({name:label,at,before,after});s=s.slice(0,at)+after+s.slice(at+before.length);}ck(name+"_"+label+"_declared_occurrences",initialCount===count);}
   let f=original;for(const e of edits){ck(name+"_"+e.name+"_forward",f.slice(e.at,e.at+e.before.length)===e.before);f=f.slice(0,e.at)+e.after+f.slice(e.at+e.before.length);}ck(name+"_forward_exact",f===s);
   let r=s;for(const e of [...edits].reverse()){ck(name+"_"+e.name+"_inverse",r.slice(e.at,e.at+e.after.length)===e.after);r=r.slice(0,e.at)+e.before+r.slice(e.at+e.after.length);}ck(name+"_inverse_exact",r===original);
   changes[name]={original:baseRt.artifacts[name],current:H(s),edit_groups:edits,forward_exact:true,inverse_exact:true};return s;
 }
 function count(s,x){return s.split(x).length-1;}
 function pythonValue(x){if(x===null)return"None";if(x===true)return"True";if(x===false)return"False";if(Array.isArray(x))return"["+x.map(pythonValue).join(", ")+"]";if(typeof x==="object")return"{"+Object.entries(x).map(([k,v])=>pythonValue(k)+": "+pythonValue(v)).join(", ")+"}";return JSON.stringify(x);}
 const oldpkg="research/ci/d13_inherited_codecs_remaining",oldprefix="d13-inherited-codecs-remaining-",newprefix="d13-seventeen-eight-twelve-monitors-";
 const oldGate=load("remaining03_base_gate.py_text"),gtops=[];
 const newHead='"""Three W12 monitor sources; accepted dependencies are copied only.\nThis preparation remains inert until actual scalar SOURCE02 acceptance is bound.\n"""';
 gtops.push(["header",'"""Four remaining inherited codecs; all547 accepted dependencies are copied only."""',newHead]);
 gtops.push(["package",oldpkg,pkg,count(oldGate,oldpkg)]);
 gtops.push(["context_sha",`CONTEXT_SHA = '${m.plan.base_context547.sha256}'`,"CONTEXT_SHA = 'UNBOUND_ACTUAL_CONTEXT550_SHA256'"]);
 for(const [name,value] of [
  ["TARGET_SOURCE_PINS",Object.fromEntries(m.order.map(n=>[n,m.targets[n].source_sha256]))],
  ["TARGET_ENDPOINTS",Object.fromEntries(m.order.map(n=>[n,m.targets[n].endpoints]))],
  ["TARGET_AUDIT_NAMESPACES",Object.fromEntries(m.order.map(n=>[n,m.targets[n].audit_namespace]))],
  ["LANE_TARGETS",{monitors:m.order}]]){
   const line=oldGate.split("\n").find(x=>x.startsWith(name+" = "));gtops.push([name,line,name+" = "+pythonValue(value)]);
 }
 gtops.push(["accepted_count","len(c['modules']) == c['verified_dependency_count'] == 547","len(c['modules']) == c['verified_dependency_count'] == 550"]);
 gtops.push(["output_prefix",oldprefix,newprefix,count(oldGate,oldprefix)]);
 gtops.push(["core_required","        assert c['status'] == 'PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT'","        assert c['status'] == 'PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT'\n        assert c['w12_core_acceptance'] is not None, 'Actual W12 SOURCE02 acceptance is unbound'"]);
 gtops.push(["copy_run_name","run_name='copy_only_accepted547'","run_name='copy_only_accepted550'"]);
 gtops.push(["recovery_field","accepted547_recovery=recovery","accepted550_recovery=recovery"]);
 gtops.push(["preflight_count","'verified_dependency_count': 547","'verified_dependency_count': 550"]);
 const gate=transform("gate.py",oldGate,gtops),gatePin=await emit("gate.py",gate);
 const proofNames=["sha","utc","atomic","query","imports","run","audit_axioms","download_pinned_artifact","verify_input_files","run_targets"];
 function fn(text,name){const start=text.indexOf("def "+name+"(");if(start<0)throw Error(name);const end=text.indexOf("\ndef ",start+4);return text.slice(start,end<0?text.length:end);}
 const functionPins={};for(const name of proofNames){const x=fn(oldGate,name),y=fn(gate,name);ck("proof_function_"+name,x===y);functionPins[name]=H(x);}
 const oldReport=load("remaining03_base_make_report.py_text"),reportOps=[
 ["lane","assert lane in ('remaining',)","assert lane in ('monitors',)"],
 ["output_prefix",oldprefix,newprefix,count(oldReport,oldprefix)],
 ["report_root","reports/research/InheritedCodecsRemaining/","reports/research/SeventeenEightTwelveMonitors/",count(oldReport,"reports/research/InheritedCodecsRemaining/")],
 ["package",oldpkg,pkg,count(oldReport,oldpkg)],
 ["recovery_record","'accepted547-recovery.json',","'accepted547-recovery.json', 'accepted550-recovery.json',"]];
 const report=transform("make_report.py",oldReport,reportOps),reportPin=await emit("make_report.py",report);
 const oldPublisher=load("remaining03_base_publish_lane.py_text"),pubOps=[
 ["branch","research/d13-inherited-codecs-remaining-ci","research/d13-seventeen-eight-twelve-monitors-ci",count(oldPublisher,"research/d13-inherited-codecs-remaining-ci")],
 ["lanes","('remaining',)","('monitors',)",count(oldPublisher,"('remaining',)")],
 ["report_root","reports/research/InheritedCodecsRemaining/","reports/research/SeventeenEightTwelveMonitors/",count(oldPublisher,"reports/research/InheritedCodecsRemaining/")],
 ["message","Record actual four remaining codecs ","Record actual W12 monitor "],
 ["output_prefix",oldprefix,newprefix,count(oldPublisher,oldprefix)]];
 const publisher=transform("publish_lane.py",oldPublisher,pubOps),publisherPin=await emit("publish_lane.py",publisher);
 for(const name of Object.keys(changes))changes[name].current=artifacts[name];
 const controller=await emit("CONTROLLER_DELTA.json",{schema:"p196-w12-three-target-controller-delta.v1",status:"UNBOUND_CORE_NOT_INVOKED",files:changes,unchanged_proof_functions:functionPins,source_targets:m.order,resource_limits:{cpu_seconds:1200,wall_seconds:1210,address_space_bytes:8*1024**3,threads:1,warning_as_error:true},no_runtime_invocation:true});
 const c=copy(base);
 c.schema="p196-w12-three-monitor-caller-unbound.v1";c.status="UNBOUND_ACTUAL_W12_SOURCE02_CORE_REQUIRED";c.branch=m.spec.branch;c.parent_commit=m.spec.parent_commit;c.original_source_commit=m.spec.parent_commit;c.lane="monitors";
 c.verified_dependency_count=549;c.modules=copy(m.context.modules);c.files=copy(m.context.files);
 c.target_order=copy(m.order);c.targets=copy(m.targets);
 for(const n of m.order){const t=c.targets[n];c.files[t.source]={sha256:t.source_sha256,bytes:t.source_bytes};}
 c.controller_sha256=gatePin.sha256;c.accepted_context=null;c.known549_context=m.contextPin;c.original326_context=m.plan.original_context326;c.base547_context=m.plan.base_context547;c.base547_original_caller=m.plan.base547_caller;c.base547_restoration_helper=m.plan.base547_helper;c.restoration_helper=w.source;c.copy_plan=m.planPin;c.pending_core_slot=m.slotPin;c.w12_core_acceptance=null;
 c.target_reachable_project_dependencies=Object.keys(m.closure).sort();c.target_reachable_project_dependency_count=c.target_reachable_project_dependencies.length;c.pending_target_reachable_project_dependencies=[m.slot.module];
 c.prospective_counts=m.counts;c.scope="Only three unchanged W12 monitor sources. Actual549 pairs are pinned; the scalar SOURCE02 receipt/object/context550 slot is explicitly unbound. No compiler, helper, query or formatter invocation is authorized by this inert packet.";
 c.historical_remaining4_target_order=copy(base.target_order);c.historical_remaining4_copy_plan=copy(base.copy_plan);c.historical_remaining4_source_split=copy(base.source_split);c.historical_remaining4_source_factoring=copy(base.current_source_factoring);
 c.source_split={new_target_order:m.order,strict_replay_audit_each:true,accepted_549_copy_only:true,core_source02_pending:true};delete c.current_source_factoring;
 c.current_preparation={status:"CORE_UNBOUND_SOURCE_ONLY",source02_core:m.slot.expected_source,source_peers:m.spec.source_peers,actual_native_invocations:0,guard:null};
 const addPublic=(p)=>{const b={sha256:p.sha256,bytes:p.bytes};if(c.public_files[p.path])ck("existing_public_identity_"+p.path,JSON.stringify(c.public_files[p.path])===JSON.stringify(b));else c.public_files[p.path]=b;};
 for(const p of Object.values(m.materials))addPublic(p);
 for(const p of Object.values(artifacts))addPublic(p);
 addPublic(m.plan.base547_caller);
 ck("old_public_pins_all_exact",Object.entries(base.public_files).every(([p,v])=>JSON.stringify(c.public_files[p])===JSON.stringify(v)));
 ck("actual_modules_549",Object.keys(c.modules).length===549);ck("actual_files_plus_three_sources",Object.keys(c.files).length===1281);ck("no_pending_core_in_accepted",!(m.slot.module in c.modules));ck("actual_core_binding_null",c.w12_core_acceptance===null&&c.accepted_context===null);ck("known_closure_148",c.target_reachable_project_dependency_count===148);
 const caller=await emit("source_pins_monitors.json",c);
 const oldWorkflow=load("remaining03_base_workflow.yml_text"),wfOps=[
 ["workflow_identity","research-d13-inherited-codecs-remaining-ci","research-d13-seventeen-eight-twelve-monitors-ci",count(oldWorkflow,"research-d13-inherited-codecs-remaining-ci")],
 ["branch","research/d13-inherited-codecs-remaining-ci","research/d13-seventeen-eight-twelve-monitors-ci",count(oldWorkflow,"research/d13-inherited-codecs-remaining-ci")],
 ["package",oldpkg,pkg,count(oldWorkflow,oldpkg)],
 ["checkpoint","research/checkpoints/d13-inherited-codecs-remaining/","research/checkpoints/d13-seventeen-eight-twelve-monitors/",count(oldWorkflow,"research/checkpoints/d13-inherited-codecs-remaining/")],
 ["lane","- lane: remaining","- lane: monitors"],
 ["caller_sha",load("remaining03_baseline_caller_identity").sha256,caller.sha256,count(oldWorkflow,load("remaining03_baseline_caller_identity").sha256)],
 ["output_prefix",oldprefix,newprefix,count(oldWorkflow,oldprefix)],
 ["hard_gate",'          c=json.loads(pinfile.read_text())','          c=json.loads(pinfile.read_text())\n          assert c["status"]=="PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT"\n          assert c["w12_core_acceptance"] is not None, "Actual W12 SOURCE02 acceptance is unbound"'],
 ["report_sha",baseRt.artifacts["make_report.py"].sha256,reportPin.sha256,count(oldWorkflow,baseRt.artifacts["make_report.py"].sha256)],
 ["publisher_sha",baseRt.artifacts["publish_lane.py"].sha256,publisherPin.sha256,count(oldWorkflow,baseRt.artifacts["publish_lane.py"].sha256)],
 ["controller_sha",baseRt.artifacts["CONTROLLER_DELTA.json"].sha256,controller.sha256,count(oldWorkflow,baseRt.artifacts["CONTROLLER_DELTA.json"].sha256)],
 ["step_name","Verify only the four remaining codec sources","Verify only the three W12 monitor sources"]];
 const workflow=transform("workflow.yml",oldWorkflow,wfOps),workflowPin=await emit("workflow.yml",workflow);
 changes["workflow.yml"].current=workflowPin;
 const workflowDelta=await emit("WORKFLOW_DELTA.json",{schema:"p196-w12-workflow-delta.v1",status:"UNBOUND_NOT_INSTALLED",...changes["workflow.yml"],destination_on_future_binding:".github/workflows/research-d13-seventeen-eight-twelve-monitors-ci.yml",actual_workflow_installed:false});
 const jsonOps=[];
 function diff(a,b,path=[]){if(JSON.stringify(a)===JSON.stringify(b))return;if(a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b)){for(const k of Object.keys(a))if(!(k in b))jsonOps.push({op:"remove",path:[...path,k],before:a[k]});for(const k of Object.keys(b))if(!(k in a))jsonOps.push({op:"add",path:[...path,k],after:b[k]});else diff(a[k],b[k],[...path,k]);}else jsonOps.push({op:"replace",path,before:a,after:b});}
 diff(base,c);
 function apply(o,ops,inverse){const v=copy(o);for(const op of inverse?[...ops].reverse():ops){let p=v;for(const k of op.path.slice(0,-1))p=p[k];const k=op.path.at(-1),act=inverse?({add:"remove",remove:"add",replace:"replace"}[op.op]):op.op;if(act==="remove")delete p[k];else p[k]=copy(inverse?op.before:op.after);}return v;}
 const canonical=o=>Array.isArray(o)?o.map(canonical):o&&typeof o==="object"?Object.fromEntries(Object.keys(o).sort().map(k=>[k,canonical(o[k])])):o;
 ck("caller_forward",JSON.stringify(canonical(apply(base,jsonOps,false)))===JSON.stringify(canonical(c)));ck("caller_inverse",JSON.stringify(canonical(apply(c,jsonOps,true)))===JSON.stringify(canonical(base)));
 const pinsDelta=await emit("PINS_DELTA.json",{schema:"p196-w12-caller-delta.v1",original:load("remaining03_baseline_caller_identity"),current:caller,operations:jsonOps,forward_semantically_exact:true,inverse_semantically_exact:true,old_public_entries_preserved:Object.keys(base.public_files).length,known_accepted_modules:549,prospective_modules:550,core_binding:null});
 const syntax=await emit("SYNTAX_STATUS.json",{status:"NATIVE_AND_PARSER_NOT_INVOKED_HOST_OFFLINE",basis:baseRt.artifacts["SYNTAX.json"]??null,source_transformation:"Exact forward/reverse text substitutions from the prior reviewed controls; new wrapper is source-only pending independent review and parse check.",javascript_builder_parsed:true,python_ast_invocations:0,yaml_parser_invocations:0,helpers:0,proofs:0,queries:0,formatters:0});
 const staticPin=await emit("STATIC.json",{status:"SOURCE_METADATA_CHECKS_PASS_CORE_UNBOUND",checks,check_count:checks.length,counts:{...m.counts,currently_bound_source_inputs:Object.keys(c.files).length,public_pins:Object.keys(c.public_files).length},ten_proof_functions_exact:functionPins,source_peers:m.spec.source_peers,core_slot:m.slotPin,proof_compilations:0,helper_calls:0,object_reads:0,object_decodes:0,actual_query_invocations:0,actual_formatter_invocations:0,python_parse_claim:false,native_activation:false});
 const result={package:pkg,artifacts,caller,wrapper:w.source,wrapper_delta:w.delta,gate:gatePin,report:reportPin,publisher:publisherPin,controller,workflow:workflowPin,workflow_delta:workflowDelta,pins_delta:pinsDelta,syntax,static:staticPin,checks:checks.length,ten_proof_functions:functionPins,json_operations:jsonOps.length,caller_data:c,counts:m.counts};
 store("w12_cloud_controls",result);return{caller,gate:gatePin,controller,workflow:workflowPin,checks:checks.length,json_operations:jsonOps.length,public_pins:Object.keys(c.public_files).length,actual_binding:null};
}
