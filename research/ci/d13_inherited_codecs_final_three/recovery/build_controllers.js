async function buildCodecsThreeControllers(){
 const P=eval("("+load("p196_put_raw_helper")+")"),H=eval("("+load("p196_hash_utf8_function")+")"),m=load("codecs_three_metadata"),oldrt=load("codecs_three_baseline_runtime");
 const parts={},checks=[];const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 function editFile(name,changes){
  const old=load("codecs_three_base_"+name+"_text");let s=old;const edits=[];
  for(const ch of changes){
   const count=s.split(ch.before).length-1;ck(name+":"+ch.name+":count",count===(ch.count??1));
   let from=0;for(let i=0;i<count;i++){const at=s.indexOf(ch.before,from);edits.push({name:ch.name,at,before:ch.before,after:ch.after});s=s.slice(0,at)+ch.after+s.slice(at+ch.before.length);from=at+ch.after.length;}
  }
  let f=old;for(const e of edits){ck(name+":"+e.name+":forward",f.slice(e.at,e.at+e.before.length)===e.before);f=f.slice(0,e.at)+e.after+f.slice(e.at+e.before.length);}ck(name+":forward_exact",f===s);
  let b=s;for(const e of [...edits].reverse()){ck(name+":"+e.name+":inverse",b.slice(e.at,e.at+e.after.length)===e.after);b=b.slice(0,e.at)+e.before+b.slice(e.at+e.after.length);}ck(name+":inverse_exact",b===old);
  parts[name]={original:oldrt.artifacts[name],current:H(s),edits,forward_exact:true,inverse_exact:true};return s;
 }
 const gateOld=load("codecs_three_base_gate.py_text"),mapLine=(name,value)=>({name,before:gateOld.split("\n").find(x=>x.startsWith(name+" = ")),after:name+" = "+JSON.stringify(value)});
 const targets=m.targets,order=m.target_order;
 const gateChanges=[
  {name:"header",before:'"""Four remaining inherited codecs; all547 accepted dependencies are copied only."""',after:'"""Three remaining inherited codecs; all548 accepted dependencies are copied only."""'},
  {name:"package",before:oldrt.package,after:m.package,count:gateOld.split(oldrt.package).length-1},
  {name:"context",before:oldrt.accepted_context.sha256,after:m.artifacts["CONTEXT548.json"].sha256},
  mapLine("TARGET_SOURCE_PINS",Object.fromEntries(order.map(n=>[n,targets[n].source_sha256]))),
  mapLine("TARGET_ENDPOINTS",Object.fromEntries(order.map(n=>[n,targets[n].endpoints]))),
  mapLine("TARGET_AUDIT_NAMESPACES",Object.fromEntries(order.map(n=>[n,targets[n].audit_namespace]))),
  mapLine("LANE_TARGETS",{remaining:order}),
  {name:"dependency_count",before:"c['verified_dependency_count'] == 547",after:"c['verified_dependency_count'] == 548"},
  {name:"output_prefix",before:"d13-inherited-codecs-remaining-",after:"d13-inherited-codecs-final-three-",count:gateOld.split("d13-inherited-codecs-remaining-").length-1},
  {name:"copy_runtime_name",before:"run_name='copy_only_accepted547'",after:"run_name='copy_only_accepted548'"},
  {name:"recovery_key",before:"accepted547_recovery=recovery",after:"accepted548_recovery=recovery"},
  {name:"preflight_count",before:"'verified_dependency_count': 547",after:"'verified_dependency_count': 548"}
 ];
 const gate=editFile("gate.py",gateChanges);
 const proofNames=["sha","utc","atomic","query","imports","run","audit_axioms","download_pinned_artifact","verify_input_files","run_targets"];
 const proofFunctions=proofNames.map(name=>{const slice=s=>{const start=s.indexOf("def "+name+"(");if(start<0)throw Error(name);const next=s.indexOf("\ndef ",start+1);return s.slice(start,next<0?s.length:next);};const a=slice(gateOld),b=slice(gate);ck("unchanged_proof_function:"+name,a===b);return {name,original:H(a),current:H(b),exact:a===b};});
 const reportOld=load("codecs_three_base_make_report.py_text");
 const report=editFile("make_report.py",[
  {name:"current_output",before:"d13-inherited-codecs-remaining-",after:"d13-inherited-codecs-final-three-"},
  {name:"report_prefix",before:"InheritedCodecsRemaining/",after:"InheritedCodecsFinalThree/"},
  {name:"package",before:oldrt.package,after:m.package},
  {name:"append_new_recovery",before:"'accepted547-recovery.json',",after:"'accepted547-recovery.json', 'accepted548-recovery.json',"}
 ]);
 const pub=editFile("publish_lane.py",[
  {name:"branch",before:oldrt.branch,after:m.branch},
  {name:"report_prefix",before:"InheritedCodecsRemaining/",after:"InheritedCodecsFinalThree/"},
  {name:"outcome_message",before:"Record actual four remaining codecs ",after:"Record actual three remaining codecs "},
  {name:"current_output",before:"d13-inherited-codecs-remaining-",after:"d13-inherited-codecs-final-three-"}
 ]);
 for(const [name,raw] of [["gate.py",gate],["make_report.py",report],["publish_lane.py",pub]]){
  await P("codecs_three_control_"+name,raw);
  const pin={path:m.package+"/"+name,...load("codecs_three_control_"+name+"_identity"),mode:"100644",role:"new_three_target_control"};
  m.artifacts[name]=pin;parts[name].current=pin;
 }
 const delta={schema:"p196-codecs-final-three-controller-delta.v1",status:"SOURCE_ONLY_UNINVOKED",baseline_source_commit:"58b9cdec240590ffa13eaddb446545c07533fcb8",current_parent:m.parent_receipt,files:parts,proof_functions:proofFunctions,resources_unchanged:{cpu_seconds:1200,wall_seconds:1210,address_space_bytes:8589934592,lean_threads:1,warnings_as_errors:true},checks,native_calls:0,helper_calls:0,object_decodes:0};
 await P("codecs_three_controller_delta",JSON.stringify(delta,null,2)+"\n");
 m.artifacts["CONTROLLER_DELTA.json"]={path:m.package+"/CONTROLLER_DELTA.json",...load("codecs_three_controller_delta_identity"),mode:"100644",role:"exact_controller_inverse"};
 store("codecs_three_metadata",m);store("codecs_three_controller_result",{parts,proof_functions:proofFunctions,checks:checks.length});
 return {artifacts:Object.fromEntries(["gate.py","make_report.py","publish_lane.py","CONTROLLER_DELTA.json"].map(n=>[n,m.artifacts[n]])),edit_counts:Object.fromEntries(Object.entries(parts).map(([n,p])=>[n,p.edits.length])),checks:checks.length,proof_functions:proofFunctions.length};
}
