function buildRemaining28Programs(){
 const I=load("r28:BASE_PROGRAM_INPUT"),cfg=load("r28:CONFIG"),old=I.config,patch=eval("("+load("r29z:EXACT_TEXT_PATCH_SOURCE")+")"),programs={},newOrder=load("r28:ORDER"),targets=load("r28:TARGETS"),ctx=load("r28:SELECTED426_pin"),hist=load("r28:HISTORICAL29_DISPATCH"),inventory=load("r28:SOURCE_INVENTORY_pin");
 const rep=(old,newv,label,all=false)=>({old,new:newv,label,all});
 const scope=[
 rep(old.guard,cfg.guard,"fresh native guard",true),
 rep("BOUND_EXACT_REMAINING29_GENERIC_SEVENTEEN_ZERO_SOURCE02_CALLER","BOUND_EXACT_REMAINING28_GENERIC_SEVENTEEN_OBSTRUCTION_SOURCE02_CALLER","current envelope scope",true)
 ];
 function make(role,replacements,basename){
  const b=I.programs[role].current,path=cfg.package+"/"+(basename||b.pin.path.split("/").pop());
  const v=patch("remaining28-"+role,b.pin,b.text,replacements,path);
  programs[role]={baseline:b,current:{pin:v.pin,text:v.text},delta:v.delta};
  return v;
 }
 function assignment(text,name){
  const label=name+" = ",pos=text.indexOf(label);
  if(pos<0)throw Error("Missing assignment "+name);
  let p=pos+label.length,depth=0,inString=false,escaped=false,end;
  if(!"[{".includes(text[p]))throw Error("Non JSON assignment "+name);
  for(let k=p;k<text.length;k++){
   const ch=text[k];if(inString){if(escaped)escaped=false;else if(ch==="\\")escaped=true;else if(ch==='"')inString=false;continue;}
   if(ch==='"'){inString=true;continue;}if(ch==="{"||ch==="[")depth++;if(ch==="}"||ch==="]"){depth--;if(depth===0){end=k+1;break;}}
  }
  const raw=text.slice(p,end);JSON.parse(raw);return{raw,value:JSON.parse(raw)};
 }
 const dual=make("selected_hosted_helper",[rep(old.copy_operation_id,cfg.copy_operation_id,"fresh selective Dual copy operation")]);
 const adjacent=make("selected_adjacent_helper",[rep(old.adjacent_copy_operation_id,cfg.adjacent_copy_operation_id,"fresh selective Adjacent copy operation"),rep(old.guard,cfg.guard,"fresh Adjacent guard")]);
 const pub=make("publication_helper",[
 ...scope,rep(I.inventory.pin.blob,inventory.blob,"current exact inventory"),
 rep(I.order_sha256,load("r28:ORDER_SHA"),"current compact target order"),
 rep("len(order) == 29 and len(set(order)) == 29","len(order) == 28 and len(set(order)) == 28","current28 envelope cardinality"),
 rep('value["endpoint_audit_count"] == 44','value["endpoint_audit_count"] == 41',"current41 envelope audits"),
 rep('"Remaining29 selection envelope mismatch"','"Remaining28 selection envelope mismatch"',"current selection diagnostic"),
 rep('sum(len(pins["targets"][n]["endpoints"]) for n in selections) == 44','sum(len(pins["targets"][n]["endpoints"]) for n in selections) == 41',"current41 caller audit validation"),
 rep("externally bound remaining29 order","externally bound remaining28 order","current selection diagnostic order"),
 rep('"selected_count": 29','"selected_count": 28',"current publication cardinality")
 ],"accepted_object_publication28_envelope.py");
 make("publication_preflight",[
 ...scope,rep(I.inventory.pin.blob,inventory.blob,"current exact inventory"),
 rep(I.order_sha256,load("r28:ORDER_SHA"),"current compact target order"),
 rep("len(order) == len(set(order)) == 29","len(order) == len(set(order)) == 28","current28 preflight count"),
 rep('envelope["endpoint_audit_count"] == 44','envelope["endpoint_audit_count"] == 41',"current41 preflight audits"),
 rep("accepted_object_publication29_envelope.py","accepted_object_publication28_envelope.py","current helper filename")
 ]);
 make("report",[
 ...scope,rep(old.output_prefix,cfg.output_prefix,"fresh output/report prefix",true),rep(old.package,cfg.package,"fresh source package"),
 rep("len(pins['target_order']) == 29","len(pins['target_order']) == 28","current28 report count"),
 rep("envelope['endpoint_audit_count'] == 44","envelope['endpoint_audit_count'] == 41","current41 envelope report count"),
 rep("for name in pins['target_order']) == 44","for name in pins['target_order']) == 41","current41 caller report count"),
 rep("accepted425-mixed-recovery.json","accepted426-mixed-recovery.json","current restoration report"),
 rep(I.programs.publication_helper.current.pin.sha256,pub.pin.sha256,"current actual publication helper SHA")
 ]);
 make("publisher",[
 rep(old.output_prefix,cfg.output_prefix,"fresh branch and report output identity",true),
 rep("Query22 remaining29 generic seventeen zero source02 verification","Query22 remaining28 generic seventeen obstruction source02 verification","fresh publication commit label")
 ]);
 const w=I.programs.wrapper.current.text;
 const addedMatch=w.match(/ADDED = set\((\[[\s\S]*?\])\)\n/);
 if(!addedMatch)throw Error("ADDED constant");
 const added=JSON.parse(addedMatch[1]);const acceptedModule=load("r29z:CALLER").target_order[0];
 if(added.includes(acceptedModule))throw Error("Already included accepted module");
 const newAdded=[...added,acceptedModule];
 const oldNew=assignment(w,"NEW");
 const groupStart=w.indexOf("    profile_pilot_groups = "),groupEnd=w.indexOf("    ordinary_inputs = publisher['Inputs']",groupStart);
 const oldSetup=w.slice(groupStart,groupEnd);
 let newSetup=oldSetup.replaceAll("PROFILE_PILOT_MODULES","REMAINING29_PREFIX1").replaceAll("PROFILE_PILOT","REMAINING29").replaceAll("profile_pilot","remaining29").replace("'dfdb414ceea7eceec75374e02f24087c41ade4f9'","'3df36e854f615e869a423bbf52ebbc0a069219ef'").replace("['original_dependency_count'] == 424","['original_dependency_count'] == 425").replace("['original_master_status'] == 'passed'","['original_master_status'] == 'failed'");
 const dispatchStart=w.indexOf("        if root == Path(PROFILE_PILOT_OUTPUT):"),dispatchEnd=w.indexOf("        return ordinary_inputs(root)",dispatchStart);
 const oldDispatch=w.slice(dispatchStart,dispatchEnd),newDispatch=oldDispatch.replaceAll("PROFILE_PILOT","REMAINING29").replaceAll("profile_pilot","remaining29");
 const constants=[
  `REMAINING29_INPUTS_SHA = '${hist.helper.sha256}'`,
  `REMAINING29_CALLER_SHA = '${hist.caller.sha256}'`,
  `REMAINING29_ENVELOPE_SHA = '${hist.envelope.sha256}'`,
  `REMAINING29_OUTPUT = '${hist.original_output}'`
 ].join("\n")+"\n";
 const wrapperReplacements=[
 rep("Copy-only425 after independent byte admission; exactly29 reviewed unstarted sources are new.","Copy-only426 after independent byte admission; exactly28 reviewed suffix sources are new.","current wrapper scope"),
 rep("CONTEXT_SHA = '"+I.context.sha256+"'","CONTEXT_SHA = '"+ctx.sha256+"'\nBASE425_SHA = '"+I.context.sha256+"'","current426 and preserved425 identities"),
 rep("DUAL_HELPER_SHA = '"+I.programs.selected_hosted_helper.current.pin.sha256+"'","DUAL_HELPER_SHA = '"+dual.pin.sha256+"'","current Dual helper SHA"),
 rep("ADJACENT_HELPER_SHA = '"+I.programs.selected_adjacent_helper.current.pin.sha256+"'","ADJACENT_HELPER_SHA = '"+adjacent.pin.sha256+"'","current Adjacent helper SHA"),
 rep('PUBLISHER_SHA = "'+I.programs.publication_helper.current.pin.sha256+'"','PUBLISHER_SHA = "'+pub.pin.sha256+'"',"current publication helper SHA"),
 rep("OBJECT_LIMIT = 32 * 1024**2",constants+"OBJECT_LIMIT = 32 * 1024**2","historical29 exact dispatch constants"),
 rep("ADDED = set("+addedMatch[1]+")","ADDED = set("+JSON.stringify(newAdded,null,2)+")","one admitted prefix module"),
 rep("NEW = "+oldNew.raw,"REMAINING29_PREFIX1 = set("+JSON.stringify([acceptedModule])+")\nNEW = "+JSON.stringify(newOrder,null,2),"exact28 order and admitted prefix"),
 rep("    context_raw = public(c['accepted_context'])\n","    context_raw = public(c['accepted_context'])\n    base425_raw = public(c['base425_context'])\n    assert digest(base425_raw) == BASE425_SHA\n    base425 = json.loads(base425_raw)\n    assert len(base425['modules']) == 425 and len(base425['files']) == 1030\n","preserved old425 input"),
 rep("assert ctx['modules'] == c['modules'] and len(ctx['modules']) == 425","assert ctx['modules'] == c['modules'] and len(ctx['modules']) == 426","current426 module count"),
 rep("assert len(ctx['files']) == 1030","assert len(ctx['files']) == 1032","current1032 accepted files"),
 rep(" - REMAINING33_PREFIX3 - PROFILE_PILOT_MODULES)"," - REMAINING33_PREFIX3 - PROFILE_PILOT_MODULES - REMAINING29_PREFIX1)","preserved base365 set equation"),
 rep("    assert set(ctx['modules']) == set(base424['modules']) | PROFILE_PILOT_MODULES","    assert set(base425['modules']) == set(base424['modules']) | PROFILE_PILOT_MODULES\n    assert not REMAINING29_PREFIX1 & set(base425['modules'])\n    assert set(ctx['modules']) == set(base425['modules']) | REMAINING29_PREFIX1","exact425-to426 union"),
 rep("base420, base421, base424):","base420, base421, base424, base425):","preserve every old425 row"),
 rep("Copy four originals and94 further hosted pairs, then2 local,2 selected Dual and1 selected Adjacent pair; stage29 new sources.","Copy four originals and95 further hosted pairs, then2 local,2 selected Dual and1 selected Adjacent pair; stage28 new sources.","current copy and source counts"),
 rep("len(c['accepted_after322_groups']) == 38","len(c['accepted_after322_groups']) == 39","current39 group count",true),
 rep(oldSetup,oldSetup+newSetup,"isolated original29 helper preflight"),
 rep(oldDispatch,oldDispatch+newDispatch,"isolated original29 Inputs dispatch"),
 rep("full425", "full426","current wrapper projection comment",true),
 rep("Stage only the29 reviewed unstarted sources","Stage only the28 reviewed suffix sources","current source staging comment"),
 rep("len(expected_files) == 1059","len(expected_files) == 1060","exact1032 plus28 staged map"),
 rep("EXACT_423_HOSTED_PLUS_2_LOCAL_PAIRS_RESTORED_NO_PROOF_CALLS","EXACT_424_HOSTED_PLUS_2_LOCAL_PAIRS_RESTORED_NO_PROOF_CALLS","current hosted count status"),
 rep("        'base424_context_sha256': digest(base424_raw),","        'base425_context_sha256': digest(base425_raw),\n        'base424_context_sha256': digest(base424_raw),","preserved425 digest evidence"),
 rep("        'profile_pilot_envelope_sha256': digest(profile_pilot_envelope_raw),","        'profile_pilot_envelope_sha256': digest(profile_pilot_envelope_raw),\n        'remaining29_inputs_sha256': digest(remaining29_inputs_raw),\n        'remaining29_envelope_sha256': digest(remaining29_envelope_raw),","historical29 helper evidence"),
 rep("'hosted_accepted_pairs': 423","'hosted_accepted_pairs': 424","current424 hosted result"),
 rep("accepted425-mixed-recovery.json","accepted426-mixed-recovery.json","current426 recovery filename")
 ];
 make("wrapper",wrapperReplacements,"restore_accepted426.py");
 const gate=I.programs.gate.current.text;
 const gateReplacements=[
 rep("Exactly29 reviewed unstarted targets; accepted425 dependencies are restored copy-only.","Exactly28 reviewed suffix targets; accepted426 dependencies are restored copy-only.","current gate scope"),
 rep(old.package,cfg.package,"fresh gate package"),
 rep("CONTEXT_SHA = '"+I.context.sha256+"'","CONTEXT_SHA = '"+ctx.sha256+"'","current426 identity"),
 rep("PUBLICATION_HELPER_SHA = '"+I.programs.publication_helper.current.pin.sha256+"'","PUBLICATION_HELPER_SHA = '"+pub.pin.sha256+"'","current publication helper"),
 rep(old.output_prefix,cfg.output_prefix,"fresh gate output identity",true),
 rep("c['verified_dependency_count'] == 425","c['verified_dependency_count'] == 426","current dependency count"),
 rep("accepted425_mixed_recovery=recovery","accepted426_mixed_recovery=recovery","current recovery field"),
 rep("'verified_dependency_count': 425","'verified_dependency_count': 426","current result dependency count")
 ];
 const maps={
 TARGET_SOURCE_PINS:Object.fromEntries(newOrder.map(n=>[n,targets[n].source_sha256])),
 TARGET_ENDPOINTS:Object.fromEntries(newOrder.map(n=>[n,targets[n].endpoints])),
 TARGET_AUDIT_NAMESPACES:Object.fromEntries(newOrder.map(n=>[n,targets[n].audit_namespace])),
 LANE_TARGETS:{chain:newOrder}
 };
 for(const [name,value] of Object.entries(maps))gateReplacements.push(rep(name+" = "+assignment(gate,name).raw,name+" = "+JSON.stringify(value,null,2),"exact current "+name));
 make("gate",gateReplacements);
 store("r28:PROGRAMS",programs);store("r28:PROGRAM_SUMMARY",Object.fromEntries(Object.entries(programs).map(([k,v])=>[k,{...v.current.pin,regions:v.delta.edits.length}])));
 return load("r28:PROGRAM_SUMMARY");
}