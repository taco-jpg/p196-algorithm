(function GenerateFourteenPreparation04PrefixRepair(B,C,H,G,P){
  const clone=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n";
  const pin=x=>G.textPin(typeof x==="string"?x:json(x));
  const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
  const rename=s=>C.identity_groups.reduce((v,g)=>v.split(g.before).join(g.after),s);
  const walk=x=>typeof x==="string"?rename(x):Array.isArray(x)?x.map(walk):x&&typeof x==="object"?Object.fromEntries(Object.entries(x).map(([k,v])=>[rename(k),walk(v)])):x;
  for(const role of ["driver","workflow","outer","proof_plan","static","descriptor","required105","input_bindings"]){
    if(!eq(pin(B[role]),C.baseline_controls[role]))throw Error("exact baseline "+role);
  }
  const outer=walk(clone(B.outer)),proof=walk(clone(B.proof_plan)),stat=walk(clone(B.static)),descriptor=clone(B.descriptor);
  if(descriptor.source_revision!=="SOURCE04"||descriptor.preparation_sequence!==3||descriptor.first_for_this_source!==true)throw Error("baseline descriptor identity");
  descriptor.preparation_sequence=4;descriptor.first_for_this_source=false;
  const descriptorPin=pin(descriptor),staging=outer.staging;
  staging.closed_source_descriptor={...staging.closed_source_descriptor,...descriptorPin};
  staging.evidence_copies=staging.evidence_copies.map(item=>item.bundle_path===staging.closed_source_descriptor.path?{...item,sha256:descriptorPin.sha256,bytes:descriptorPin.bytes}:item);
  const stage=proof.fourteen_seventh_boundary_carry625_staging;
  stage.source_control_installations=clone(staging.source_control_bindings);
  proof.evidence=[...clone(B.proof_plan.evidence.slice(0,465)),...[...staging.evidence_copies,...staging.actual_metadata].map(item=>({path:item.path,sha256:item.sha256,bytes:item.bytes}))];
  proof.support_files=[...clone(B.proof_plan.support_files.slice(0,21)),...staging.source_control_bindings.map(item=>({path:item.path,sha256:item.sha256,bytes:item.bytes}))];
  if(proof.evidence.length!==484||proof.support_files.length!==30||staging.evidence_copies.length!==16||staging.actual_metadata.length!==3)throw Error("fixed evidence/support counts");
  if(!eq(proof.modules,B.proof_plan.modules)||!eq(proof.required_result_intake,B.proof_plan.required_result_intake)||!eq(proof.native_input,B.proof_plan.native_input))throw Error("unchanged mathematical/input constraints");
  const proofPin=pin(proof);
  stat.bundle_files=stat.bundle_files.map(item=>item.path==="bundle/proof_plan.json"?{...item,sha256:proofPin.sha256,bytes:proofPin.bytes}:item.path==="bundle/"+staging.closed_source_descriptor.path?{...item,sha256:descriptorPin.sha256,bytes:descriptorPin.bytes}:item);
  stat.bundle_bytes=stat.bundle_files.reduce((n,item)=>n+item.bytes,0);
  const staticPin=pin(stat);
  staging.proof_plan={...staging.proof_plan,sha256:proofPin.sha256,bytes:proofPin.bytes};
  staging.static_inputs={...staging.static_inputs,sha256:staticPin.sha256,bytes:staticPin.bytes};
  const de=P.editor(B.driver);
  for(const group of C.identity_groups)if(de.get().includes(group.before))de.replace(group.label,group.before,group.after);
  de.replace("sole allowlist repair: exact selected SOURCE04 prefix",'SOURCE_PREFIX = "'+C.repair.old_source_prefix+'"','SOURCE_PREFIX = "'+C.repair.new_source_prefix+'"',1);
  de.replace("current preparation descriptor sequence",'specification["preparation_sequence"] == 3','specification["preparation_sequence"] == 4',1);
  for(const [name,value] of Object.entries({HELPERS:outer.helpers,STATIC_INPUTS:staging.static_inputs,STAGING:staging,BUNDLE_BINDINGS:stat.bundle_files,TARGET_ORDER:proof.target_order,TARGET_BINDINGS:proof.modules,EXPECTED_COUNTS:proof.target_counts,EXPECTED_SCOPE:proof.scope,SOURCE_CONTROL_BINDINGS:staging.source_control_bindings})){
    const old=P.assignment(de.get(),name).text,now=P.py(value);
    if(old!==now)de.replace("complete exact constant "+name,old,now,1);
  }
  const driver=de.get(),driverPin=pin(driver);
  outer.runner={...outer.runner,sha256:driverPin.sha256,bytes:driverPin.bytes};
  const outerPin=pin(outer),we=P.editor(B.workflow);
  for(const group of C.identity_groups)if(we.get().includes(group.before))we.replace(group.label,group.before,group.after);
  we.replace("preparation04 workflow title","source preparation 03","source preparation 04",1);
  for(const [before,after,label] of [[pin(B.driver),driverPin,"driver"],[pin(B.outer),outerPin,"outer"]]){
    if(we.get().includes(before.sha256))we.replace(label+" full SHA256 guard",before.sha256,after.sha256);
    if(before.bytes!==after.bytes&&we.get().includes(String(before.bytes)))we.replace(label+" full byte-length guard",String(before.bytes),String(after.bytes));
  }
  const workflow=we.get(),dg=de.finish().groups,wg=we.finish().groups;
  if(P.apply(B.driver,dg)!==driver||P.apply(driver,dg,true)!==B.driver||P.apply(B.workflow,wg)!==workflow||P.apply(workflow,wg,true)!==B.workflow)throw Error("complete executable inverse");
  const outputs={driver,workflow,outer,proof_plan:proof,static:stat,descriptor,required105:clone(B.required105),input_bindings:clone(B.input_bindings)},json_inverses={};
  for(const role of ["outer","proof_plan","static","descriptor","required105","input_bindings"])json_inverses[role]={before:pin(B[role]),after:pin(outputs[role]),groups:P.jsonDelta(B[role],outputs[role])};
  return {...outputs,pins:Object.fromEntries(Object.entries(outputs).map(([role,value])=>[role,pin(value)])),driver_groups:dg,workflow_groups:wg,json_inverses,counts:{bundle_files:stat.bundle_files.length,evidence_copies:staging.evidence_copies.length,actual_metadata:staging.actual_metadata.length,source_controls:staging.source_control_bindings.length,total_staging_writes:staging.fresh_write_count}};
})
