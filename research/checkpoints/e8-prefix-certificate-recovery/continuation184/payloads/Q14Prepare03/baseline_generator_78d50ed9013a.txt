(function GenerateFourteenBoundarySource03Preparation(B,C,N,H,G,P){
 const clone=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n",pin=x=>G.textPin(typeof x==="string"?x:json(x));
 const rename=s=>C.identity_groups.reduce((v,g)=>v.split(g.before).join(g.after),s);
 const walk=x=>typeof x==="string"?rename(x):Array.isArray(x)?x.map(walk):x&&typeof x==="object"?Object.fromEntries(Object.entries(x).map(([k,v])=>[rename(k),walk(v)])):x;
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 if(!eq(pin(B.validation),C.baseline_validation_function_pin)||!eq(pin(N.validation),C.current_validation_function))throw Error("exact validation bodies");
 const outer=walk(clone(B.outer)),proof=walk(clone(B.proof_plan)),stat=walk(clone(B.static));
 const target=N.descriptor.targets[0],targetBinding=Object.fromEntries(Object.keys(Object.values(B.proof_plan.modules)[0]).map(k=>[k,target[k]]));
 proof.target_order=[C.names.module];proof.modules={[C.names.module]:targetBinding};proof.scope.per_source_dependency_counts={[C.names.module]:105};
 const stage=proof[C.names.stage],staging=outer.staging;
 staging.source_modules=staging.target_order=[C.names.module];staging.per_source_project_dependency_counts={[C.names.module]:105};
 for(const [k,oldpin] of Object.entries(B.outer.staging)){
  if(oldpin&&typeof oldpin==="object"&&!Array.isArray(oldpin)&&C.bundle_source_pins[oldpin.path]){
   staging[rename(k)]={path:rename(oldpin.path),...C.bundle_source_pins[oldpin.path]};
  }
 }
 staging.evidence_copies=B.outer.staging.evidence_copies.map(item=>{const p=C.bundle_source_pins[item.bundle_path];return{...walk(item),...(p?{sha256:p.sha256,bytes:p.bytes}:{})};});
 for(const k of ["current_source_review","current_source_checks","current_source_whole_checks","current_source_root_adoption"]){
  stage[k]=staging[k.replace(/^current_/,"")];
 }
 stage.source_control_installations=staging.source_control_bindings;
 const fixedOldEvidence=clone(B.proof_plan.evidence.slice(0,465)),fixedOldSupport=clone(B.proof_plan.support_files.slice(0,21));
 proof.evidence=[...fixedOldEvidence,...[...staging.evidence_copies,...staging.actual_metadata].map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes}))];
 proof.support_files=[...fixedOldSupport,...staging.source_control_bindings.map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes}))];
 if(proof.evidence.length!==484||proof.support_files.length!==30||staging.evidence_copies.length!==16||staging.actual_metadata.length!==3)throw Error("evidence order/count");
 const proofPin=pin(proof);
 stat.bundle_files=B.static.bundle_files.map(item=>{
  const p=item.path==="bundle/proof_plan.json"?proofPin:item.path.startsWith("bundle/source/")?C.source.source:C.bundle_source_pins[item.path.slice(7)];
  return{...walk(item),...(p?{sha256:p.sha256,bytes:p.bytes}:{})};
 });
 stat.bundle_bytes=stat.bundle_files.reduce((n,x)=>n+x.bytes,0);
 const staticPin=pin(stat);staging.proof_plan={...staging.proof_plan,sha256:proofPin.sha256,bytes:proofPin.bytes};staging.static_inputs={...staging.static_inputs,sha256:staticPin.sha256,bytes:staticPin.bytes};
 const de=P.editor(B.driver);de.replace("complete exact reviewed source validation adapter",B.validation,N.validation,1);
 for(const g of C.identity_groups)if(de.get().includes(g.before))de.replace(g.label,g.before,g.after);
 for(const [name,value] of Object.entries({HELPERS:outer.helpers,STATIC_INPUTS:staging.static_inputs,STAGING:staging,BUNDLE_BINDINGS:stat.bundle_files,TARGET_ORDER:proof.target_order,TARGET_BINDINGS:proof.modules,EXPECTED_COUNTS:proof.target_counts,EXPECTED_SCOPE:proof.scope,SOURCE_CONTROL_BINDINGS:staging.source_control_bindings})){
  const old=P.assignment(de.get(),name).text,now=P.py(value);if(old!==now)de.replace("complete constant "+name,old,now,1);
 }
 const driver=de.get(),driverPin=pin(driver);outer.runner={...outer.runner,sha256:driverPin.sha256,bytes:driverPin.bytes};
 const outerPin=pin(outer),we=P.editor(B.workflow);
 for(const g of C.identity_groups)if(we.get().includes(g.before))we.replace(g.label,g.before,g.after);
 we.replace("FIRST SOURCE03 preparation workflow title","source preparation 01","source preparation 02",1);
 const digestPairs=[[pin(B.driver),driverPin,"driver"],[pin(B.outer),outerPin,"outer"]];
 for(const [before,after,label] of digestPairs){
  if(we.get().includes(before.sha256))we.replace(label+" digest",before.sha256,after.sha256);
  if(before.bytes!==after.bytes&&we.get().includes(String(before.bytes)))we.replace(label+" byte length",String(before.bytes),String(after.bytes));
 }
 const workflow=we.get(),dg=de.finish().groups,wg=we.finish().groups;
 if(P.apply(B.driver,dg)!==driver||P.apply(driver,dg,true)!==B.driver||P.apply(B.workflow,wg)!==workflow||P.apply(workflow,wg,true)!==B.workflow)throw Error("whole executable inverse");
 const json_inverses={};
 for(const [k,v] of Object.entries({outer,proof_plan:proof,static:stat,descriptor:N.descriptor,required105:N.required105,input_bindings:N.input_bindings})){
  json_inverses[k]={before:pin(B[k]),after:pin(v),groups:P.jsonDelta(B[k],v)};
 }
 return{driver,workflow,outer,proof_plan:proof,static:stat,descriptor:N.descriptor,required105:N.required105,input_bindings:N.input_bindings,pins:{driver:driverPin,workflow:pin(workflow),outer:outerPin,proof_plan:proofPin,static:staticPin,descriptor:pin(N.descriptor),required105:pin(N.required105),input_bindings:pin(N.input_bindings)},driver_groups:dg,workflow_groups:wg,json_inverses,counts:{bundle_files:stat.bundle_files.length,evidence_copies:staging.evidence_copies.length,actual_metadata:staging.actual_metadata.length,source_controls:staging.source_control_bindings.length,total_staging_writes:staging.fresh_write_count}};
})