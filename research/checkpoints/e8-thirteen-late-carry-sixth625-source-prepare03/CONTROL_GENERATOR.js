(function Q13Source02Preparation03Deriver(config,texts,H,G,D,X){
 const json=v=>JSON.stringify(v,null,2)+"\n",clone=v=>JSON.parse(JSON.stringify(v));
 const same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const need=(c,m)=>{if(!c)throw Error(m);};
 const input=role=>{const s=texts[role];need(typeof s==="string","complete input "+role);need(same(G.textPin(s),config.inputs[role]),"input pin "+role);return s;};
 const parse=role=>JSON.parse(input(role));
 for(const role of Object.keys(config.inputs))input(role);
 const pairs=config.identity_groups;
 function rename(value){
  if(typeof value==="string"){for(const pair of pairs)value=value.split(pair.before).join(pair.after);return value;}
  if(Array.isArray(value))return value.map(rename);
  if(value&&typeof value==="object")return Object.fromEntries(Object.entries(value).map(([k,v])=>[k,rename(v)]));
  return value;
 }
 const sourceAPI=parse("source_api"),sourcePin=config.inputs.source;
 need(sourceAPI.source.git_blob===sourcePin.git_blob,"current source API");
 const documents=Object.fromEntries(Object.entries(config.evidence_documents).map(([name,role])=>[name,{pin:config.inputs[role],text:input(role)}]));
 const evidence={...clone(config.evidence_capsule),documents};
 const evidenceText=json(evidence),evidencePin=G.textPin(evidenceText);
 const descriptor=clone(parse("baseline_descriptor"));
 const sourceRows=sourceAPI.own_declarations.filter(x=>x.kind==="theorem"&&x.private===false);
 need(sourceRows.length===2,"two public endpoints");
 for(const target of descriptor.targets){
  Object.assign(target,sourcePin);
  target.intended_types=target.intended_types.map(item=>{
   const declaration=sourceRows.find(x=>x.name===item.name);
   need(declaration&&declaration.header===item.source_header,"unchanged public header "+item.name);
   const start=declaration.start_utf16??declaration.start;
   need(typeof start==="number","source declaration offset");
   return{...item,start_utf16:start,type_end_utf16:start+declaration.header.lastIndexOf(":="),complete_header_computed_pin:G.textPin(declaration.header)};
  });
 }
 Object.assign(descriptor,{
  source_packet:config.inputs.source_packet,source_api:config.inputs.source_api,
  source_dependencies:config.inputs.source_dependencies,current_source_review:config.inputs.source_peer,
  current_source_checks:evidencePin,source_author_custody:config.inputs.source_author_custody,
  source_author_manifest:config.inputs.source_author_manifest,source_author_handoff:config.inputs.source_handoff,
  source_root_adoption:config.inputs.source_adoption,source_review_qualification:config.source_review_qualification
 });
 const descriptorText=json(descriptor),descriptorPin=G.textPin(descriptorText);
 const oldOuter=parse("baseline_outer"),outer=rename(oldOuter),stage=outer.staging;
 const selected={
  source_packet:config.inputs.source_packet,source_api:config.inputs.source_api,
  source_dependencies:config.inputs.source_dependencies,source_review:config.inputs.source_peer,
  source_checks:evidencePin,source_author_custody:config.inputs.source_author_custody,closed_source_descriptor:descriptorPin
 };
 for(const[key,pin]of Object.entries(selected)){need(stage[key],"stage binding "+key);stage[key]={...stage[key],...pin};}
 const bundlePins={"source/P196/NeutralNineCap/EightBulkThirteenLateCarry.lean":sourcePin};
 for(const[key,pin]of Object.entries(selected))bundlePins[stage[key].path]=pin;
 for(const item of stage.evidence_copies){const pin=bundlePins[item.bundle_path];if(pin){item.sha256=pin.sha256;item.bytes=pin.bytes;}}
 const oldPlan=parse("baseline_proof_plan"),plan=rename(oldPlan);
 for(const target of Object.values(plan.modules)){need(target.module===sourceAPI.module,"sole target module");target.sha256=sourcePin.sha256;target.bytes=sourcePin.bytes;}
 const st=plan.thirteen_late_carry_sixth625_staging;
 st.current_source_review=clone(stage.source_review);st.current_source_checks=clone(stage.source_checks);
 st.source_control_installations=clone(stage.source_control_bindings);st.actual_metadata=clone(stage.actual_metadata);
 plan.evidence=clone(oldPlan.evidence.slice(0,465)).concat([...stage.evidence_copies,...stage.actual_metadata].map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes})));
 plan.support_files=clone(oldPlan.support_files.slice(0,21)).concat(stage.source_control_bindings.map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes})));
 need(same(plan.evidence.slice(0,465),oldPlan.evidence.slice(0,465)),"original465 unchanged");
 need(same(plan.support_files,oldPlan.support_files),"original21 and all9 helper installation payloads unchanged");
 need(same(st.source_control_installations,stage.source_control_bindings),"all source control installation paths");
 const planText=json(plan),planPin=G.textPin(planText);
 stage.proof_plan.sha256=planPin.sha256;stage.proof_plan.bytes=planPin.bytes;
 const stat=rename(parse("baseline_static"));
 stat.bundle_files=stat.bundle_files.map(x=>{const rel=x.path.replace(/^bundle\//,""),p=rel==="proof_plan.json"?planPin:bundlePins[rel];return p?{...x,sha256:p.sha256,bytes:p.bytes}:x;});
 stat.bundle_bytes=stat.bundle_files.reduce((s,x)=>s+x.bytes,0);
 need(stat.bundle_file_count===16&&stat.bundle_files.length===16&&stat.maintenance_files.length===4,"unchanged bundle count");
 const staticText=json(stat),staticPin=G.textPin(staticText);
 stage.static_inputs.sha256=staticPin.sha256;stage.static_inputs.bytes=staticPin.bytes;
 const driverBefore=input("baseline_driver"),globals=X.globals(driverBefore),changes={};
 for(const[name,item]of Object.entries(globals)){if(!item.unparsed)changes[name]=rename(item.value);}
 Object.assign(changes,{STAGING:stage,STATIC_INPUTS:stage.static_inputs,BUNDLE_BINDINGS:stat.bundle_files,TARGET_BINDINGS:plan.modules,SOURCE_CONTROL_BINDINGS:stage.source_control_bindings,HELPERS:outer.helpers});
 const edit=D.editor(driverBefore);
 for(const[name,value]of Object.entries(changes)){if(!same(globals[name].value,value))edit.replace("current-global:"+name,globals[name].prefix+globals[name].raw,globals[name].prefix+D.py(value),1);}
 edit.replace("current-checkout-namespace",config.checkout_before,config.checkout_after,1);
 edit.replace("truthful-current-source-review-and-author-guard",input("baseline_guard"),input("current_guard"),1);
 const driver=edit.finish(),driverPin=G.textPin(driver.text);
 outer.runner.sha256=driverPin.sha256;outer.runner.bytes=driverPin.bytes;
 const outerText=json(outer),outerPin=G.textPin(outerText);
 const workflow=D.editor(input("baseline_workflow"));
 for(const pair of pairs){if(workflow.get().includes(pair.before))workflow.replace("identity:"+pair.label,pair.before,pair.after);}
 workflow.replace("exact-current-outer-sha256",config.inputs.baseline_outer.sha256,outerPin.sha256,1);
 const wf=workflow.finish(),workflowPin=G.textPin(wf.text);
 for(const[role,result]of [["driver",driver],["workflow",wf]]){
  const before=input("baseline_"+role);
  need(D.apply(before,result.groups)===result.text,"whole forward "+role);
  need(D.apply(result.text,result.groups,true)===before,"whole inverse "+role);
 }
 const outputTexts={evidence:evidenceText,descriptor:descriptorText,proof_plan:planText,static:staticText,driver:driver.text,outer:outerText,workflow:wf.text};
 const jsonPairs=[["descriptor","baseline_descriptor"],["proof_plan","baseline_proof_plan"],["static","baseline_static"],["outer","baseline_outer"],["evidence","baseline_evidence"]];
 function objectOrder(a,b,path=[]){
  if(!a||!b||typeof a!=="object"||typeof b!=="object"||Array.isArray(a)||Array.isArray(b))return[];
  const ak=Object.keys(a),bk=Object.keys(b),rows=JSON.stringify(ak)===JSON.stringify(bk)?[]:[{path,before_keys:ak,after_keys:bk}];
  for(const k of ak)if(Object.hasOwn(b,k))rows.push(...objectOrder(a[k],b[k],[...path,k]));
  return rows;
 }
 function restoreJSON(value,groups,orders,reverse){
  value=clone(value);
  for(const g of reverse?[...groups].reverse():groups){
   const present=reverse?g.before_present:g.after_present,v=reverse?g.before:g.after;
   if(!g.path.length){value=clone(v);continue;}
   let parent=value;for(const key of g.path.slice(0,-1))parent=parent[key];
   const key=g.path[g.path.length-1];if(present)parent[key]=clone(v);else delete parent[key];
  }
  const order=new Map(orders.map(r=>[JSON.stringify(r.path),reverse?r.before_keys:r.after_keys]));
  function walk(v,path=[]){
   if(Array.isArray(v))return v.map((x,i)=>walk(x,[...path,i]));
   if(!v||typeof v!=="object")return v;
   const keys=order.get(JSON.stringify(path))??Object.keys(v);
   need(same([...keys].sort(),Object.keys(v).sort()),"exact object order key set "+JSON.stringify(path));
   return Object.fromEntries(keys.map(k=>[k,walk(v[k],[...path,k])]));
  }
  return walk(value);
 }
 const jsonInverse=jsonPairs.map(([current,before])=>{
  const a=parse(before),b=JSON.parse(outputTexts[current]),groups=D.jsonDelta(a,b),object_order=objectOrder(a,b);
  need(json(restoreJSON(a,groups,object_order,false))===outputTexts[current],"whole JSON forward "+current);
  need(json(restoreJSON(b,groups,object_order,true))===input(before),"whole JSON reverse "+current);
  return{role:current,before:config.inputs[before],after:G.textPin(outputTexts[current]),groups,object_order};
 });
 const inverse={
  schema:"p196.e8-thirteen-late-carry-source-prepare03.exact-control-and-metadata-inverse.v1",
  status:"SOURCE02_PREPARATION_ONLY_NOT_EXECUTED",
  baseline:clone(config.baseline),current:Object.fromEntries(Object.entries(outputTexts).map(([k,v])=>[k,G.textPin(v)])),
  driver:{before:config.inputs.baseline_driver,after:driverPin,groups:driver.groups},
  workflow:{before:config.inputs.baseline_workflow,after:workflowPin,groups:wf.groups},
  JSON:jsonInverse,
  source_unchanged:sourcePin,accepted_input_unchanged:config.accepted_input,
  helper_algorithms_unchanged:true,resource_limits_unchanged:true,bundle_files:16,fresh_staging_writes:28,
  actions:{original:0,ownlog:0,compiler:0,checker:0,ref:0,runtime:0}
 };
 outputTexts.inverse=json(inverse);
 return{outputTexts,pins:Object.fromEntries(Object.entries(outputTexts).map(([k,v])=>[k,G.textPin(v)])),selected_bundle_pins:bundlePins,driver_groups:driver.groups.length,workflow_groups:wf.groups.length};
})
