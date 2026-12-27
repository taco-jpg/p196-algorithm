function verifyLeftSeamHeads(input,H,G) {
  const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
  const check=(name,pass,detail={})=>checks.push({name,result:pass?"PASS":"FAIL",detail});
  const pin3=x=>({git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes});
  const desc3=x=>({path:x.path,sha256:x.sha256,bytes:x.bytes});
  const body=pin=>{const s=typeof pin==="string"?pin:pin.git_blob;if(typeof input.bodies[s]!=="string")throw Error("Missing exact ordinary body "+s);return input.bodies[s]};
  const json=pin=>JSON.parse(body(pin));
  const count=(t,s)=>t.split(s).length-1;
  const functions=t=>{const matches=[...t.matchAll(/^def ([A-Za-z_][A-Za-z0-9_]*)\(/gm)];return matches.map((m,i)=>({name:m[1],signature:t.slice(m.index,t.indexOf("\n",m.index)),text:t.slice(m.index,i+1<matches.length?matches[i+1].index:t.length)}))};
  function constant(t,name) {
    const m=new RegExp("^"+name+" = ","m").exec(t);if(!m)throw Error("Constant missing "+name);
    let i=m.index+m[0].length,j=i,depth=0,q=false,esc=false;
    if(t[i]==="{"||t[i]==="["){
      for(;j<t.length;j++){const c=t[j];if(q){if(esc)esc=false;else if(c==="\\")esc=true;else if(c==='"')q=false;continue}if(c==='"'){q=true;continue}if(c==="{"||c==="[")depth++;else if(c==="}"||c==="]"){depth--;if(depth===0){j++;break}}}
    }else{j=t.indexOf("\n",i)}
    const raw=t.slice(i,j);let out="",pos=0; q=false;esc=false;
    while(pos<raw.length){const c=raw[pos];if(q){out+=c;pos++;if(esc)esc=false;else if(c==="\\")esc=true;else if(c==='"')q=false;continue}if(c==='"'){q=true;out+=c;pos++;continue}let changed=false;for(const [p,v] of [["True","true"],["False","false"],["None","null"]])if(raw.slice(pos,pos+p.length)===p&&!/[A-Za-z0-9_]/.test(raw[pos+p.length]||"")){out+=v;pos+=p.length;changed=true;break}if(!changed){out+=c;pos++}}
    return JSON.parse(out);
  }
  const inv=json(input.pins.EXACT_INVERSES),driver=body(input.pins.DRIVER),wf=body(input.pins.WORKFLOW);
  const outer=json(input.pins.OUTER_PLAN),proof=json(input.pins.PROOF_PLAN),stat=json(input.pins.STATIC_FILES),descriptor=json(input.pins.CLOSED_SOURCE_DESCRIPTOR);
  const complete=json(input.pins.COMPLETE_REQUIRED_ACCEPTED100),qualification=json(input.pins.LEFT_REPAIR_QUALIFICATION);
  const donorDriver=body(inv.driver.baseline),donorWF=body(inv.workflow.baseline),original=json(input.original_map),crop=json(input.crop_map),oldPlan=json(input.original_plan);
  const stage=outer.staging,targets=descriptor.targets,order=descriptor.target_order,sourceBindings=descriptor.current_source_reviews;
  for(const [k,p] of Object.entries(input.pins))check("artifact.identity."+k,eq(G.textPin(body(p)),p),p);
  for(const [role,unit,before,after] of [["driver",inv.driver,donorDriver,driver],["workflow",inv.workflow,donorWF,wf]]) {
    let f=before;
    for(const [i,g] of unit.groups.entries()){check(role+".forward.group."+i+"."+g.name,count(f,g.old_text)===g.count,{count:g.count});f=f.split(g.old_text).join(g.new_text)}
    check(role+".forward.complete",f===after,{groups:unit.groups.length});
    let r=after;for(const [i,g] of [...unit.groups].reverse().entries()){check(role+".reverse.group."+i+"."+g.name,count(r,g.new_text)===g.count,{count:g.count});r=r.split(g.new_text).join(g.old_text)}
    check(role+".reverse.complete",r===before);
  }
  check("inverse.fixed.group.counts",inv.driver.groups.length===27&&inv.workflow.groups.length===11);
  for(const family of inv.json_families){
    const before=json(family.baseline),after=json(family.current),f=JSON.parse(JSON.stringify(before)),r=JSON.parse(JSON.stringify(after));
    for(const g of family.groups){check(family.role+".forward.root."+g.key,Object.hasOwn(f,g.key)===g.before_present&&(!g.before_present||eq(f[g.key],g.before)));if(g.after_present)f[g.key]=g.after;else delete f[g.key]}
    for(const g of [...family.groups].reverse()){check(family.role+".reverse.root."+g.key,Object.hasOwn(r,g.key)===g.after_present&&(!g.after_present||eq(r[g.key],g.after)));if(g.before_present)r[g.key]=g.before;else delete r[g.key]}
    check(family.role+".whole.forward",eq(f,after));check(family.role+".whole.reverse",eq(r,before));
  }
  check("json.root.group.counts",eq(inv.json_families.map(v=>v.groups.length),[5,8,5,7]));
  const oldFunctions=functions(donorDriver),newFunctions=functions(driver),oldBy=Object.fromEntries(oldFunctions.map(v=>[v.name,v])),newBy=Object.fromEntries(newFunctions.map(v=>[v.name,v]));
  check("driver.function.count",oldFunctions.length===42&&newFunctions.length===42);
  check("driver.function.order",eq(oldFunctions.map(x=>x.name),newFunctions.map(x=>x.name)));
  let unchanged=0;for(const n of newFunctions){const o=oldBy[n.name];check("driver.signature."+n.name,o.signature===n.signature);if(o.text===n.text)unchanged++;else check("driver.changed.function.disclosed."+n.name,inv.changed_functions.some(v=>v.name===n.name))}
  check("driver.unchanged.function.count",unchanged===36);
  for(const d of inv.changed_functions){
    check("changed.before.complete."+d.name,count(donorDriver,d.before.text)===1&&eq(G.textPin(d.before.text),pin3(d.before)));
    check("changed.after.complete."+d.name,count(driver,d.after.text)===1&&eq(G.textPin(d.after.text),pin3(d.after)));
    check("changed.header.exact."+d.name,d.signature===oldBy[d.name].signature&&d.signature===newBy[d.name].signature);
  }
  for(const [key,value] of Object.entries({BRANCH:outer.branch,WORKFLOW:outer.workflow_path,SCHEMA:outer.schema,C11:input.controls,STATIC_INPUTS:outer.staging.static_inputs,INPUT_CHECKPOINT:input.checkpoint,STAGING:stage,HELPERS:outer.helpers,ARTIFACTS:outer.artifacts,SOURCE_BINDING:outer.source,ORIGINAL_INTAKE:outer.original_intake,ACCEPTED:outer.accepted_input,LIMITS:outer.limits,TARGET_ORDER:proof.target_order,TARGET_BINDINGS:proof.modules,EXPECTED_COUNTS:proof.target_counts,EXPECTED_SCOPE:proof.scope,BUNDLE_BINDINGS:stat.bundle_files,NEW_PLAN:stage.source_plan_path,LOCAL_BRANCH:stage.source_branch,SOURCE_CONTROL_BINDINGS:stage.source_control_bindings,NATIVE_RESULT_INTAKE:stage.native_result_intake})){
    check("driver.constant.binding."+key,eq(constant(driver,key),value));
  }
  check("source.policy.gate.unchanged",driver.includes('need(not re.search(r"\\b(sorry|admit|axiom|native_decide|implemented_by)\\b", scan_text),'));
  check("source.scope.exact",eq(order,targets.map(x=>x.module))&&eq(targets.map(x=>x.endpoints.length),[5,3,3])&&order.length===3);
  check("source.status.pending",descriptor.actual_source_freeze===null&&descriptor.native_result===null&&targets.every(t=>t.actual_acceptance===false));
  check("staging.records100",stage.required_project_dependency_count===100&&stage.original_dependency_count===100&&stage.accepted_crop_count===0&&stage.preserved_accepted_crop_count===1);
  check("scope.current.left.repair",descriptor.scope.historical_LEFT3ca_preserved_as_evidence===true&&descriptor.scope.current_LEFT462_is_reviewed_interface_preserving_repair===true);
  check("resources.exact.baseline",eq(outer.limits,json(inv.json_families.find(x=>x.role==="outer_plan").baseline).limits)&&eq(proof.limits,oldPlan.limits));
  check("restoration.bindings.exact.baseline",["helpers","artifacts","source","original_intake","accepted_input"].every(k=>eq(outer[k],json(inv.json_families.find(x=>x.role==="outer_plan").baseline)[k])));
  check("native.result.intake.exact.baseline",eq(stage.native_result_intake,json(inv.json_families.find(x=>x.role==="outer_plan").baseline).staging.native_result_intake));
  check("original.map.count",Object.keys(original).length===622&&Object.keys(crop).length===623);
  for(const [name,record] of Object.entries(original))check("original622.complete.record."+name,eq(crop[name],record));
  check("original.required.complete100",complete.count===100&&Object.keys(complete.records).length===100&&complete.accepted_crop_count===0&&complete.preserved_accepted_crop_count===1);
  check("original.required.input",eq(complete.input,outer.accepted_input)&&complete.canonical_map_created===false);
  const cropName="P196.NeutralNineCap.EightBulkLeftBoundaryCropClock";
  check("crop.preserved.only",!Object.hasOwn(complete.records,cropName)&&!order.includes(cropName)&&Object.hasOwn(crop,cropName));
  const union=new Set(),observedEdges=[];
  for(const [i,target] of targets.entries()){
    const name=target.module,binding=sourceBindings[name],source=body(target),packet=json(binding.packet),api=json(binding.api),deps=json(binding.dependencies),peer=json(binding.peer),custody=json(binding.custody);
    for(const role of ["packet","api","dependencies","peer","custody"])check("source."+i+"."+role+".pin",eq(G.textPin(body(binding[role])),pin3(binding[role])));
    check("source."+i+".bytes",eq(G.textPin(source),pin3(target)));
    check("source."+i+".packet.schemas",packet.schema===binding.packet_schema&&api.schema===binding.api_schema&&deps.schema===binding.dependencies_schema);
    check("source."+i+".packet.source",eq(packet.source,binding.packet_source_expected));
    check("source."+i+".packet.api.dependencies",eq(packet.source_api,pin3(binding.api))&&eq(packet.dependencies,pin3(binding.dependencies)));
    check("source."+i+".api.source",eq(api.source,pin3(target))&&api.namespace===target.namespace&&eq(api.imports,target.imports)&&eq(api.options,target.options));
    check("source."+i+".imports.options.namespace",eq([...source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),target.imports)&&eq([...source.matchAll(/^set_option .+$/gm)].map(x=>x[0]),target.options)&&eq([...source.matchAll(/^namespace (\S+)$/gm)].map(x=>x[1]),[target.namespace]));
    check("source."+i+".raw.policy",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(source));
    const prints=[...source.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1].includes(".")?x[1]:target.namespace+"."+x[1]);
    check("source."+i+".print.order",eq(prints,target.endpoints)&&eq(prints,target.print_order));
    const nsStart=source.indexOf("namespace "+target.namespace+"\n"),nsEnd=source.lastIndexOf("end "+target.namespace);
    check("source."+i+".prints.inside.namespace",[...source.matchAll(/^#print axioms (\S+)$/gm)].every(x=>x.index>nsStart&&x.index<nsEnd));
    const fields=target.api_endpoint_fields,apiTypes=api[target.api_public_types_field].map(x=>({endpoint:x[fields.name],statement:x[fields.statement]}));
    check("source."+i+".public.types",eq(apiTypes,target.intended_types.map(x=>({endpoint:x.endpoint,statement:x.statement}))));
    for(const t of target.intended_types)check("source."+i+".header."+t.name,count(source,t.source_header)===1&&eq(G.textPin(t.statement),t.statement_pin));
    if(i===0){
      check("left.exact.five.key.source.shape",eq(Object.keys(packet.source).sort(),["path","canonical_installation_path","git_blob","sha256","bytes"].sort())&&packet.source.path==="source/EightBulkPhaseTwoSixLeftBoundaryPorts.lean"&&packet.source.canonical_installation_path===target.path&&packet.module_count===1&&packet.endpoint_count===5&&packet.compiled===false&&eq(packet.pending_imports,[])&&eq(deps.pending_dependencies,[])&&deps.project_dependency_count===100);
    }else{
      check("source."+i+".exact.three.key.source.shape",eq(Object.keys(packet.source).sort(),["git_blob","sha256","bytes"].sort())&&packet.module===name&&packet.namespace===target.namespace&&packet.endpoint_count===3&&packet.lean_acceptance===null&&packet.runtime_input_map===null);
      check("source."+i+".historical.pending.exact",deps.accepted_original_count===100&&eq(deps.pending_suppliers,binding.historical_pending_sources)&&eq(Object.keys(deps.pending_suppliers).sort(),stage.exact_pending_ancestors[name].slice().sort()));
    }
    let pc=peer;for(const k of binding.peer_count_path)pc=pc[k];
    check("source."+i+".genuine.review",peer.schema===binding.peer_schema&&peer.status===binding.peer_status&&eq(peer.source,pin3(target))&&eq(peer[binding.peer_packet_field],pin3(binding.packet))&&pc===binding.check_count&&(peer.blockers??[]).length===0&&(peer.source_changes_requested??[]).length===0&&(peer.source_change_requested??false)===false);
    let n=0;
    for(const [j,p] of binding.check_sets.entries()){const set=json(p);check("source."+i+".checkset."+j+".schema",set.schema===p.schema&&set.checks.length===p.count);for(const [k,r] of set.checks.entries())check("source."+i+".checkset."+j+".pass."+k,r[p.pass_field]===p.pass_value);n+=set.checks.length}
    check("source."+i+".checks.total",n===binding.check_count);
    check("source."+i+".full.custody.exact",custody.schema===binding.custody_schema&&eq(custody,binding.custody_expected_fields));
    const records=deps[binding.records_field];
    check("source."+i+".required.count",Object.keys(records).length===100&&eq(Object.keys(records).sort(),target.required_project_dependency_names));
    for(const [mod,record] of Object.entries(records))check("source."+i+".required.record."+mod,eq(record,complete.records[mod])&&eq(record,original[mod])&&eq(record,crop[mod]));
    const accepted=new Set(),pending=new Set();
    function visit(mod){
      const j=order.indexOf(mod);if(j>=0){if(j>=i)throw Error("Unordered pending target "+mod);if(pending.has(mod))return;pending.add(mod);for(const c of targets[j].imports)visit(c);return}
      if(accepted.has(mod))return;if(!crop[mod])throw Error("Missing accepted module "+mod);accepted.add(mod);for(const c of crop[mod].imports)if(c.startsWith("P196."))visit(c);
    }
    for(const mod of target.imports)visit(mod);
    const edges=target.imports.filter(x=>order.includes(x));if(edges.length)observedEdges.push({module:name,imports:edges});
    check("source."+i+".transitive.accepted.closure",eq([...accepted].sort(),target.required_project_dependency_names)&&accepted.size===100&&target.required_project_dependency_count===100);
    check("source."+i+".transitive.pending.closure",eq([...pending].sort(),stage.exact_pending_ancestors[name].slice().sort())&&eq([...pending].sort(),target.pending_same_cohort.slice().sort()));
    check("source."+i+".complete.per_target",eq(complete.per_target[name].names,[...accepted].sort()));
    for(const x of accepted)union.add(x);
  }
  check("closure.total100",union.size===100&&eq([...union].sort(),Object.keys(complete.records).sort())&&eq([...union].sort(),stage.required_project_dependency_names));
  check("closure.current.edges",eq(observedEdges,stage.same_cohort_imports));
  const repair=descriptor.historical_LEFT_repair,repairInverse=json(repair.inverse),oldLeft=body(repair.old_source),newLeft=body(targets[0]),leftAPI=json(sourceBindings[order[0]].api);
  check("repair.qualification",eq(qualification.current_source,pin3(targets[0]))&&eq(qualification.historical_source,pin3(repair.old_source))&&eq(qualification.root_review,pin3(sourceBindings[order[0]].peer))&&qualification.all27_headers_unchanged&&qualification.all5_public_declarations_unchanged);
  let f=oldLeft,r=newLeft;for(const change of repairInverse.changed_declarations){check("repair.header."+change.name,change.before.header===change.after.header);check("repair.forward.region."+change.name,count(f,change.before.definition)===1);f=f.replace(change.before.definition,change.after.definition)}
  for(const change of [...repairInverse.changed_declarations].reverse()){check("repair.reverse.region."+change.name,count(r,change.after.definition)===1);r=r.replace(change.after.definition,change.before.definition)}
  check("repair.two.whole.regions",repairInverse.region_count===2&&eq(repairInverse.changed_declarations.map(x=>x.name),["low_append_cut","high_append_cut"])&&f===newLeft&&r===oldLeft);
  for(const item of leftAPI.declarations)check("repair.all27.headers."+item.name,count(oldLeft,item.header)===1&&count(newLeft,item.header)===1);
  for(const item of leftAPI.public_endpoints)check("repair.all5.wholepublic."+item.name,count(oldLeft,item.definition)===1&&count(newLeft,item.definition)===1);
  for(const target of targets.slice(1))for(const [name,historical] of Object.entries(sourceBindings[target.module].historical_pending_sources)){
    const provider=targets.find(x=>x.module===name);check("historical.provider."+target.module+"."+name,eq(historical.imports,provider.imports)&&eq(historical.source,name===order[0]?qualification.historical_source:pin3(provider)));
  }
  const extra=stage.evidence_copies.concat(stage.actual_metadata).map(desc3);
  check("proof.evidence.counts",oldPlan.evidence.length===465&&stage.evidence_copies.length===40&&stage.actual_metadata.length===3&&proof.evidence.length===508);
  for(let i=0;i<465;i++)check("proof.original.evidence."+i,eq(proof.evidence[i],oldPlan.evidence[i]));
  check("proof.evidence.append.only",eq(proof.evidence,oldPlan.evidence.concat(extra)));
  check("proof.support28",oldPlan.support_files.length===21&&proof.support_files.length===28&&eq(proof.support_files,oldPlan.support_files.concat(stage.source_control_bindings.map(desc3))));
  check("proof.current.scope",eq(proof.target_order,order)&&proof.target_counts.printed_endpoints===11&&proof.target_counts.modules===3&&proof.scope.accepted_dependency_count===100&&proof.scope.accepted_Crop_dependency_count===0&&proof.scope.accepted_sources_recompiled===false&&proof.scope.accepted_sources_replayed===false);
  check("static44andwrites",stat.bundle_files.length===44&&stat.bundle_file_count===44&&stat.bundle_bytes===5009416&&stage.original_bundle_members===44&&stage.fresh_data_write_count===47&&stage.fresh_write_count===54);
  for(const file of input.bundle_files){const p=pin3(file);check("bundle.identity."+file.path,eq(G.textPin(body(file)),p));check("bundle.runtime."+file.path,stat.bundle_files.some(x=>eq(x,{path:"bundle/"+file.path,sha256:file.sha256,bytes:file.bytes})))}
  check("bundle.total",input.bundle_files.reduce((n,x)=>n+x.bytes,0)===stat.bundle_bytes);
  for(const [i,file] of stat.maintenance_files.entries()){check("maintenance.identity."+file.path,eq(G.textPin(input.maintenance_bodies[i]),input.maintenance_pins[i])&&file.sha256===input.maintenance_pins[i].sha256&&file.bytes===input.maintenance_pins[i].bytes);check("maintenance.selected."+file.path,input.checkout_paths.includes(input.controls+"/"+file.path))}
  const sparse=wf.match(/          sparse-checkout: \|\n([\s\S]*?)(?=\n      - name:)/);
  if(!sparse)throw Error("Missing sparse selector block");
  const observed=sparse[1].trimEnd().split("\n").map(s=>s.trim().replace(/^\//,""));
  check("workflow.all137.checkout.paths",observed.length===137&&new Set(observed).size===137&&eq(observed,input.checkout_paths));
  check("workflow.inherited85",input.inherited_checkout_paths.length===85&&input.inherited_checkout_paths.every(p=>observed.includes(p)));
  for(const f of input.bundle_files)check("workflow.bundle.selector."+f.path,observed.includes(input.checkpoint+"/bundle/"+f.path));
  for(const f of ["hosted_primitive_two_prepare.py","plan.json","STATIC_FILES.json"])check("workflow.current.control."+f,observed.includes(input.controls+"/"+f));
  check("workflow.selects.self",observed.includes(input.workflow));
  check("workflow.plan.digest",wf.includes("FOUNDATION_PLAN_SHA256: "+JSON.stringify(input.pins.OUTER_PLAN.sha256).replaceAll('"',"'"))&&wf.includes(outer.workflow_path));
  check("workflow.firstattempt",wf.includes("assert os.environ['GITHUB_RUN_ATTEMPT']=='1'")&&wf.includes("assert os.environ['GITHUB_REF_NAME']=='"+outer.branch+"'")&&wf.includes("assert os.environ['GITHUB_JOB']=='two-primitive-source-prepare'"));
  check("workflow.resource.times",count(wf,"1260s python3")===3&&count(wf,"timeout-minutes: 22")===3&&wf.includes("timeout-minutes: 100"));
  check("fixed.parent",input.fixed_parent.commit==="c1930ac1801b4e69ed0f40ced0946f7fdb50e175"&&input.fixed_parent.tree==="0bd648e5d5cbaf450238e82e2939391beb2f9049");
  return {schema:"e8-left-seam-heads-crop623-first-source-preparation-static-checks-v1",status:checks.every(c=>c.result==="PASS")?"PASS_SOURCE_ONLY_UNINVOKED":"FAIL",check_count:checks.length,failed:checks.filter(c=>c.result!=="PASS"),checks,function_count:42,whole_unchanged_functions:unchanged,changed_functions:inv.changed_functions.map(x=>x.name),source_count:3,endpoint_counts:[5,3,3],accepted_records:100,checkout_paths:137,compiled:false,actual_source_freeze:null,native_result:null,actions:{runtime:0,originals:0,opaque:0,refs:0}};
}
