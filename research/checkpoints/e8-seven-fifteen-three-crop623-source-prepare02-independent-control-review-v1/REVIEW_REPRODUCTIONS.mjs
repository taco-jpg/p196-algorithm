/* Pure static reviewer reproductions. Requires immutable input stores, H.canon and G.textPin/treeHash; no driver, compiler, workflow or intake is executed. */

function parsePythonLiteral(raw){
 let out="",q=false,escaped=false;
 for(let i=0;i<raw.length;){
  const ch=raw[i];
  if(q){out+=ch;i++;if(escaped){escaped=false;continue;}if(ch==="\\"){escaped=true;continue;}if(ch==='"')q=false;continue;}
  if(ch==='"'){q=true;out+=ch;i++;continue;}
  const m=/^[A-Za-z_][A-Za-z_0-9]*/.exec(raw.slice(i));
  if(m){const replacements={True:"true",False:"false",None:"null"};if(!(m[0] in replacements))throw Error("Nonliteral token "+m[0]);out+=replacements[m[0]];i+=m[0].length;continue;}
  out+=ch;i++;
 }
 if(q)throw Error("Unterminated literal");
 return JSON.parse(out);
}

function verifyExactDerivations(){
 const inv=load(N+"inverse"),api=load(N+"api"),checks=load(N+"checks")||[],records=[];
 function check(name,ok,detail){if(!ok)throw Error("Review mismatch: "+name);checks.push({check:name,result:"PASS",detail});}
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const textOf=p=>load(N+"body_"+p.git_blob);
 for(const [label,rule] of [["driver",inv.driver],["workflow",inv.workflow]]){
  const old=textOf(rule.baseline),now=textOf(rule.current);
  check(label+"_full_baseline_pin",eq(G.textPin(old),rule.baseline),rule.baseline);
  check(label+"_full_current_pin",eq(G.textPin(now),rule.current),rule.current);
  let forward=old,reverse=now;
  if(label==="driver"){
   let edge=0,delta=0;const mapped=[];
   for(const g of rule.groups){
    check("driver_old_region_"+g.id,Number.isInteger(g.start_utf16)&&g.start_utf16>=edge&&old.slice(g.start_utf16,g.start_utf16+g.old.length)===g.old,{start:g.start_utf16,old:G.textPin(g.old),current:G.textPin(g.new)});
    const at=g.start_utf16+delta;
    check("driver_current_region_"+g.id,now.slice(at,at+g.new.length)===g.new,{start:at,length:g.new.length});
    mapped.push({...g,current_start_utf16:at});edge=g.start_utf16+g.old.length;delta+=g.new.length-g.old.length;
   }
   for(const g of [...mapped].reverse()){forward=forward.slice(0,g.start_utf16)+g.new+forward.slice(g.start_utf16+g.old.length);reverse=reverse.slice(0,g.current_start_utf16)+g.old+reverse.slice(g.current_start_utf16+g.new.length);}
  }else{
   for(const g of rule.groups){
    const count=forward.split(g.old).length-1;
    check("workflow_forward_occurrences_"+g.id,count===g.occurrences,{observed:count,expected:g.occurrences});
    forward=forward.split(g.old).join(g.new);
   }
   for(const g of [...rule.groups].reverse()){
    const count=reverse.split(g.new).length-1;
    check("workflow_reverse_occurrences_"+g.id,count===g.occurrences,{observed:count,expected:g.occurrences});
    reverse=reverse.split(g.new).join(g.old);
   }
  }
  check(label+"_whole_forward_exact",forward===now,{baseline:rule.baseline,current:rule.current,group_count:rule.groups.length});
  check(label+"_whole_reverse_exact",reverse===old,{baseline:rule.baseline,current:rule.current,group_count:rule.groups.length});
  records.push({kind:label,groups:rule.groups.length,forward_exact:true,reverse_exact:true});
 }
 for(const [label,rule] of Object.entries(inv.json)){
  const oldText=textOf(rule.baseline),currentText=textOf(rule.current),old=JSON.parse(oldText),now=JSON.parse(currentText);
  let forward=JSON.parse(JSON.stringify(old)),reverse=JSON.parse(JSON.stringify(now));
  check(label+"_baseline_exact_serialization",JSON.stringify(old,null,2)+"\n"===oldText,rule.baseline);
  check(label+"_current_exact_serialization",JSON.stringify(now,null,2)+"\n"===currentText,rule.current);
  for(const g of rule.groups){
   check(label+"_root_"+g.key,Object.hasOwn(old,g.key)===g.old_present&&Object.hasOwn(now,g.key)===g.new_present&&(!g.old_present||eq(old[g.key],g.old))&&(!g.new_present||eq(now[g.key],g.new)),{key:g.key,old_present:g.old_present,new_present:g.new_present});
   if(g.new_present)forward[g.key]=g.new;else delete forward[g.key];
   if(g.old_present)reverse[g.key]=g.old;else delete reverse[g.key];
  }
  check(label+"_whole_forward_exact",JSON.stringify(forward,null,2)+"\n"===currentText,{groups:rule.groups.map(g=>g.key)});
  check(label+"_whole_reverse_exact",JSON.stringify(reverse,null,2)+"\n"===oldText,{groups:rule.groups.map(g=>g.key)});
  records.push({kind:label,groups:rule.groups.length,forward_exact:true,reverse_exact:true});
 }
 const driverOld=textOf(inv.driver.baseline),driverNow=textOf(inv.driver.current);
 const oldDefs=[...driverOld.matchAll(/^def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)],newDefs=[...driverNow.matchAll(/^def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)];
 check("complete_top_level_function_set",eq(oldDefs.map(x=>x[1]),newDefs.map(x=>x[1]))&&eq(newDefs.map(x=>x[1]),api.functions.map(x=>x.name))&&newDefs.length===42,{count:newDefs.length,names:newDefs.map(x=>x[1])});
 for(let k=0;k<api.functions.length;k++){
  const f=api.functions[k];
  for(const [role,body,defs] of [["baseline",driverOld,oldDefs],["current",driverNow,newDefs]]){
   const r=f[role],expectedEnd=k+1<defs.length?defs[k+1].index:body.indexOf("\n\nif __name__",defs[k].index)+1;
   check("function_"+f.name+"_"+role,defs[k].index===r.start_utf16&&expectedEnd===r.end_utf16&&body.slice(r.start_utf16,r.end_utf16)===r.text&&eq(G.textPin(r.text),r.pin),{start:r.start_utf16,end:r.end_utf16,pin:r.pin});
  }
  check("function_identity_"+f.name,(f.baseline.text===f.current.text)===f.byte_exact,{byte_exact:f.byte_exact});
 }
 const changed=api.functions.filter(f=>!f.byte_exact).map(f=>f.name);
 check("only_four_functions_changed",eq(changed,["validate_static","build_actual_specification","validate_primitive_plan","prepare"]),{changed,unchanged:38});
 store(N+"checks",checks);store(N+"exact_derivation_review",{schema:"p196.three-repair-preparation-independent-exact-derivation.v1",status:"PASS",records,changed_functions:api.functions.filter(f=>!f.byte_exact),all_functions:api.functions});
 return {checks:checks.length,records,changed,functions:42};
}

function verifyRepairAdapter(){
 const p=load(N+"packet"),spec=load(N+"parsed_descriptor"),plan=load(N+"parsed_plan"),stage=load(N+"constants").STAGING,repair=p.current_repair_binding;
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const short=x=>({git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes});
 const J=x=>JSON.parse(load(N+"body_"+x.git_blob));
 const checks=[...load(N+"checks")];const observations=[];
 function check(name,ok,detail){if(!ok)throw Error("Repair binding mismatch: "+name);checks.push({check:name,result:"PASS",detail});}
 const docs={};for(const label of ["source_packet","source_api","dependencies","author_custody","root_review","root_checks","observed_native_failure"]){docs[label]=J(repair[label]);check("repair_full_pin_"+label,eq(load(N+"pin_"+repair[label].git_blob),short(repair[label])),short(repair[label]));}
 check("same_fixed_repair_all_callers",eq(stage.normalization_repair,repair)&&eq(plan.seven_fifteen_three_crop623_staging.normalization_repair,repair)&&eq(spec.normalization_repair,repair),{source_packet:p.current_repair_binding.root_review});
 check("complete_root_expected_fields",eq(docs.root_review,repair.root_expected_fields),short(repair.root_review));
 check("root_scope_and_nonacceptance",eq(docs.root_review.scope,{targets:3,endpoints:5,required_accepted_records:101,same_cohort_pending_edges:2})&&docs.root_review.headers_preserved===36&&docs.root_review.entire_public_declarations_preserved===5&&docs.root_review.native_acceptance===null,{scope:docs.root_review.scope,headers:36,public_declarations:5});
 check("root272_source_interface_checks",docs.root_checks.schema===repair.root_checks_schema&&docs.root_checks.status==="PASS_SOURCE_ONLY"&&docs.root_checks.checks.length===272&&docs.root_checks.checks.every(x=>x.pass===true)&&docs.root_review.check_count===272,{count:272});
 check("actual_failed_history_not_accepted",docs.observed_native_failure.accepted_modules===0&&docs.observed_native_failure.accepted_endpoints===0,{pin:short(repair.observed_native_failure)});
 for(const [rootField,field] of [["packet","source_packet"],["API","source_api"],["author_custody","author_custody"],["checks","root_checks"],["observed_failure","observed_native_failure"]])check("root_authority_pin_"+rootField,eq(docs.root_review[rootField],short(repair[field])),short(repair[field]));
 check("joint_packet_and_API_scope",docs.source_packet.schema==="e8-seven-fifteen-three-normalization-repair02-source-packet-v1"&&docs.source_packet.status==="SOURCE_ONLY_UNCOMPILED"&&eq(docs.source_packet.target_order,p.target_order)&&docs.source_api.target_count===3&&docs.source_api.endpoint_count===5&&docs.source_api.own_declaration_count===36&&eq(docs.source_packet.current_api,short(repair.source_api)),{targets:3,endpoints:5,headers:36});
 check("joint_dependency_no_union",docs.dependencies.accepted_dependency_count===101&&Object.keys(docs.dependencies.accepted_records).length===101&&docs.dependencies.logical_count===104&&docs.dependencies.runtime_input_map===null&&docs.dependencies.accepted_object_union_created===false,{accepted:101,logical:104});
 check("joint_author_custody",docs.author_custody.candidate.commit===docs.root_review.candidate&&docs.author_custody.candidate.tree===docs.root_review.tree&&eq(docs.author_custody.source_packet,docs.root_review.packet),{candidate:docs.root_review.candidate,tree:docs.root_review.tree});
 let headerCount=0,publicCount=0;
 for(let i=0;i<3;i++){
  const target=spec.targets[i],name=target.module,binding=stage.current_mathematical_reviews[name],api=docs.source_api.targets[i],selected=docs.source_packet.targets[i],dep=docs.dependencies.targets[i],rb=repair.targets[i],rr=docs.root_review.sources[i];
  const oldAPI=J(binding.api),oldPacket=J(binding.packet),oldDeps=J(binding.dependencies),oldPeer=J(binding.peer),oldCustody=J(binding.custody),old=load(N+"body_"+rb.historical_source.git_blob),now=load(N+"body_"+rb.current_source.git_blob),inverse=J(rb.exact_inverse),currentPin=short(rb.current_source),oldPin=short(rb.historical_source);
  check("historical_source_and_prior_API_"+i,eq(oldAPI.source,oldPin)&&eq(oldPacket.targets[0].source,oldPin)&&eq(target.historical_source,oldPin)&&eq(api.prior_source_api,short(binding.api)),{module:name,old_source:oldPin,prior_api:short(binding.api)});
  check("historical_mathematics_review_"+i,oldPeer.schema===binding.peer_schema&&oldPeer.status===binding.peer_status&&eq(oldPeer.source,oldPin)&&eq(short(oldPeer.source_packet),short(binding.packet))&&oldPeer.check_count===binding.check_count&&(oldPeer.blockers||[]).length===0&&(oldPeer.source_changes_requested||[]).length===0&&oldPeer.source_change_requested!==true,{review:short(binding.peer),check_count:binding.check_count});
  let inherited=0;for(const cb of binding.check_sets){const c=J(cb);check("historical_full_check_set_"+i+"_"+inherited,c.schema===cb.schema&&c.checks.length===cb.count&&c.checks.every(x=>x[cb.pass_field]===cb.pass_value),{pin:short(cb),count:c.checks.length});inherited+=c.checks.length;}
  check("historical_full_custody_"+i,inherited===binding.check_count&&eq(oldCustody,binding.custody_expected_fields),{pin:short(binding.custody),reused_checks:inherited});
  check("all_current_source_module_bindings_"+i,[api,selected,dep,rb,rr].every(x=>x.module===name)&&eq(api.source,currentPin)&&eq(selected.source,currentPin)&&eq(dep.source,currentPin)&&eq(rr.source,currentPin)&&eq(short(target),currentPin),{module:name,current:currentPin});
  check("all_current_source_inverse_bindings_"+i,eq(api.exact_inverse,short(rb.exact_inverse))&&eq(selected.exact_inverse,short(rb.exact_inverse))&&eq(rr.exact_inverse,short(rb.exact_inverse))&&eq(inverse.baseline,oldPin)&&eq(inverse.current,currentPin),{inverse:short(rb.exact_inverse)});
  check("source_UTF16_indices_are_codepoints_"+i,[...old,...now].every(c=>c.codePointAt(0)<=65535),{baseline:oldPin,current:currentPin});
  let edge=0,forward="",reverse=now;
  for(const [k,g] of inverse.groups.entries()){
   const start=g.old_start_utf16;
   check("source_forward_region_"+i+"_"+k,Number.isInteger(start)&&start>=edge&&old.slice(start,start+g.old.length)===g.old,{start,old:G.textPin(g.old),new:G.textPin(g.new)});
   forward+=old.slice(edge,start)+g.new;edge=start+g.old.length;
   check("source_reverse_region_"+i+"_"+k,reverse.slice(start,start+g.new.length)===g.new,{start,length:g.new.length});
   reverse=reverse.slice(0,start)+g.old+reverse.slice(start+g.new.length);
  }
  forward+=old.slice(edge);
  check("source_full_inverse_"+i,forward===now&&reverse===old&&inverse.groups.length===[7,13,21][i],{module:name,groups:inverse.groups.length});
  check("source_headers_and_public_bodies_"+i,eq(api.declarations.map(x=>[x.name,x.kind,x.private,x.header]),oldAPI.declarations.map(x=>[x.name,x.kind,x.private,x.header]))&&eq(api.public_types.map(x=>x.definition),oldAPI.public_types.map(x=>x.definition)),{declarations:api.declarations.length,public:api.public_types.length});
  for(const d of api.declarations){
   check("source_span_"+i+"_"+d.name,now.slice(d.start_utf16,d.type_end_utf16)===d.header&&now.slice(d.start_utf16,d.end_utf16)===d.definition&&eq(G.textPin(d.header),d.header_pin)&&eq(G.textPin(d.definition),d.definition_pin),{header:d.header_pin,definition:d.definition_pin});
  }
  const imports=[...now.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),options=[...now.matchAll(/^set_option .+$/gm)].map(x=>x[0]),namespaces=[...now.matchAll(/^namespace (\S+)$/gm)].map(x=>x[1]),prints=[...now.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
  const endpoints=prints.map(x=>x.includes(".")?x:target.namespace+"."+x);
  check("source_imports_options_namespace_"+i,eq(imports,target.imports)&&eq(imports,oldAPI.imports)&&eq(imports,api.imports)&&eq(options,target.options)&&eq(options,oldAPI.options)&&eq(namespaces,[target.namespace]),{module:name,imports,options,namespace:target.namespace});
  check("source_endpoint_types_and_raw_gate_"+i,eq(endpoints,target.endpoints)&&eq(api.printed_endpoints,target.endpoints)&&target.intended_types.every(x=>now.split(x.source_header).length===2)&&!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(now)&&api.native_acceptance===false,{module:name,endpoints,raw_guard_clean:true});
  const perRecords={...oldDeps.original622_records,"P196.NeutralNineCap.EightBulkLeftBoundaryCropClock":oldDeps.accepted_crop.complete_record};
  check("historical_and_current_complete_records_"+i,eq(perRecords,docs.dependencies.accepted_records),{count:Object.keys(perRecords).length});
  headerCount+=api.declarations.length;publicCount+=api.public_types.length;
  observations.push({module:name,source:currentPin,historical_source:oldPin,current_API:short(repair.source_api),historical_API:short(binding.api),genuine:short(binding.peer),root_repair:short(repair.root_review),inverse:short(rb.exact_inverse),groups:inverse.groups.length,headers:api.declarations.length,entire_public_declarations:api.public_types.length});
 }
 check("all36_headers5_public_bodies",headerCount===36&&publicCount===5,{headers:headerCount,public_bodies:publicCount});
 store(N+"checks",checks);store(N+"repair_review",{schema:"p196.three-repair-preparation-independent-source-adapter-review.v1",status:"PASS",root_authority:short(repair.root_review),observations,headers:headerCount,public_bodies:publicCount,source_change_requested:false,scope:"Exact source interface/inverse and control compatibility; no new mathematical proof or native acceptance."});
 return {checks:checks.length,headers:headerCount,public_bodies:publicCount};
}

function verifyInputsAndStaging(){
 const p=load(N+"packet"),spec=load(N+"parsed_descriptor"),plan=load(N+"parsed_plan"),out=load(N+"parsed_outer"),st=load(N+"parsed_static"),stage=load(N+"constants").STAGING,bindings=load(N+"constants").TARGET_BINDINGS,closure=load(N+"parsed_closure"),complete=load(N+"parsed_complete"),repairDeps=load(N+"parsed_repairDeps"),manifest=load(N+"manifest");
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const J=pin=>JSON.parse(load(N+"body_"+pin.git_blob));
 const short=x=>({git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes});
 const byPath=new Map(manifest.payloads.map(x=>[x.path,x]));
 const checks=[...load(N+"checks")],input=J(closure.actual623_map),original=J(closure.original622_map),oldPlan=J(closure.source_plan_authority),crop="P196.NeutralNineCap.EightBulkLeftBoundaryCropClock";
 function check(name,ok,detail){if(!ok)throw Error("Input/staging mismatch: "+name);checks.push({check:name,result:"PASS",detail});}
 check("actual_map_and_original_full_pins",eq(load(N+"pin_"+closure.actual623_map.git_blob),short(closure.actual623_map))&&eq(load(N+"pin_"+closure.original622_map.git_blob),short(closure.original622_map)),{actual:closure.actual623_map,original:closure.original622_map});
 check("exact623_only_original622_plusCrop",Object.keys(input).length===623&&Object.keys(original).length===622&&eq(Object.keys(input).filter(n=>!(n in original)),[crop])&&!p.target_order.some(n=>n in input),{original:622,actual:623,sole_addition:crop,targets_absent:p.target_order});
 for(const [name,record] of Object.entries(original))check("original622_record_"+name,eq(record,input[name]),{module:name,complete_record_sha256:G.textPin(JSON.stringify(record)).sha256});
 check("complete_required101_exact",complete.count===101&&Object.keys(complete.records).length===101&&eq(complete.records,closure.complete_required_records)&&eq(complete.records,repairDeps.accepted_records)&&eq(complete.input,plan.native_input)&&eq(out.accepted_input,plan.native_input)&&out.accepted_input.modules_sha256===closure.actual623_map.sha256,{count:101,input:out.accepted_input});
 for(const [name,record] of Object.entries(complete.records))check("required101_full_record_"+name,eq(record,input[name]),{module:name,complete_record_sha256:G.textPin(JSON.stringify(record)).sha256});
 const graph={},edges=[],union=new Set();
 for(let i=0;i<p.target_order.length;i++){
  const target=p.target_order[i],accepted=new Set(),pending=new Set(),positions=new Map(p.target_order.map((x,k)=>[x,k]));
  function visit(name){if(name in bindings){if(positions.get(name)>=i)throw Error("Non-earlier pending target");if(pending.has(name))return;pending.add(name);for(const d of bindings[name].imports)visit(d);return;}if(!(name in input))throw Error("Missing accepted supplier "+name);if(accepted.has(name))return;accepted.add(name);for(const d of input[name].imports)if(d.startsWith("P196."))visit(d);}
  for(const d of bindings[target].imports)visit(d);
  const direct=bindings[target].imports.filter(x=>x in bindings);if(direct.length)edges.push({module:target,imports:direct});
  const names=[...accepted].sort(),pendingNames=p.target_order.filter(x=>pending.has(x));
  check("per_target_complete_import_graph_"+i,names.length===101&&eq(names,spec.targets[i].required_project_dependency_names)&&eq(pendingNames,stage.exact_pending_ancestors[target])&&eq(complete.per_target[target].names,names),{module:target,count:names.length,pending:pendingNames});
  names.forEach(x=>union.add(x));graph[target]={accepted:names,pending:pendingNames,direct_imports:bindings[target].imports};
 }
 check("exact_three_source_dependency_graph",eq(edges,stage.same_cohort_imports)&&eq([...union].sort(),Object.keys(complete.records).sort())&&union.size===101,{edges,accepted_union:101,logical:104});
 const admission=J(stage.root_admission),proof=J(stage.Crop_root_proof),componentDeps=J(stage.component_dependencies);
 check("actualCrop_admission_proof_exact",eq(admission.actual_tuple,out.accepted_input)&&admission.pairs===623&&admission.reused_original_pairs===622&&admission.all622_complete_records_identical===true&&eq(admission.proof_acceptance,short(stage.Crop_root_proof))&&eq(input[crop],componentDeps.accepted_crop_complete_record)&&input[crop].source_sha256===proof.source.sha256&&input[crop].object_sha256===proof.object.sha256,{admission:short(stage.root_admission),proof:short(stage.Crop_root_proof),source:proof.source,object:proof.object});
 check("all_source_runtime_original_limits_exact",eq(plan.runtime,oldPlan.runtime)&&eq(plan.limits,oldPlan.limits)&&eq(out.limits,p.limits)&&eq(out.limits,{address_space_bytes:8589934592,cpu_affinity_count:1,cpu_seconds:1200,wall_seconds:1260}),{limits:out.limits,native_limits:plan.limits});
 for(let i=0;i<465;i++)check("original_evidence_dictionary_"+i,eq(plan.evidence[i],oldPlan.evidence[i]),{path:oldPlan.evidence[i].path,sha256:oldPlan.evidence[i].sha256,bytes:oldPlan.evidence[i].bytes});
 for(let i=0;i<21;i++)check("original_support_dictionary_"+i,eq(plan.support_files[i],oldPlan.support_files[i]),oldPlan.support_files[i]);
 const extra=stage.evidence_copies.concat(stage.actual_metadata).map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes}));
 check("complete_evidence519_support28",oldPlan.evidence.length===465&&oldPlan.support_files.length===21&&eq(plan.evidence,oldPlan.evidence.concat(extra))&&eq(plan.support_files,oldPlan.support_files.concat(stage.source_control_bindings.map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes}))))&&plan.evidence.length===519&&plan.support_files.length===28,{evidence:519,support:28,extra_evidence:extra.length});
 check("driver_static_and_plan_constants_exact",eq(stage,out.staging)&&eq(load(N+"constants").BUNDLE_BINDINGS,st.bundle_files)&&eq(bindings,plan.modules)&&eq(load(N+"constants").STATIC_INPUTS,{path:p.files.find(x=>x.git_blob===p.controls.static_inputs.git_blob).path,sha256:p.controls.static_inputs.sha256,bytes:p.controls.static_inputs.bytes}),{bundle_files:st.bundle_file_count,modules:p.target_order});
 check("complete_bundle55_strict_descriptors",st.bundle_files.length===55&&st.bundle_file_count===55&&st.maintenance_files.length===4&&st.bundle_bytes===st.bundle_files.reduce((s,x)=>s+x.bytes,0),{bundle_files:55,bundle_bytes:st.bundle_bytes,maintenance:4});
 const staticRuntime=[];
 for(const [root,list] of [[p.checkpoint,st.bundle_files],["research/ci/e8_seven_fifteen_three_crop623_source_prepare02_v1",st.maintenance_files]]){
  for(const row of list){
   const path=root+"/"+row.path,pin=byPath.get(path);
   check("static_exact_runtime_input_"+path,eq(Object.keys(row).sort(),["bytes","path","sha256"])&&Number.isInteger(row.bytes)&&row.bytes>=0&&!row.path.startsWith("/")&&!row.path.split("/").includes("..")&&!!pin&&pin.sha256===row.sha256&&pin.bytes===row.bytes,{path,pin:pin?short(pin):null});
   staticRuntime.push(path);
  }
 }
 const writes=p.target_order.map(n=>bindings[n].path).concat([stage.source_plan_path],stage.evidence_copies.map(x=>x.path),stage.actual_metadata.map(x=>x.path));
 check("exact58_data65_total_writes",writes.length===58&&new Set(writes).size===58&&stage.source_control_bindings.length===7&&stage.fresh_write_count===65&&new Set(writes.concat(stage.source_control_bindings.map(x=>x.path))).size===65,{data:58,fixed_controls:7,total:65});
 check("new_source_targets_only_and_null_outputs",eq(plan.target_order,p.target_order)&&spec.targets.every(x=>x.actual_acceptance===false)&&p.current_source_freeze===null&&p.current_source_commit===null&&p.current_bundle===null&&p.current_frozen_plan===null&&p.native_result===null&&plan.scope.accepted_sources_recompiled===false&&plan.scope.accepted_sources_replayed===false&&plan.scope.mathematical_acceptance_claimed===false,{targets:p.target_order,current_outputs:"null",accepted_recompile:false});
 const driver=load(N+"body_"+p.controls.driver.git_blob),wf=load(N+"body_"+p.controls.workflow.git_blob),block=/^          sparse-checkout: \|\n((?:            [^\n]*\n)+)/m.exec(wf);
 check("one_fixed_sparse_checkout_block",!!block&&[...wf.matchAll(/^          sparse-checkout: \|$/gm)].length===1,{non_cone:wf.includes("sparse-checkout-cone-mode: false")});
 const sparse=block[1].trimEnd().split("\n").map(s=>s.trim().replace(/^\//,""));
 check("all148_checkout_paths_exact",sparse.length===148&&new Set(sparse).size===148&&eq([...sparse].sort(),[...p.checkout_paths].sort())&&eq([...sparse].sort(),[...load(N+"parsed_runtime").checkout_paths].sort()),{count:148,maintenance:staticRuntime.filter(x=>x.includes("/maintenance/"))});
 for(const path of staticRuntime)check("static_input_selected_"+path,sparse.includes(path),{path});
 const ordinaryInputs=[out.runner.path,...Object.values(out.helpers).map(x=>x.path),out.source.bundle.path,out.original_intake.plan.path,load(N+"constants").STATIC_INPUTS.path,...stage.source_control_bindings.map(x=>x.control_path),...Object.values(out.artifacts).map(x=>x.parts_manifest.path)];
 for(const path of ordinaryInputs)check("ordinary_control_or_archive_selected_"+path,sparse.includes(path),{path});
 check("workflow_identity_and_plan_digest",wf.includes("FOUNDATION_PLAN_SHA256: '"+p.controls.outer_plan.sha256+"'")&&wf.includes("assert os.environ['GITHUB_RUN_ATTEMPT']=='1'")&&wf.includes("assert os.environ['GITHUB_EVENT_NAME']=='push'")&&wf.includes("assert plan['binding_status']=='FROZEN_READY'")&&wf.includes("persist-credentials: false"),{branch:p.branch,workflow:p.workflow_path,plan:p.controls.outer_plan});
 check("strict_pinned_nonnegative_contract",load(N+"api").functions.find(f=>f.name==="pinned").current.text.includes('set(binding) == {"path", "sha256", "bytes"}')&&load(N+"api").functions.find(f=>f.name==="pinned").current.text.includes('type(binding["bytes"]) is int and binding["bytes"] >= 0'),{exact_keys:["path","sha256","bytes"],zero_bytes_preserved:true});
 store(N+"checks",checks);store(N+"input_staging_review",{schema:"p196.three-repair-preparation-independent-input-staging-review.v1",status:"PASS",actual_map:closure.actual623_map,original_map:closure.original622_map,complete_required_records:complete.records,dependency_graph:graph,all622_full_records_unchanged:true,original_evidence:465,original_support:21,current_evidence:519,current_support:28,data_writes:writes,fixed_controls:stage.source_control_bindings,static_runtime_paths:staticRuntime,sparse_checkout_paths:sparse,ordinary_inputs:ordinaryInputs,resource_limits:out.limits,native_limits:plan.limits});
 return {checks:checks.length,original_records:622,required_records:101,static_files:59,checkout:sparse.length,writes:65};
}

async function verifyWholeTree(){
 const p=load(N+"packet"),w=load(N+"whole"),rt=load(N+"parsed_runtime"),manifest=load(N+"manifest"),checks=[...load(N+"checks")],bindings={},nodes=[],adds=[],mods=[],dels=[];
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const core=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha});
 const list=es=>es.map(core).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 function check(name,ok,detail){if(!ok)throw Error("Whole tree mismatch: "+name);checks.push({check:name,result:"PASS",detail});}
 const candidate=load(N+"commit_candidate"),parent=load(N+"commit_parent"),baseline=load(N+"commit_baseline");
 check("fresh_candidate_commit_and_sole_parent",candidate.sha===w.candidate.commit&&candidate.tree.sha===w.candidate.tree&&eq(candidate.parents.map(x=>x.sha),[p.parent]),{candidate:candidate.sha,tree:candidate.tree.sha,parents:candidate.parents.map(x=>x.sha)});
 check("fresh_parent_and_executed_baseline",parent.tree.sha===p.parent_tree&&baseline.sha===p.actually_executed_baseline.head&&baseline.tree.sha===p.actually_executed_baseline.tree,{parent:p.parent,parent_tree:parent.tree.sha,baseline:baseline.sha,baseline_tree:baseline.tree.sha});
 const ba=load(N+"baseline_authority");
 check("saved_successful_baseline_run",ba.actual_run.id===52153328785&&ba.actual_run.head_sha===baseline.sha&&ba.actual_run.status==="completed"&&ba.actual_run.conclusion==="success"&&ba.actual_run.run_attempt===1&&ba.actual_run.head_commit.tree_id===baseline.tree.sha,{authority:p.baseline_authority,run:52153328785,head:baseline.sha,conclusion:"success",original_log_requested:false});
 async function compare(before,after,path){
  if(before===after)return;
  const old=before?await readTree(before):{entries:[]},now=await readTree(after),oldMap=new Map(old.entries.map(x=>[x.path,x])),newMap=new Map(now.entries.map(x=>[x.path,x]));
  nodes.push({path,baseline_sha:before,current_sha:after,baseline_entries:old.entries,current_entries:now.entries});
  for(const [name,e] of oldMap){
   const target=newMap.get(name),full=path?path+"/"+name:name;
   if(!target){dels.push({path:full,before:e});continue;}
   if(e.mode!==target.mode||e.type!==target.type){mods.push({path:full,before:e,after:target});continue;}
   if(e.type==="tree"){await compare(e.sha,target.sha,full);}else if(e.sha!==target.sha){mods.push({path:full,before:e,after:target});}
  }
  for(const [name,e] of newMap)if(!oldMap.has(name)){const full=path?path+"/"+name:name;if(e.type==="tree")await compare(null,e.sha,full);else adds.push({...e,path:full});}
 }
 await compare(p.parent_tree,w.candidate.tree,"");
 check("entire_candidate_additive_only",mods.length===0&&dels.length===0&&adds.length===105&&nodes.length===54,{additions:adds.length,changed_nodes:nodes.length,replacements:mods,deletions:dels});
 check("complete_overlay_leaf_set",eq(list(adds),list(w.overlay.additions))&&eq(adds.map(x=>x.path).sort(),p.planned_additions.slice().sort()),{count:adds.length});
 const actualNodes=new Map(nodes.map(n=>[n.path,n]));
 for(const n of w.overlay.nodes){const actual=actualNodes.get(n.path);check("complete_changed_node_"+(n.path||"/"),!!actual&&actual.baseline_sha===n.baseline_sha&&actual.current_sha===n.current_sha&&eq(list(actual.baseline_entries),list(n.baseline_entries))&&eq(list(actual.current_entries),list(n.current_entries)),{path:n.path,before:n.baseline_sha,after:n.current_sha,entry_count:actual?.current_entries.length});}
 for(const node of rt.complete_canonical_nodes){const actual=await readTree(node.sha);check("fresh_inherited_canonical_"+node.sha,G.treeHash(node.entries)===node.sha&&eq(list(node.entries),list(actual.entries)),{sha:node.sha,entries:actual.entries.length});}
 for(const [path,record] of Object.entries(w.all_candidate_and_checkout_paths)){
  const actual=await resolve(w.candidate.tree,path);
  check("fresh_complete_path_"+path,actual.exists===record.present&&actual.exists&&actual.sha===record.entry.sha&&actual.mode===record.entry.mode&&actual.type===record.entry.type&&actual.size===record.entry.size,{path,entry:{mode:actual.mode,type:actual.type,sha:actual.sha,size:actual.size},chain:actual.chain.map(x=>x.sha)});
  bindings[path]=actual;
 }
 for(const row of rt.inherited_paths){
  const here=bindings[row.path]||await resolve(w.candidate.tree,row.path),par=await resolve(p.parent_tree,row.path),base=await resolve(p.actually_executed_baseline.tree,row.path);
  check("all85_inherited_exact_"+row.path,here.exists&&par.exists&&base.exists&&here.sha===par.sha&&here.sha===base.sha&&here.sha===row.parent.entry.sha&&here.sha===row.baseline.entry.sha&&here.mode===par.mode&&here.mode===base.mode&&here.size===par.size&&here.size===base.size,{path:row.path,entry:{mode:here.mode,type:here.type,sha:here.sha,size:here.size},body_access:row.body_access});
 }
 for(const row of manifest.payloads){
  const pin=load(N+"pin_"+row.git_blob);
  check("full_author_payload_"+row.path,!!pin&&pin.git_blob===row.git_blob&&pin.sha256===row.sha256&&pin.bytes===row.bytes,{path:row.path,pin});
  if(row.storage==="selected candidate"){
   const actual=bindings[row.path]||await resolve(w.candidate.tree,row.path);
   check("author_body_current_candidate_"+row.path,actual.exists&&actual.type==="blob"&&actual.mode==="100644"&&actual.sha===row.git_blob&&actual.size===row.bytes,{path:row.path,pin});
  }
 }
 const baselinePacket=JSON.parse(load(N+"body_"+p.actually_executed_baseline.source_packet.git_blob));
 for(const [role,pin] of Object.entries(baselinePacket.controls)){
  const path=role==="workflow"?baselinePacket.workflow_path:baselinePacket.files.find(x=>x.git_blob===pin.git_blob)?.path;
  check("baseline_control_path_declared_"+role,typeof path==="string",{role,path,pin});
  const actual=await resolve(baseline.tree.sha,path);
  check("fresh_executed_control_binding_"+role,actual.exists&&actual.sha===pin.git_blob&&actual.size===pin.bytes,{role,path,sha:actual.sha,size:actual.size});
 }
 check("all_runtime_paths_currently_bound",p.checkout_paths.length===148&&p.checkout_paths.every(path=>bindings[path]?.exists)&&rt.inherited_paths.length===85,{checkout:148,inherited:85,new_runtime:63});
 check("all107_primary_payloads_exact",manifest.payloads.length===107&&manifest.payloads.reduce((s,r)=>s+r.bytes,0)===12917979,{payloads:107,bytes:12917979});
 store(N+"checks",checks);store(N+"tree_review",{schema:"p196.three-repair-preparation-independent-fresh-whole-tree.v1",status:"PASS",candidate:w.candidate,commit_metadata:{candidate,parent,baseline},nodes,additions:adds,replacements:mods,deletions:dels,complete_path_bindings:bindings,inherited_paths:rt.inherited_paths,checkout_paths:p.checkout_paths,fresh_complete_tree_readbacks:(load(N+"fresh_tree_shas")||[]).map(s=>load(N+"tree_"+s)),full_author_inventory:load(N+"author_full_readback"),statistics:{additions:105,changed_nodes:54,union_paths:Object.keys(bindings).length,checkout_paths:148,inherited_paths:85,new_runtime_paths:63,ordinary_author_payloads:107,author_bytes:12917979},opaque_body_reads:0});
 return {checks:checks.length,additions:105,nodes:54,paths:Object.keys(bindings).length,checkout:148};
}

export { parsePythonLiteral, verifyExactDerivations, verifyRepairAdapter, verifyInputsAndStaging, verifyWholeTree };
