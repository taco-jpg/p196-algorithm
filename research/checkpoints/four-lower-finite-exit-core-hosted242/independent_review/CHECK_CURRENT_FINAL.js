return function review242Final(H,F,sidecars,cache,early,metadata,inventory) {
 const rows=[],details=[],add=(id,pass)=>rows.push({id,pass:pass===true});
 const clone=x=>JSON.parse(JSON.stringify(x));
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob_sha1:x.git_blob_sha1,mode:x.mode});
 const rawpin=(raw,p)=>typeof raw==="string"&&eq(H.fingerprint(raw),pin(p));
 const desc=JSON.parse(sidecars.descriptor),index=JSON.parse(sidecars.index),readback=JSON.parse(sidecars.readback),carrier=JSON.parse(sidecars.carrier);
 const doc=JSON.parse(F["DOCSTRING_CORRECTION.json"]),schema=JSON.parse(F["MANIFEST_SCHEMA_CORRECTION.json"]),delta=JSON.parse(F["EXACT_CONTROLLER_DELTA.json"]),pendingDelta=JSON.parse(F["PENDING_TO_FINAL_RUNNER_DELTA.json"]);
 function span(id,before,after,g){add(id+"_unique_forward",before.split(g.before).length-1===g.count);add(id+"_whole_forward",before.split(g.before).join(g.after)===after);add(id+"_unique_inverse",after.split(g.after).length-1===g.count);add(id+"_whole_inverse",after.split(g.after).join(g.before)===before);}
 span("docstring",early.runner,F["HOSTED_RUNNER.py"],doc.exact_span);
 span("manifest_schema",metadata.closed37,F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"],schema.exact_span);
 add("docstring_actual37_fresh_root",doc.exact_span.after==='"""Disabled sole242 lower-four finite exit;37 accepted providers include original admitted240repair01; fresh Root activation required."""');
 add("restored_engine_schema",JSON.parse(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).schema==="p196-closed-accepted-object-carriers-v1");
 add("runner_schema_guard_unmodified",F["HOSTED_RUNNER.py"].includes('closure.get("schema") == "p196-closed-accepted-object-carriers-v1"'));
 const oldRunner=H.fingerprint(early.runner),newRunner=H.fingerprint(F["HOSTED_RUNNER.py"]),newWorkflow=H.fingerprint(F["HOSTED_WORKFLOW.yml.txt"]),newManifest=H.fingerprint(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]);
 span("workflow_runner_hash_only",early.workflow,F["HOSTED_WORKFLOW.yml.txt"],{before:oldRunner.sha256,after:newRunner.sha256,count:2});
 const wantedDelta=JSON.parse(early.executable_delta);wantedDelta.current_runner=newRunner;wantedDelta.current_workflow=newWorkflow;wantedDelta.runner_groups[0].after=doc.exact_span.after;wantedDelta.workflow_groups.find(x=>x.id==="exact_runner_hash").after=newRunner.sha256;
 add("prior17_10_exact_delta_coverage_retained",eq(delta,wantedDelta));
 add("no_target_source_audit_change",rawpin(F["source/OneEightLow111FourLowerFiniteExit.lean.txt"],inventory.source)&&rawpin(F["source/OneEightLow111FourLowerFiniteExitAudit.lean.txt"],inventory.full_audit));
 const ins=JSON.parse(F["INPUT_BINDINGS.json"]),templ=JSON.parse(F["ACTIVATION.TEMPLATE.json"]);
 const wantedInputs=JSON.parse(early.inputs);
 for(const k of ["runner","workflow","activation_template","closed37","exact_controller_delta","pending_final_delta"])wantedInputs.pins[k]=H.fingerprint(F[ins.pin_paths[k]]);
 add("inputs_only_dependent_pin_changes",eq(ins,wantedInputs));
 const wantedTemplate=JSON.parse(early.template);wantedTemplate.approved_runner_sha256=newRunner.sha256;wantedTemplate.approved_workflow_sha256=newWorkflow.sha256;wantedTemplate.closed_manifest_pin=[newManifest.bytes,newManifest.sha256];
 add("template_only_dependent_pin_changes",eq(templ,wantedTemplate));
 const beforePending=JSON.parse(cache["877cb1c75a8fccb31cab00961a0c23e8a2fd8d8e"]).files["HOSTED_RUNNER.PENDING.py.txt"];
 add("pending_runner_exact_origin",rawpin(beforePending,pendingDelta.pending_runner));
 add("pending_current_runner_exact_origin",rawpin(F["HOSTED_RUNNER.py"],pendingDelta.current_runner));
 add("pending_exact_four_groups",pendingDelta.groups.length===4&&eq(pendingDelta.groups.map(x=>x.id),["bind_actual_identity53","bind_actual_identity53_Git","sole242_activation_status","final_accepted_donor_description"]));
 let pf=beforePending;for(const g of pendingDelta.groups){add("pending_forward_"+g.id,pf.split(g.before).length-1===g.count);pf=pf.split(g.before).join(g.after);}add("pending_whole_forward",pf===F["HOSTED_RUNNER.py"]);
 let pi=F["HOSTED_RUNNER.py"];for(const g of [...pendingDelta.groups].reverse()){add("pending_inverse_"+g.id,pi.split(g.after).length-1===g.count);pi=pi.split(g.after).join(g.before);}add("pending_whole_inverse",pi===beforePending);
 const unchangedMap={identity53:"ACCEPTED_OBJECT_IDENTITIES_53.json",closure_graph:"SOURCE_IMPORT_CLOSURE.json",target:"TARGET_SPECIFICATION.json",current_accounting:"CURRENT_PREPARATION_ACCOUNTING.json",actual_supplier_closure:"ACTUAL240_SUPPLIER_JOIN.json",query_inventory:"QUERY_INVENTORY.json",baseline_actual:"BASELINE_ACTUAL_BINDINGS.json",current_source_authority:"CURRENT_SOURCE_AUTHORITY.json",activation_requirements:"ROOT_ACTIVATION_REQUIREMENTS.json"};
 for(const [k,path]of Object.entries(unchangedMap))add("retained_139_reading_"+k,F[path]===metadata[k]);
 add("source_peer_whole_unchanged",F["source_peer/CURRENT_SOURCE_REVIEW.json"]===cache["efb293f7d5a91859335a50065f48fec39ffb0cbb"]);
 const md=JSON.parse(F["EXACT_METADATA_DELTA.json"]);
 add("metadata_document_count",md.document_count===9&&md.documents.length===9);
 add("metadata_operation_count",md.operation_count===544&&md.documents.reduce((n,d)=>n+d.operations.length,0)===544);
 add("metadata_order_group_count",md.order_group_count===25&&md.documents.reduce((n,d)=>n+d.object_order_groups.length,0)===25);
 function get(root,path){let p=root;for(const k of path){if(p===null||typeof p!=="object"||!Object.hasOwn(p,k))throw Error("Missing path "+JSON.stringify(path));p=p[k];}return p;}
 function apply(root,op){
  if(!Array.isArray(op.path)||op.path.length===0)throw Error("Nonleaf edit");
  const parent=get(root,op.path.slice(0,-1)),key=op.path.at(-1);
  if(op.op==="add"){
   if(Array.isArray(parent)){if(!Number.isInteger(key)||key<0||key>parent.length)throw Error("Array insertion bound");parent.splice(key,0,clone(op.after));}
   else{if(Object.hasOwn(parent,key))throw Error("Existing addition path");parent[key]=clone(op.after);}
  }else{
   if(!Object.hasOwn(parent,key)||!eq(parent[key],op.before))throw Error("Wrong exact preimage at "+JSON.stringify(op.path));
   if(op.op==="replace")parent[key]=clone(op.after);
   else if(op.op==="remove"){if(Array.isArray(parent))parent.splice(key,1);else delete parent[key];}
   else throw Error("Unsupported operation");
  }
  return root;
 }
 function reorder(root,g,side){
  const obj=get(root,g.path),keys=g[side+"_keys"];
  if(obj===null||typeof obj!=="object"||Array.isArray(obj)||!eq(Object.keys(obj).sort(),keys.slice().sort())||new Set(keys).size!==keys.length)throw Error("Wrong order-group keys");
  const ordered=Object.fromEntries(keys.map(k=>[k,obj[k]]));
  if(g.path.length===0)return ordered;const parent=get(root,g.path.slice(0,-1));parent[g.path.at(-1)]=ordered;return root;
 }
 for(const d of md.documents){
  const before=cache[d.before.git_blob_sha1],after=F[d.path];
  add("metadata_before_pin_"+d.path,rawpin(before,d.before));add("metadata_after_pin_"+d.path,rawpin(after,d.after));
  add("metadata_counts_"+d.path,d.operation_count===d.operations.length&&d.order_group_count===d.object_order_groups.length);
  let f=JSON.parse(before),ok=true,message=null;
  try{for(const o of d.operations)f=apply(f,o);}catch(e){ok=false;message=String(e);}
  add("metadata_forward_conditions_"+d.path,ok);add("metadata_forward_values_"+d.path,ok&&eq(f,JSON.parse(after)));
  try{for(const g of d.object_order_groups)f=reorder(f,g,"after");}catch(e){ok=false;message=String(e);}
  add("metadata_whole_forward_"+d.path,ok&&JSON.stringify(f,null,2)+"\n"===after);
  let inv=JSON.parse(after),invOK=true,invMessage=null;
  try{for(const o of [...d.operations].reverse()){const q=o.op==="replace"?{op:"replace",path:o.path,before:o.after,after:o.before}:o.op==="add"?{op:"remove",path:o.path,before:o.after}:{op:"add",path:o.path,after:o.before};inv=apply(inv,q);}}catch(e){invOK=false;invMessage=String(e);}
  add("metadata_inverse_conditions_"+d.path,invOK);add("metadata_inverse_values_"+d.path,invOK&&eq(inv,JSON.parse(before)));
  try{for(const g of d.object_order_groups)inv=reorder(inv,g,"before");}catch(e){invOK=false;invMessage=String(e);}
  add("metadata_whole_inverse_"+d.path,invOK&&JSON.stringify(inv,null,2)+"\n"===before);
  details.push({path:d.path,operations:d.operations.length,orders:d.object_order_groups.length,forward_error:message,inverse_error:invMessage});
 }
 add("carrier_exact29_body_set",carrier.file_count===29&&Object.keys(F).length===29&&eq(Object.keys(F).sort(),index.current_members.filter(x=>x.role==="current").map(x=>x.path).sort()));
 add("index53_complete_counts",index.current_body_count===29&&index.operative_member_count===30&&index.retained_origin_count===23&&index.total_member_count===53&&index.current_members.length===30&&index.retained_origins.length===23);
 for(const r of index.current_members){
   const raw=r.path==="STANDARD_LIBRARY_PINS.json"?metadata.standard_library:F[r.path];
   add("current_origin_"+r.path,rawpin(raw,r)&&r.origin.kind==="standalone_git_blob"&&r.origin.blob_sha===r.git_blob_sha1);
 }
 for(const r of index.retained_origins)add("retained_origin_"+r.label,rawpin(cache[r.git_blob_sha1],r)&&r.origin.kind==="standalone_git_blob"&&r.origin.blob_sha===r.git_blob_sha1);
 add("readback_current29_exact",readback.current_body_count===29&&readback.current_members.length===29&&readback.current_members.every(r=>rawpin(F[r.path],r)&&r.complete_whole_readback===true));
 add("readback_runtime_exact",rawpin(metadata.standard_library,readback.required_operative_runtime_metadata));
 for(const [key,path]of Object.entries(ins.pin_paths)){const raw=path==="STANDARD_LIBRARY_PINS.json"?metadata.standard_library:F[path];add("input_current_pin_"+key,rawpin(raw,ins.pins[key]));}
 for(const [key,field]of [["carrier","carrier"],["index","member_origin_index"],["readback","whole_readback"],["main","main"]])add("descriptor_"+field+"_pin",rawpin(sidecars[key],desc[field]));
 add("descriptor_current_executables",rawpin(F["HOSTED_RUNNER.py"],desc.runner)&&rawpin(F["HOSTED_WORKFLOW.yml.txt"],desc.workflow)&&rawpin(F["INPUT_BINDINGS.json"],desc.input)&&rawpin(F["ACTIVATION.TEMPLATE.json"],desc.activation_template));
 add("descriptor_current_deltas",rawpin(F["EXACT_CONTROLLER_DELTA.json"],desc.executable_delta)&&rawpin(F["EXACT_METADATA_DELTA.json"],desc.metadata_delta)&&rawpin(F["PENDING_TO_FINAL_RUNNER_DELTA.json"],desc.pending_to_final_delta));
 add("descriptor_no_current_approval_or_authority",desc.fresh_task===null&&desc.fresh_control_peer===null&&desc.activation===null&&desc.operative_ledger===null);
 add("source_query17_17_4_4_retained",eq(desc.interfaces,[17,17])&&eq(desc.outputs,[4,4])&&rawpin(F["source/OneEightLow111FourLowerFiniteExit.lean.txt"],desc.source)&&rawpin(F["source/OneEightLow111FourLowerFiniteExitAudit.lean.txt"],desc.full_audit));
 const pre=JSON.parse(cache["d9ed88f513292f56689d6de8d03b16320b12d60a"]).files;
 add("both_rejected_preimages_preserved",pre["HOSTED_RUNNER.py"]===early.runner&&pre["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]===metadata.closed37);
 add("author141_and39_retained_not_rerun",cache["8c24f77341ba3e06d14a5ff89f3aa1522dc165a6"]===pre["AUTHOR_CURRENT_DATA.json"]&&typeof cache["e8a5f19784139daf35151c76e3780aa3ca14f6a4"]==="string");
 return {schema:"p196-cap-native242-final-current-comparisons-v1",comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),rows,metadata:details,retained_prior_passing_observations:247,retained_prior_components:{donor:15,executable:93,closure:139},preimage_manifest_schema_failure_retained:true,current_candidate_source_or_engine_change_by_reviewer:0,execution:{native:0,controller:0,provider:0,source_suite:0,old_suite:0,author_suite:0,opaque_receipt_JSON_parse:0}};
};
