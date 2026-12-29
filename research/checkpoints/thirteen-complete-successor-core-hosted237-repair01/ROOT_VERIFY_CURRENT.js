function reviewCurrent237RepairControls(){
 const H=eval("(function(){"+load("root198_hash_helpers_code")+"})()"),P=eval("("+load("root198_python_data_literal_reader_code")+")"),f=load("root237r1_current_all_author_files"),cache=load("root797_whole_text_by_git"),d=load("root237r1_control_correction_descriptor"),checks=[],eq=(a,b)=>H.canon(a)===H.canon(b),check=(name,pass)=>checks.push({name,pass:!!pass});
 const delta=JSON.parse(f["EXACT_CONTROLLER_DELTA.json"]),baselineRoot="history/actual237transport01/";
 function applyGroups(raw,groups,reverse){let value=raw;for(const g of (reverse?[...groups].reverse():groups)){const before=reverse?g.after:g.before,after=reverse?g.before:g.after;if(value.split(before).length-1!==g.occurrences)throw Error("Exact span "+g.name);value=value.split(before).join(after);}return value;}
 for(const [path,groups]of[["HOSTED_RUNNER.py",delta.runner_groups],["HOSTED_WORKFLOW.yml.txt",delta.workflow_groups]]){
  check("whole current forward:"+path,applyGroups(f[baselineRoot+path],groups,false)===f[path]);
  check("whole actual baseline inverse:"+path,applyGroups(f[path],groups,true)===f[baselineRoot+path]);
 }
 check("only reviewed six and eight executable edits",delta.runner_groups.length===6&&delta.workflow_groups.length===8);
 const md=JSON.parse(f["EXACT_METADATA_DELTA.json"]);
 function replayDocument(raw,doc,reverse){
  let value=JSON.parse(raw);const copy=x=>JSON.parse(JSON.stringify(x));const at=path=>path.reduce((v,k)=>v[k],value);
  const operations=reverse?[...doc.operations].reverse():doc.operations;
  for(const item of operations){const op=reverse?({add:"remove",remove:"add",replace:"replace"})[item.op]:item.op,old=reverse?item.after:item.before,next=reverse?item.before:item.after;
   if(!item.path.length){if(op!=="replace"||!eq(value,old))throw Error("root metadata preimage");value=copy(next);continue;}
   const parent=at(item.path.slice(0,-1)),key=item.path.at(-1);
   if(op!=="add"&&!eq(parent[key],old))throw Error("metadata preimage:"+JSON.stringify(item.path));
   if(op==="remove"){if(Array.isArray(parent))parent.splice(key,1);else delete parent[key];}
   else if(op==="add"){if(Array.isArray(parent))parent.splice(key,0,copy(next));else{if(Object.prototype.hasOwnProperty.call(parent,key))throw Error("metadata add duplicate");parent[key]=copy(next);}}
   else parent[key]=copy(next);
  }
  for(const order of [...(doc.object_order_groups??[])].sort((a,b)=>b.path.length-a.path.length)){const target=at(order.path),keys=reverse?order.before_keys:order.after_keys;if(!eq(Object.keys(target).sort(),[...keys].sort()))throw Error("metadata keys");const ordered={};keys.forEach(k=>ordered[k]=target[k]);if(order.path.length)at(order.path.slice(0,-1))[order.path.at(-1)]=ordered;else value=ordered;}
  return JSON.stringify(value,null,2)+"\n";
 }
 for(const doc of md.documents){const before=cache[doc.before.git_blob_sha1],after=cache[doc.after.git_blob_sha1];check("retained metadata exact forward:"+doc.path,replayDocument(before,doc,false)===after);check("retained metadata exact inverse:"+doc.path,replayDocument(after,doc,true)===before);}
 const correction=JSON.parse(f["EXACT_ORDERED_TARGET_CORRECTION.json"]),oldInput=cache[correction.before.git_blob_sha1],newInput=f["INPUT_BINDINGS.json"];
 check("complete target-row successor forward",replayDocument(oldInput,correction,false)===newInput);
 check("complete target-row successor inverse",replayDocument(newInput,correction,true)===oldInput);
 check("one target-row correction only",correction.operations.length===1&&eq(correction.operations[0].path,["ordered_targets",0])&&correction.operations[0].op==="replace");
 const input=JSON.parse(newInput),old=JSON.parse(f[baselineRoot+"INPUT_BINDINGS.json"]),template=JSON.parse(f["ACTIVATION.TEMPLATE.json"]),oldTemplate=JSON.parse(f[baselineRoot+"ACTIVATION.TEMPLATE.json"]),target=JSON.parse(f["TARGET_SPECIFICATION.json"]),targets=P(f["HOSTED_RUNNER.py"].match(/^TARGETS = (.+)$/m)[1]),priorTargets=P(f[baselineRoot+"HOSTED_RUNNER.py"].match(/^TARGETS = (.+)$/m)[1]);
 check("one identical operative target in runner document and inputs",targets.length===1&&eq(targets,[target])&&eq(input.ordered_targets,targets));
 const permitted=new Set(["source_origin_handoff","source_origin_status","source_review_blob","source_review_publication","source_review_path","source_review_scope","source_pin","source_git_sha1","prior_source_review_blob","prior_source_review_publication","source_review_local_path","source_review_origin"]);
 const allKeys=new Set([...Object.keys(target),...Object.keys(priorTargets[0])]);for(const key of allKeys)if(!permitted.has(key))check("unchanged target semantics:"+key,eq(target[key],priorTargets[0][key]));
 for(const [key,path]of Object.entries(input.pin_paths)){const pin=input.pins[key],raw=f[path],actual=typeof raw==="string"?H.fingerprint(raw):null;check("current operative input pin:"+key,actual&&actual.bytes===pin.bytes&&actual.sha256===pin.sha256&&actual.git_blob_sha1===pin.git_blob_sha1);}
 check("exact reviewed repair source",target.source_git_sha1==="ec6ff5ab5b93b21bd5f084562345af0c175b74bc"&&H.fingerprint(f[input.pin_paths.source]).git_blob_sha1===target.source_git_sha1);
 check("full original audit exact",target.audit_git_sha1==="27388573e77d3b027356844cd71e484deeddb5fd"&&H.fingerprint(f[input.pin_paths.full_literal_audit]).git_blob_sha1===target.audit_git_sha1);
 check("genuine current source peer bound",H.fingerprint(f[input.pin_paths.source_peer]).git_blob_sha1==="63eaca892d06d66aa3604f624caf6dc3b07549b4"&&target.source_review_blob==="63eaca892d06d66aa3604f624caf6dc3b07549b4");
 for(const key of ["provider_selection","count_joins","resources","runner_budget_seconds","final_reserve_seconds","job_minutes","step_minutes","runtime","shared_failure_hook","approved_public_evidence_helper","bootstrap_retry_qualification"])check("unchanged original runtime contract:"+key,eq(input[key],old[key]));
 for(const key of ["target_order","maximum_new_targets","physical_custody_sha256","standard_pins_sha256","closed_manifest_pin","limits","runner_budget_seconds","provider_restoration"])check("unchanged activation contract:"+key,eq(template[key],oldTemplate[key]));
 const manifest=JSON.parse(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),identities=JSON.parse(f["ACCEPTED_OBJECT_IDENTITIES_55.json"]);
 check("39 selected and55 historical exact rows",manifest.objects.length===39&&identities.objects.length===55&&manifest.known_encoded_parts===92&&manifest.known_decoded_object_bytes===88785968);
 check("only leaf target absent from provider set",manifest.objects.every(x=>x.module!==target.module)&&eq(template.target_order,[target.module])&&template.maximum_new_targets===1);
 check("no fresh authority invented",template.enabled===false&&template.task===null&&template.approved_task_id===null&&template.activation_id===null&&template.approved_preparation_commit===null&&template.current_control_review_pin===null&&input.authority.enabled===false);
 check("unknown original cost retained",input.required_original_failure_before_activation.satisfied===false&&input.required_original_failure_before_activation.whole_wrapper_seconds===null&&input.accounting.exact_total===null&&input.accounting.actual_failed237transport01_whole_seconds===null&&input.accounting.old70705==="INTERRUPTED_UNKNOWN");
 const q=JSON.parse(f["QUERY_INVENTORY.json"]);check("full17 and2plus2 queries unchanged",q.public_arity===17&&q.full_literal_arity===17&&q.source_output_count===2&&q.audit_output_count===2&&eq(q.source_queries,target.source_queries)&&eq(q.audit_queries,target.audit_queries)&&eq(q.allowed_axioms,["propext","Classical.choice","Quot.sound"])&&eq(q.forbidden_axioms,["sorryAx"]));
 check("current workflow exact runner pin",f["HOSTED_WORKFLOW.yml.txt"].includes(d.operative.runner.sha256)&&template.approved_runner_sha256===d.operative.runner.sha256&&template.approved_workflow_sha256===d.operative.workflow.sha256);
 check("dedicated corrected paths",f["HOSTED_RUNNER.py"].includes('PACKET = "'+d.proposed_root+'"')&&f["HOSTED_WORKFLOW.yml.txt"].includes(d.proposed_workflow));
 store("root237r1_current_root_control_checks",checks);if(checks.some(x=>!x.pass))throw Error("Current237 control review:"+checks.filter(x=>!x.pass).map(x=>x.name).join("; "));
 return {checks:checks.length,pass:true,whole_origin_bindings:load("root237r1_current_author_origin_checks").length,metadata_successor:1,old_suites_rerun:0,native:0};
}
