function reviewCurrent240RepairControls(){
 const H=eval("(function(){"+load("root198_hash_helpers_code")+"})()"),P=eval("("+load("root516_python_data_literal_parser_code")+")"),f=load("root240r1_current_live_files"),cache=load("root797_whole_text_by_git"),d=load("root240r1_control_author_descriptor"),checks=[],eq=(a,b)=>H.canon(a)===H.canon(b),check=(name,pass)=>checks.push({name,pass:!!pass});
 const delta=JSON.parse(f["EXACT_CONTROLLER_DELTA.json"]),base="history/actual_original240/";
 function apply(raw,groups,reverse){let v=raw;for(const g of(reverse?[...groups].reverse():groups)){const old=reverse?g.after:g.before,next=reverse?g.before:g.after;if(v.split(old).length-1!==g.count)throw Error("Exact current span:"+g.id);v=v.split(old).join(next);}return v;}
 for(const[path,groups]of[["HOSTED_RUNNER.py",delta.runner_groups],["HOSTED_WORKFLOW.yml.txt",delta.workflow_groups]]){check("whole forward:"+path,apply(f[base+path],groups,false)===f[path]);check("whole inverse to actual original:"+path,apply(f[path],groups,true)===f[base+path]);}
 check("seven runner and eight workflow groups only",delta.runner_groups.length===7&&delta.workflow_groups.length===8);
 const transport=delta.runner_groups.find(x=>x.id==="transport_1").after,priorAdmitted237=load("root237r1_controller_files")["HOSTED_RUNNER.py"];
 check("exact transport method already genuinely reviewed and actually used",priorAdmitted237.split(transport).length===2&&f["HOSTED_RUNNER.py"].split(transport).length===2);
 check("transport imports identical approved insertion",delta.runner_groups[0].before==="import urllib.request\n"&&delta.runner_groups[0].after==="import email.utils\nimport urllib.error\nimport urllib.request\n");
 const md=JSON.parse(f["EXACT_METADATA_DELTA.json"]);
 function replay(raw,doc,reverse){
  let v=JSON.parse(raw);const copy=x=>JSON.parse(JSON.stringify(x)),at=path=>path.reduce((o,k)=>o[k],v);
  for(const o of(reverse?[...doc.operations].reverse():doc.operations)){const op=reverse?({add:"remove",remove:"add",replace:"replace"})[o.op]:o.op,old=reverse?o.after:o.before,next=reverse?o.before:o.after;
   if(!o.path.length){if(op!=="replace"||!eq(v,old))throw Error("metadata root");v=copy(next);continue;}
   const parent=at(o.path.slice(0,-1)),key=o.path.at(-1);if(op!=="add"&&!eq(parent[key],old))throw Error("metadata preimage");
   if(op==="remove"){if(Array.isArray(parent))parent.splice(key,1);else delete parent[key];}
   else if(op==="add"){if(Array.isArray(parent))parent.splice(key,0,copy(next));else{if(Object.prototype.hasOwnProperty.call(parent,key))throw Error("duplicate metadata");parent[key]=copy(next);}}
   else parent[key]=copy(next);
  }
  for(const order of[...(doc.object_order_groups??[])].sort((a,b)=>b.path.length-a.path.length)){const target=at(order.path),keys=reverse?order.before_keys:order.after_keys;if(!eq(Object.keys(target).sort(),[...keys].sort()))throw Error("metadata order");const q={};keys.forEach(k=>q[k]=target[k]);if(order.path.length)at(order.path.slice(0,-1))[order.path.at(-1)]=q;else v=q;}
  return JSON.stringify(v,null,2)+"\n";
 }
 for(const doc of md.documents){const before=cache[doc.before.git_blob_sha1],after=cache[doc.after.git_blob_sha1];check("metadata forward:"+doc.path,replay(before,doc,false)===after);check("metadata inverse:"+doc.path,replay(after,doc,true)===before);}
 const input=JSON.parse(f["INPUT_BINDINGS.json"]),old=JSON.parse(f[base+"INPUT_BINDINGS.json"]),template=JSON.parse(f["ACTIVATION.TEMPLATE.json"]),oldTemplate=JSON.parse(f[base+"ACTIVATION.TEMPLATE.json"]),target=JSON.parse(f["TARGET_SPECIFICATION.json"]),targets=P(f["HOSTED_RUNNER.py"].match(/^TARGETS = (.+)$/m)[1]),oldTargets=P(f[base+"HOSTED_RUNNER.py"].match(/^TARGETS = (.+)$/m)[1]);
 check("complete one target row equal in runner specification and inputs",targets.length===1&&eq(targets,[target])&&eq(input.ordered_targets,targets));
 const allowed=new Set(["source_origin_handoff","source_review_blob","source_peer_descriptor","source_peer_readback","source_peer_carrier","source_review_scope","source_pin","source_git_sha1","source_review_publication_status","source_origin_publication","source_review_publication","source_origin_handoff_kind","prior_refinement_source_review_blob","prior_refinement_source_review_publication","prior_refinement_peer_metadata","source_origin_status","source_review_path","source_review_local_path","source_review_origin","source_author_carrier","source_author_index","source_author_readback"]);
 for(const key of new Set([...Object.keys(target),...Object.keys(oldTargets[0])]))if(!allowed.has(key))check("unchanged target contract:"+key,eq(target[key],oldTargets[0][key]));
 for(const[key,path]of Object.entries(input.pin_paths)){const pin=input.pins[key],body=f[path],actual=typeof body==="string"?H.fingerprint(body):null;check("exact complete operative input:"+key,actual&&actual.bytes===pin.bytes&&actual.sha256===pin.sha256&&actual.git_blob_sha1===pin.git_blob_sha1);}
 check("exact reviewed source and full audit",target.source_git_sha1==="cf4a3a98d520cb357f31ffef2784287d8bb98839"&&target.audit_git_sha1==="fc750bfe4e75a970124aa9688e42231a51908825");
 check("genuine Root59/16 source peer",target.source_review_blob==="bb8a6b30048c5a333e92b2edf8656323091d0a00"&&H.fingerprint(f["source_peer/CURRENT_SOURCE_REVIEW.json"]).git_blob_sha1===target.source_review_blob);
 for(const key of["provider_selection","count_joins","resources","runner_budget_seconds","final_reserve_seconds","job_minutes","step_minutes","runtime","shared_failure_hook","approved_public_evidence_helper","bootstrap_retry_qualification"])check("unchanged execution contract:"+key,eq(input[key],old[key]));
 for(const key of["target_order","maximum_new_targets","physical_custody_sha256","standard_pins_sha256","closed_manifest_pin","limits","runner_budget_seconds","provider_restoration"])check("unchanged activation contract:"+key,eq(template[key],oldTemplate[key]));
 const manifest=JSON.parse(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),ids=JSON.parse(f["ACCEPTED_OBJECT_IDENTITIES_52.json"]);
 check("whole original provider manifest unchanged",f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]===f[base+"CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]);
 check("whole original identity registry unchanged",f["ACCEPTED_OBJECT_IDENTITIES_52.json"]===f[base+"ACCEPTED_OBJECT_IDENTITIES_52.json"]);
 check("36 providers52 identities72 parts81937768 bytes",manifest.objects.length===36&&ids.objects.length===52&&manifest.known_encoded_parts===72&&manifest.known_decoded_object_bytes===81937768);
 check("no current target restored as a provider",manifest.objects.every(x=>x.module!==target.module)&&eq(template.target_order,[target.module])&&template.maximum_new_targets===1);
 check("fresh authority remains disabled and unset",template.enabled===false&&template.task===null&&template.approved_task_id===null&&template.activation_id===null&&template.approved_preparation_commit===null&&template.current_control_review_pin===null&&input.authority.enabled===false);
 const q=JSON.parse(f["QUERY_INVENTORY.json"]);check("full18and17 with original4plus4 queries",eq(q.public_arities,[18,17])&&eq(q.full_literal_arities,[18,17])&&q.literal_declarations===2&&q.source_queries.length===4&&q.audit_queries.length===4&&eq(q.source_queries,target.source_queries)&&eq(q.audit_queries,target.audit_queries)&&eq(q.allowed_axioms,["propext","Classical.choice","Quot.sound"]));
 check("current workflow runner and template pins",f["HOSTED_WORKFLOW.yml.txt"].includes(d.operative.runner.sha256)&&template.approved_runner_sha256===d.operative.runner.sha256&&template.approved_workflow_sha256===d.operative.workflow.sha256);
 check("dedicated source repair paths",f["HOSTED_RUNNER.py"].includes('PACKET = "'+d.proposed_root+'"')&&f["HOSTED_WORKFLOW.yml.txt"].includes(d.proposed_workflow));
 for(const scope of["240","240diag1"]){const closed=load("root516_current_checkpoint")["original"+scope+"_full_failure_closed"],cost=load("root516_current_prior_accounting")["unique_native"+scope+"_failed_reconciliation"];check("separate actual original closure available:"+scope,closed?.admitted===false&&closed?.publication&&closed.publication!=="SELF_AT_PUBLICATION"&&cost?.counted_once===true&&typeof cost.whole_original_charge_seconds==="string");}
 check("496 historical identities reused from complete original tree",load("root240r1_retained_tree_identity_checks").length===496&&load("root240r1_retained_tree_identity_checks").every(x=>x.pass));
 store("root240r1_current_root_control_checks",checks);if(checks.some(x=>!x.pass))throw Error("Current240 control review:"+checks.filter(x=>!x.pass).map(x=>x.name).join("; "));
 return {checks:checks.length,pass:true,whole_current_bodies:load("root240r1_current_live_origin_checks").length,retained_tree_identities:496,old_suites_rerun:0,native:0};
}
