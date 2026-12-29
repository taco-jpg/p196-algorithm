function reviewNative242Repair01Controls(){
 const H=eval("(function(){"+load("root198_hash_helpers_code")+"})()"),f=load("root242r1_controller_files"),d=load("root242r1_exact_control_delta"),md=load("root242r1_exact_metadata_delta"),desc=load("root242r1_control_author_descriptor"),checks=[],eq=(a,b)=>H.canon(a)===H.canon(b),clone=x=>JSON.parse(JSON.stringify(x));
 const check=(name,pass)=>checks.push({name,pass:!!pass}),pin=(body,p)=>["bytes","sha256","git_blob_sha1"].every(k=>H.fingerprint(body)[k]===p[k]);
 for(const row of load("root242r1_control_author_index").entries)check("complete current/direct immutable body:"+row.path,pin(f[row.path],row));
 for(const [label,path]of[["runner","HOSTED_RUNNER.py"],["workflow","HOSTED_WORKFLOW.yml.txt"]]){
  const base="reference/baseline242/"+path,ops=d[label+"_groups"];let fw=f[base],iv=f[path];
  check(label+" exact actual242 baseline",fw===load("root242_controller_files")[path]&&pin(fw,d["baseline_"+label]));
  check(label+" exact repaired adapter",pin(iv,d["current_"+label]));
  for(const op of ops){check(label+" current forward occurrence:"+op.label,fw.split(op.before).length-1===op.occurrences);fw=fw.split(op.before).join(op.after);}
  for(const op of [...ops].reverse()){check(label+" current inverse occurrence:"+op.label,iv.split(op.after).length-1===op.occurrences);iv=iv.split(op.after).join(op.before);}
  check(label+" whole forward outside engine invariant",fw===f[path]);check(label+" whole inverse outside engine invariant",iv===f[base]);
 }
 function patched(body,doc,inverse){
  let root=JSON.parse(body);
  const ops=inverse?[...doc.operations].reverse():doc.operations;
  for(const op of ops){
   if(!Array.isArray(op.path)||op.path.length===0)throw Error("Unexpected root operation");
   let parent=root;for(const k of op.path.slice(0,-1))parent=parent[k];
   const key=op.path.at(-1),kind=inverse?({add:"remove",remove:"add",replace:"replace"})[op.op]:op.op,before=inverse?op.after:op.before,after=inverse?op.before:op.after,has=Object.prototype.hasOwnProperty.call(parent,key);
   if(kind!=="add"&&(!has||!eq(parent[key],before)))throw Error(doc.path+" metadata preimage:"+op.path.join("/"));
   if(kind==="replace")parent[key]=clone(after);
   else if(kind==="remove"){if(Array.isArray(parent))parent.splice(key,1);else delete parent[key];}
   else if(kind==="add"){if(Array.isArray(parent))parent.splice(key,0,clone(after));else{if(has)throw Error("Existing add field");parent[key]=clone(after);}}
   else throw Error("Unknown metadata op");
  }
  for(const g of doc.object_order_groups){
   let value=root;for(const k of g.path)value=value[k];
   const order=inverse?g.before:g.after;if(!eq([...Object.keys(value)].sort(),[...order].sort()))throw Error("Object order key mismatch:"+doc.path);
   const rebuilt=Object.fromEntries(order.map(k=>[k,value[k]]));
   if(g.path.length===0)root=rebuilt;else{let parent=root;for(const k of g.path.slice(0,-1))parent=parent[k];parent[g.path.at(-1)]=rebuilt;}
  }
  return JSON.stringify(root,null,2)+"\n";
 }
 for(const doc of md.documents){const base=f["reference/baseline242/"+doc.path],current=f[doc.path];check("metadata actual baseline pin:"+doc.path,pin(base,doc.before));check("metadata candidate pin:"+doc.path,pin(current,doc.after));check("metadata whole forward:"+doc.path,patched(base,doc,false)===current);check("metadata whole inverse:"+doc.path,patched(current,doc,true)===base);}
 check("six runner/eight workflow/nine metadata exact delta",d.runner_groups.length===6&&d.workflow_groups.length===8&&md.documents.length===9&&md.documents.reduce((n,x)=>n+x.operations.length,0)===322&&md.documents.reduce((n,x)=>n+x.object_order_groups.length,0)===17);
 const parser=eval("("+load("root516_python_data_literal_parser_code")+")"),targets=parser(f["HOSTED_RUNNER.py"].match(/^TARGETS = (.*)$/m)[1]),priorTargets=parser(f["reference/baseline242/HOSTED_RUNNER.py"].match(/^TARGETS = (.*)$/m)[1]),t=targets[0],old=priorTargets[0],spec=JSON.parse(f["TARGET_SPECIFICATION.json"]),input=JSON.parse(f["INPUT_BINDINGS.json"]),q=JSON.parse(f["QUERY_INVENTORY.json"]),a=JSON.parse(f["ACTIVATION.TEMPLATE.json"]),baseA=JSON.parse(f["reference/baseline242/ACTIVATION.TEMPLATE.json"]),auth=JSON.parse(f["CURRENT_SOURCE_AUTHORITY.json"]),closure=JSON.parse(f["SOURCE_IMPORT_CLOSURE.json"]);
 check("sole target repeated data views agree",targets.length===1&&eq(t,spec)&&eq(input.ordered_targets,targets));
 const editable=new Set(["source_pin","source_git_sha1","source_review_blob","source_review_publication","source_review_path","source_review_origin","source_review_scope","source_origin_publication","source_origin_root","source_status"]);
 check("all target fields outside repaired source and provenance unchanged",eq(Object.fromEntries(Object.entries(old).filter(([k])=>!editable.has(k))),Object.fromEntries(Object.entries(t).filter(([k])=>!editable.has(k)))));
 check("source is exact genuine two-edit repair",pin(f["source/OneEightLow111FourLowerFiniteExit.lean.txt"],desc.source)&&f["source/OneEightLow111FourLowerFiniteExit.lean.txt"]===load("root242r1_source_raw")&&t.source_git_sha1==="c48fe9d5bce031b5a0e61c6cc5ac5ed03427bfa6");
 check("full literal audit remains byte-identical",pin(f["source/OneEightLow111FourLowerFiniteExitAudit.lean.txt"],desc.full_audit)&&f["source/OneEightLow111FourLowerFiniteExitAudit.lean.txt"]===load("root242_original_audit_raw"));
 check("source peer exactly genuine published repair",pin(f["source_peer/CURRENT_SOURCE_REVIEW.json"],desc.genuine_source_peer)&&t.source_review_blob==="f7d9a11e7801cc290680a6fefa169c8c6921927f"&&t.source_review_publication===load("root242r1_genuine_source_publication_published").commit&&auth.peer_publication===t.source_review_publication);
 check("query inventory full17/17 four-plus-four preserved",eq(q.public_arities,[17,17])&&eq(q.full_literal_arities,[17,17])&&q.literal_declarations===2&&q.source_output_count===4&&q.audit_output_count===4&&eq(q.source_commands,t.source_commands)&&eq(q.source_queries,t.source_queries)&&eq(q.audit_commands,t.audit_commands)&&eq(q.audit_queries,t.audit_queries)&&eq(q.allowed_axioms,["propext","Classical.choice","Quot.sound"])&&eq(q.forbidden_axioms,["sorryAx"]));
 check("all selected providers and53 history bytes unchanged",f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]===load("root242_controller_files")["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]&&H.fingerprint(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).git_blob_sha1==="d76c6e793b80a1abfbb42aa96a542de16e27a744"&&f["ACCEPTED_OBJECT_IDENTITIES_53.json"]===load("root242_controller_files")["ACCEPTED_OBJECT_IDENTITIES_53.json"]);
 check("closure counts37/53/82/85535160",closure.selected_total===37&&closure.historical_identity_count===53&&closure.encoded_parts===82&&closure.total_object_bytes===85535160&&closure.target_is_provider===false);
 check("actual240 donor and Std unchanged",f["ACTUAL240_SUPPLIER_JOIN.json"]===load("root242_controller_files")["ACTUAL240_SUPPLIER_JOIN.json"]&&f["STANDARD_LIBRARY_PINS.json"]===load("root242_controller_files")["STANDARD_LIBRARY_PINS.json"]);
 check("same resource and fixed target bounds",eq(a.limits,baseA.limits)&&a.runner_budget_seconds===baseA.runner_budget_seconds&&a.maximum_new_targets===1&&eq(a.target_order,["OneEightLow111FourLowerFiniteExit"])&&eq(a.provider_restoration,baseA.provider_restoration));
 check("disabled fresh authority remains empty",a.enabled===false&&a.activation_id===null&&a.approved_preparation_commit===null&&a.current_control_review_pin===null&&a.task===null&&a.approved_task_id===null&&a.required_current_control_review===null&&a.required_original_failure_closure===null&&a.no_actual_activation_created===true&&!f["ACTIVATION.json"]);
 check("current hashes joined to template",a.approved_runner_sha256===H.fingerprint(f["HOSTED_RUNNER.py"]).sha256&&a.approved_workflow_sha256===H.fingerprint(f["HOSTED_WORKFLOW.yml.txt"]).sha256);
 check("actual original consumed activation exact",f["reference/baseline242/ACTIVATION.CONSUMED.json"]===load("root242_native_activation_raw"));
 const fail=JSON.parse(f["ORIGINAL_FAILURE_PREREQUISITES.json"]),actual=load("root242_native_run_binding"),closed=load("root516_current_checkpoint").original242_full_failure_closed,cost=load("root516_current_prior_accounting").unique_native242_failed_reconciliation;
 check("historical failed original binding exact",eq(fail.original_native,actual)&&fail.raw_log_identity===null&&fail.whole_wrapper_seconds===null&&fail.reported_raw_bytes===2386&&fail.rendered_bytes===2385);
 check("new full original failure actually published before activation",closed?.status==="COMPLETE_ORIGINAL_FAILED_RECEIPT_ZERO_ADMISSION"&&closed.admitted===false&&closed.publication==="78f42645c2951d70f7bc9b9bbdb6c96e5ccc0425"&&closed.log.git_blob_sha1==="5a868ce5deafa86cb8eccf693040e80b99603d9d");
 check("exact full wrapper charged once not leaf",cost?.run_id===actual.run_id&&cost.counted_once===true&&cost.whole_original_charge_seconds==="62.753494684"&&cost.leaf_seconds_included_not_added==="25.850446370"&&load("root198_current_known_lower_bound")===load("root516_current_prior_accounting").all_column50_known_lower_bound_seconds);
 check("both reserved832 first-native scopes were performed",load("rootQ01_native_run_binding")?.job_conclusion==="failure"&&load("rootA7_native_run_binding")?.job_conclusion==="success"&&!!load("rootA7_accepted_publication_published"));
 store("root242r1_current_peer_binding_checks",checks);store("root242r1_exact_target_specs",targets);
 if(checks.some(x=>!x.pass))throw Error("Root current242repair01 control review:"+checks.filter(x=>!x.pass).map(x=>x.name).join("; "));
 return {checks:checks.length,passed:checks.length,metadata_ops_verified_forward_inverse:322,old_suites_rerun:0,native_executions:0};
}
