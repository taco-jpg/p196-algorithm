function readPythonJsonConstant(text,name) {
  const line=text.split("\n").find(x=>x.startsWith(name+" = "));
  if(!line)throw Error("missing constant "+name);
  const raw=line.slice(name.length+3);let out="",quote=false,escaped=false;
  for(let i=0;i<raw.length;){
    const ch=raw[i];
    if(quote){out+=ch;i++;if(escaped){escaped=false;continue;}if(ch==="\\"){escaped=true;continue;}if(ch==='"')quote=false;continue;}
    if(ch==='"'){quote=true;out+=ch;i++;continue;}
    if(/[A-Za-z_]/.test(ch)){const m=/^[A-Za-z_][A-Za-z0-9_]*/.exec(raw.slice(i));const t=m[0];const translated={None:"null",True:"true",False:"false"};if(!Object.hasOwn(translated,t))throw Error("non-Python-JSON bare token "+t);out+=translated[t];i+=t.length;continue;}
    out+=ch;i++;
  }
  if(quote||escaped)throw Error("unterminated constant");
  return JSON.parse(out);
}

function reviewSiblingMetadata(c,H){
 const out=[],same=(a,b)=>H.canon(a)===H.canon(b),eq=(id,a,b)=>out.push({id,pass:same(a,b),...(same(a,b)?{}:{actual:a,expected:b})}),ok=(id,v)=>out.push({id,pass:!!v});
 const b=c.bodies,J=p=>JSON.parse(b[p]),fp=p=>H.fingerprint(b[p]),d=c.descriptor;
 const i=J("INPUT_BINDINGS.json"),a=J("ACTIVATION.TEMPLATE.json"),rq=J("ROOT_ACTIVATION_REQUIREMENTS.json"),md=J("EXACT_METADATA_DELTA.json");
 const target=readPythonJsonConstant(b["HOSTED_RUNNER.py"],"TARGETS")[0],selected=readPythonJsonConstant(b["HOSTED_RUNNER.py"],"SELECTED_PROVIDERS");
 const graph=J("SOURCE_IMPORT_CLOSURE.json"),manifest=J("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),identities=J("ACCEPTED_OBJECT_IDENTITIES_"+c.historical+".json");
 const q=J("QUERY_INVENTORY.json"),sp=J("source_peer/CURRENT_SOURCE_REVIEW.json"),sa=J("CURRENT_SOURCE_AUTHORITY.json"),joins=J("ACTUAL_SUPPLIER_JOINS.json");
 const acc=J("CURRENT_PREPARATION_ACCOUNTING.json"),base=J("BASELINE_ACTUAL_BINDINGS.json"),pub=J("SOURCE_PEER_PUBLICATION_BINDING.json");
 const countKeys={historical:c.historical,selected:c.selected,carriers:c.selected,restored:c.selected,finalized:c.selected,authority:c.selected};
 for(const m of c.index.members){
   eq("origin_identity:"+m.path,fp(m.path),{bytes:m.bytes,sha256:m.sha256,git_blob_sha1:m.git_blob_sha1,mode:m.mode});
   ok("safe_member_path:"+m.path,!m.path.startsWith("/")&&!m.path.split("/").includes("..")&&!m.path.includes("\\")&&!/[\x00-\x1f]/.test(m.path));
 }
 eq("origin_member_count",c.index.members.length,c.index.member_count);
 eq("origin_unique_paths",new Set(c.index.members.map(x=>x.path)).size,c.index.member_count);
 for(const [field,path] of [["main","AUTHOR_CURRENT_PREPARATION.json"],["runner","HOSTED_RUNNER.py"],["workflow","HOSTED_WORKFLOW.yml.txt"],["inputs","INPUT_BINDINGS.json"],["activation_template","ACTIVATION.TEMPLATE.json"],["exact_executable_delta","EXACT_CONTROLLER_DELTA.json"],["exact_metadata_delta","EXACT_METADATA_DELTA.json"],["source",i.pin_paths.source],["full_audit",i.pin_paths.full_literal_audit],["genuine_source_peer","source_peer/CURRENT_SOURCE_REVIEW.json"]])eq("descriptor_join:"+field,d[field],fp(path));
 for(const [key,pin]of Object.entries(i.pins))eq("input_pin:"+key,pin,fp(i.pin_paths[key]));
 eq("all_input_pin_paths",Object.keys(i.pins).sort(),Object.keys(i.pin_paths).sort());
 const clone=x=>JSON.parse(JSON.stringify(x));
 const parent=(root,path)=>{let x=root;for(const k of path.slice(0,-1)){if(x===null||typeof x!=="object"||!Object.hasOwn(x,k))throw Error("missing metadata parent "+JSON.stringify(path));x=x[k];}return[x,path.at(-1)];};
 const get=(root,path)=>path.reduce((x,k)=>x[k],root);
 const update=(root,op,forward)=>{
   const kind=forward?op.op:({add:"remove",remove:"add",replace:"replace"})[op.op];
   if(!kind)throw Error("unknown operation "+op.op);
   const expected=forward?op.before:op.after,next=forward?op.after:op.before,[p,k]=parent(root,op.path);
   if(kind!=="add"&&(!Object.hasOwn(p,k)||!same(p[k],expected)))throw Error("value precondition "+JSON.stringify(op.path));
   if(kind==="add"){
     if(Array.isArray(p)){if(!Number.isInteger(k)||k<0||k>p.length)throw Error("array insertion");p.splice(k,0,clone(next));}
     else{if(Object.hasOwn(p,k))throw Error("duplicate add");p[k]=clone(next);}
   }else if(kind==="remove"){if(Array.isArray(p))p.splice(k,1);else delete p[k];}
   else p[k]=clone(next);
 };
 const reorder=(root,g,side)=>{
   const x=get(root,g.path),keys=g[side];
   if(!x||Array.isArray(x)||typeof x!=="object"||!same(Object.keys(x).sort(),[...keys].sort()))throw Error("order domain "+JSON.stringify(g.path));
   const n={};for(const k of keys)n[k]=x[k];
   if(g.path.length===0)return n;const[p,k]=parent(root,g.path);p[k]=n;return root;
 };
 let opCount=0,orderCount=0;
 for(const doc of md.documents){
   const beforePath="reference/baseline242/"+doc.before_path;
   eq("metadata_preimage:"+doc.path,fp(beforePath),doc.before);
   eq("metadata_current:"+doc.path,fp(doc.path),doc.after);
   eq("metadata_operation_count:"+doc.path,doc.operations.length,doc.operation_count);
   eq("metadata_order_count:"+doc.path,doc.object_order_groups.length,doc.order_group_count);
   let f=J(beforePath),v=J(doc.path);
   try{for(const op of doc.operations)update(f,op,true);for(const g of doc.object_order_groups)f=reorder(f,g,"after");eq("metadata_whole_forward:"+doc.path,JSON.stringify(f,null,2)+"\n",b[doc.path]);}
   catch(e){out.push({id:"metadata_whole_forward:"+doc.path,pass:false,error:String(e)});}
   try{for(const op of [...doc.operations].reverse())update(v,op,false);for(const g of [...doc.object_order_groups].reverse())v=reorder(v,g,"before");eq("metadata_whole_inverse:"+doc.path,JSON.stringify(v,null,2)+"\n",b[beforePath]);}
   catch(e){out.push({id:"metadata_whole_inverse:"+doc.path,pass:false,error:String(e)});}
   opCount+=doc.operations.length;orderCount+=doc.object_order_groups.length;
 }
 eq("metadata_document_count",md.documents.length,12);eq("metadata_total_operations",opCount,c.metadataOperations);eq("metadata_total_orders",orderCount,25);
 eq("metadata_declared_operation_total",md.operation_count,opCount);eq("metadata_declared_order_total",md.order_group_count,orderCount);
 for(const n of md.new_documents){eq("metadata_new_doc:"+n.path,fp(n.path),n.after);eq("new_doc_has_no_baseline:"+n.path,n.before_absent,true);}
 eq("exact_target_specification",J("TARGET_SPECIFICATION.json"),target);
 eq("exact_ordered_target_copy",i.ordered_targets,[target]);
 eq("activation_target_order",a.target_order,[target.module]);
 eq("manifest_target_order",manifest.target_order,[target.module]);
 eq("input_scope",i.scope_id,String(c.scope));eq("template_scope",a.scope_id,String(c.scope));eq("requirement_scope",rq.scope,String(c.scope));
 eq("current_root_paths",[i.proposed_root,d.proposed_root],[c.root,c.root]);
 eq("current_workflow_paths",[i.proposed_workflow,d.proposed_workflow],[c.workflow,c.workflow]);
 eq("query_module",q.module,target.module);
 for(const key of ["source_commands","audit_commands","source_queries","audit_queries","literal_declarations"])eq("query_copy:"+key,q[key],target[key]);
 eq("query_total",[q.source_output_count,q.audit_output_count,q.total_ordered_outputs],[c.sourceCommands,c.auditCommands,c.sourceCommands+c.auditCommands]);
 eq("query_complete_literal_arities",q.full_literal_arities,c.arities);eq("query_public_arities",q.public_arities,c.arities);
 eq("query_source_pin",q.source_pin,fp(i.pin_paths.source));eq("query_audit_pin",q.audit_pin,fp(i.pin_paths.full_literal_audit));
 eq("query_source_peer",q.source_peer,fp("source_peer/CURRENT_SOURCE_REVIEW.json"));
 ok("query_compile_byte_description",q.compile_gate.includes(String(fp(i.pin_paths.source).bytes)+"-byte source"));
 ok("query_full_audit_byte_description",q.full_literal_audit_gate.includes(String(fp(i.pin_paths.full_literal_audit).bytes)+"-byte audit"));
 eq("query_axiom_allowlist",q.allowed_axioms,["propext","Classical.choice","Quot.sound"]);eq("query_forbidden_axiom",q.forbidden_axioms,["sorryAx"]);
 eq("literal_filename",q.physical_native_audit_filename,target.module+"Audit.lean");
 eq("source_authority_source",sa.source,fp(i.pin_paths.source));eq("source_authority_full_audit",sa.full_audit,fp(i.pin_paths.full_literal_audit));
 eq("source_authority_peer",sa.genuine_peer,fp("source_peer/CURRENT_SOURCE_REVIEW.json"));
 eq("source_authority_counts",[sa.comparisons,sa.assessments],c.sourcePeerCounts);
 eq("source_authority_target_pending",sa.no_current_target_native_success_claim,true);
 eq("source_authority_no_old_suite",sa.source_or_scalar_suite_repeated,false);
 eq("source_peer_publication",[sa.peer_publication,pub.commit,target.source_review_publication,a.current_source_review_publication],Array(4).fill(c.sourcePublication));
 eq("source_publication_source_audit_peer",[pub.source,pub.full_audit,pub.peer],[fp(i.pin_paths.source),fp(i.pin_paths.full_literal_audit),fp("source_peer/CURRENT_SOURCE_REVIEW.json")]);
 eq("source_publication_no_inferred_path",pub.peer_path,null);
 eq("source_current_supplier_copies",sa.current_direct_suppliers,joins.suppliers);
 eq("activation_current_supplier_copies",a.current_accepted_suppliers,joins.suppliers);
 eq("direct_supplier_join_modules",joins.suppliers.map(x=>x.module),target.source_imports);
 eq("direct_supplier_join_imports",joins.direct_imports,target.source_imports);
 eq("source_graph_pin",sa.complete_minimal_selected_graph,fp("SOURCE_IMPORT_CLOSURE.json"));
 eq("metadata_all_six_counts",i.count_joins,countKeys);eq("requirement_all_six_counts",rq.counts,countKeys);
 eq("input_provider_selection",i.provider_selection.selected,selected);
 eq("input_provider_quantities",[i.provider_selection.historical_count,i.provider_selection.encoded_parts,i.provider_selection.decoded_bytes],[c.historical,c.parts,c.bytes]);
 eq("input_provider_exact_direct_imports",i.provider_selection.direct_imports,target.source_imports);
 eq("selected_no_local_cache_or_target_provider",[i.provider_selection.physical_cache_claim,i.provider_selection.target_is_provider,i.provider_selection.provider_execution],[false,false,0]);
 eq("requirement_quantities",[rq.requires_exact_provider_closure,rq.parts,rq.decoded_bytes],[c.selected,c.parts,c.bytes]);
 eq("activation_restoration_gate",a.provider_restoration,{mode:"EXACT_ACCEPTED_OBJECT_BYTES_ONLY",accepted_modules:c.selected,provider_compile_count:0,provider_replay_count:0,new_provider_mathematical_credit:0});
 eq("template_selected_single_target",a.maximum_new_targets,1);eq("requirement_selected_single_target",rq.maximum_new_targets,1);
 eq("template_runner_workflow_pins",[a.approved_runner_sha256,a.approved_workflow_sha256],[fp("HOSTED_RUNNER.py").sha256,fp("HOSTED_WORKFLOW.yml.txt").sha256]);
 eq("template_physical_pin",a.physical_custody_sha256,fp("ACCEPTED_OBJECT_IDENTITIES_"+c.historical+".json").sha256);
 eq("template_closed_manifest_pin",a.closed_manifest_pin,[fp("CLOSED_ACCEPTED_OBJECT_MANIFEST.json").bytes,fp("CLOSED_ACCEPTED_OBJECT_MANIFEST.json").sha256]);
 eq("template_standard_pin",a.standard_pins_sha256,fp("STANDARD_LIBRARY_PINS.json").sha256);
 eq("template_source_peer_pin",a.current_target_source_peer,fp("source_peer/CURRENT_SOURCE_REVIEW.json"));
 eq("template_current_source_authority",a.current_source_authority,fp("CURRENT_SOURCE_AUTHORITY.json"));
 eq("input_and_template_resource_limits",i.resources,a.limits);
 eq("actual_resource_limits",a.limits,{memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1});
 eq("budget_reserve_outer_steps",[i.runner_budget_seconds,i.final_reserve_seconds,i.job_minutes,i.step_minutes,a.runner_budget_seconds],[750,30,14,13,750]);
 eq("runtime_pins_unchanged",i.runtime,J("reference/baseline242/INPUT_BINDINGS.json").runtime);
 eq("failure_hook_unchanged",i.shared_failure_hook,J("reference/baseline242/INPUT_BINDINGS.json").shared_failure_hook);
 eq("public_exporter_unchanged",i.approved_public_evidence_helper,J("reference/baseline242/INPUT_BINDINGS.json").approved_public_evidence_helper);
 eq("input_fresh_disabled",i.authority.enabled,false);eq("template_fresh_disabled",a.enabled,false);
 for(const key of ["current_control_peer","approved_task_id","task","fence","expiresAt","activation_id","reviewed_preparation_commit","operative_ledger"])eq("input_unset:"+key,i.authority[key],null);
 for(const key of ["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task","required_current_control_review"])eq("template_unset:"+key,a[key],null);
 for(const key of ["current_control_review_pin","claim","approved_preparation_commit","operative_ledger"])eq("requirement_unset:"+key,rq[key],null);
 const actor={owner:"bowen",agentNumber:797,task:null,fence:null,expiresAt:null};
 eq("input_exact797_actor",i.required_actual_actor,actor);eq("template_exact797_actor",a.required_actual_actor,actor);
 eq("required_exact_peer_alias",[i.authority.required_peer_alias,rq.current_control_review_alias],[c.root+"/CURRENT_CONTROL_REVIEW.json",c.root+"/CURRENT_CONTROL_REVIEW.json"]);
 ok("template_peer_alias_instruction",a.activation_instructions.includes(c.root+"/CURRENT_CONTROL_REVIEW.json"));
 eq("template_branch","p196-custody/f86-v163-recovery",a.expected_branch);
 eq("fresh_dedup_not_claimed",a.deduplication,{no_other_selected_target_launch_active:false,no_observed_selected_target_acceptance:false,old70705_unknown_not_reinterpreted:true,selected_target_scope_checked:false});
 eq("operative_ledger_unset",[a.prior_accounting.prior_consumed_seconds,a.prior_accounting.all_column50_seconds,a.prior_accounting.all_column50_known_lower_bound_seconds,acc.fresh_operative_ledger],[null,null,null,null]);
 eq("unknown70705_retained",[acc.exact_total_seconds,acc.old70705_status,acc.unknown_historical_remainder],[null,"INTERRUPTED_UNKNOWN","UNQUANTIFIED"]);
 eq("preparation_observation_copies",[i.accounting,a.latest_root_accounting_observation],[acc,acc]);
 eq("historical_baseline_template_pin",acc.historical_accounting.complete_baseline_template,fp("reference/baseline242/ACTIVATION.TEMPLATE.json"));
 eq("history_retained_by_exact_origin",a.prior_accounting.historical_evidence[0].pin,fp("reference/baseline242/ACTIVATION.TEMPLATE.json"));
 eq("baseline_actual_head",base.actual_head,"a3f8f5f48b821b93f422e0b7fb6698e18e2248e7");
 eq("baseline_was_original_failure",base.baseline_source_was_failed_not_admitted,true);
 eq("baseline_copy",a.executed_baseline,base);
 eq("baseline_runner",base.runner,fp("reference/baseline242/HOSTED_RUNNER.py"));
 eq("baseline_workflow",base.workflow,fp("reference/baseline242/HOSTED_WORKFLOW.yml.txt"));
 eq("baseline_genuine_peer",base.genuine_control_peer,fp("reference/baseline242/CURRENT_CONTROL_REVIEW.json"));
 eq("baseline_consumed_activation",base.consumed_activation,fp("reference/baseline242/CONSUMED_ACTIVATION.json"));
 eq("baseline37_53_inputs",[base.provider_base_manifest,base.provider_base_identity],[fp("reference/baseline242/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),fp("reference/baseline242/ACCEPTED_OBJECT_IDENTITIES_53.json")]);
 return{schema:"p196-sibling-current-independent-metadata-review-v1",scope:String(c.scope),status:out.every(x=>x.pass)?"PASS_CURRENT_METADATA_CUSTODY_AND_AUTHORITY":"CURRENT_REVIEW_FINDING",comparisons:out.length,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,rows:out,metadata_documents:md.documents.length,metadata_operations:opCount,metadata_order_groups:orderCount,old_suite_execution:0,native:0,provider:0,ref:0};
}
