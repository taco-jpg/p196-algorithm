function checkNative281Repair01(I,C,A,B,H){
 const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(id,pass,detail)=>{rows.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});};
 const clone=x=>JSON.parse(JSON.stringify(x)),J=x=>JSON.stringify(x,null,2)+"\n";
 const delta=JSON.parse(C.executableDelta.body),meta=JSON.parse(C.metadataDelta.body),old=JSON.parse(I.template.body),now=JSON.parse(C.template.body);
 const peer=JSON.parse(I.peer.body),failure=JSON.parse(I.failure.body),alias=JSON.parse(A.body),bindings=JSON.parse(B.body);
 const py=x=>JSON.parse(x.replace(/("(?:\\.|[^"\\])*")|\b(True|False|None)\b/g,(m,s,k)=>s||({True:"true",False:"false",None:"null"}[k])));
 const target=r=>py(r.split("\n").find(x=>x.startsWith("TARGETS = ")).slice(10))[0];
 const t=target(C.runner.body),previous=target(I.runner.body);
 for(const [name,r] of Object.entries({baselineRunner:I.runner,baselineWorkflow:I.workflow,baselineTemplate:I.template,currentRunner:C.runner,currentWorkflow:C.workflow,currentTemplate:C.template,currentSource:I.source,fullAudit:I.audit,currentSourcePeer:I.peer,completeFailure:I.failure,completeLog:I.log})){
  check("complete_pin_"+name,eq(H.fingerprint(r.body),r.pin));
 }
 for(const [name,before,after,groupCount] of [["HOSTED_RUNNER.py",I.runner.body,C.runner.body,1],["WORKFLOW.yml",I.workflow.body,C.workflow.body,2]]){
  const d=delta.documents.find(x=>x.name===name);
  check("exact_group_count_"+name,d.groups.length===groupCount);
  function apply(text,inverse){let v=text;for(const g of inverse?[...d.groups].reverse():d.groups){const a=inverse?g.after:g.before,b=inverse?g.before:g.after;if(v.split(a).length!==2)throw Error("Nonunique inverse "+g.id);v=v.replace(a,b);}return v;}
  check("whole_forward_"+name,apply(before,false)===after);
  check("whole_inverse_"+name,apply(after,true)===before);
  check("whole_delta_pins_"+name,eq(d.preimage,H.fingerprint(before))&&eq(d.candidate,H.fingerprint(after)));
 }
 check("runner_only_TARGETS_line",I.runner.body.replace(/^TARGETS = .+$/m,"TARGETS = <CURRENT>")===C.runner.body.replace(/^TARGETS = .+$/m,"TARGETS = <CURRENT>"));
 check("workflow_only_two_hashes",I.workflow.body.split(I.runner.pin.sha256).length===3&&C.workflow.body.split(C.runner.pin.sha256).length===3&&I.workflow.body.split(I.runner.pin.sha256).join("<RUNNER>")===C.workflow.body.split(C.runner.pin.sha256).join("<RUNNER>"));
 const permitted=["source_pin","source_git_sha1","source_review_blob","source_review_publication","source_review_path","source_review_origin","source_review_scope","source_origin_publication","source_origin_root","source_origin"];
 const changed=Object.keys(t).filter(k=>!eq(t[k],previous[k]));
 check("target_changed_fields_exact",eq(changed.sort(),permitted.sort())&&eq(Object.keys(t),Object.keys(previous)));
 check("current_source_pin",eq(t.source_pin,[I.source.pin.bytes,I.source.pin.sha256])&&t.source_git_sha1===I.source.pin.git_blob_sha1);
 check("current_peer_pin_and_source",t.source_review_blob===I.peer.pin.git_blob_sha1&&eq(peer.source,I.source.pin)&&eq(peer.full_literal_audit,I.audit.pin));
 check("genuine_current_source_decision",peer.decision==="PASS_SOURCE_ONLY_UNCHANGED"&&peer.reviewer==="Cap950"&&peer.author==="Uniform952"&&peer.current_comparisons===53&&peer.current_assessments===8);
 check("whole_published_source_origin",eq(t.source_origin,I.source.origin)&&t.source_origin_publication===I.publication.commit&&t.source_origin_root===I.publication.root&&I.source.whole_readback===true);
 check("whole_published_peer_origin",eq(t.source_review_origin,I.peer.origin)&&t.source_review_publication===I.publication.commit&&t.source_review_path===I.peer.origin.path&&I.peer.whole_readback===true);
 check("unchanged_audit_pin_origin_queries",eq(t.audit_pin,previous.audit_pin)&&t.audit_git_sha1===I.audit.pin.git_blob_sha1&&eq(t.audit_origin,previous.audit_origin)&&eq(t.audit_queries,previous.audit_queries)&&eq(t.audit_commands,previous.audit_commands)&&t.literal_declarations===1);
 check("unchanged_source_imports_queries",eq(t.source_imports,previous.source_imports)&&eq(t.source_queries,previous.source_queries)&&eq(t.source_commands,previous.source_commands)&&t.source_commands.length===2&&t.audit_commands.length===2);
 check("actual_failed_baseline_bound",delta.predecessor.head===failure.head&&delta.predecessor.run===failure.run_id&&delta.predecessor.job===failure.job_id&&eq(delta.predecessor.runner,I.runner.pin)&&eq(delta.predecessor.workflow,I.workflow.pin));
 function valueAt(root,path){return path.reduce((v,k)=>v[k],root);}
 function setAt(root,path,value){if(!path.length)throw Error("No root operation");valueAt(root,path.slice(0,-1))[path.at(-1)]=value;}
 function metadataApply(body,inverse){
  let root=JSON.parse(body);
  const ops=inverse?[...meta.operations].reverse():meta.operations;
  for(const op of ops){
   const kind=inverse?(op.kind==="add"?"delete":op.kind==="delete"?"add":op.kind):op.kind;
   const before=inverse?op.after:op.before,after=inverse?op.before:op.after;
   const parent=valueAt(root,op.path.slice(0,-1)),key=op.path.at(-1);
   if(kind==="replace"){if(!eq(parent[key],before))throw Error("Metadata replacement precondition");parent[key]=clone(after);}
   else if(kind==="add"){if(Object.prototype.hasOwnProperty.call(parent,key))throw Error("Metadata addition precondition");parent[key]=clone(after);}
   else if(kind==="delete"){if(!eq(parent[key],before))throw Error("Metadata deletion precondition");delete parent[key];}
   else throw Error("Unexpected current operation "+kind);
  }
  for(const o of [...meta.orders].sort((a,b)=>b.path.length-a.path.length)){
   const value=valueAt(root,o.path),keys=inverse?o.before:o.after;
   if(keys.length!==Object.keys(value).length||keys.some(k=>!Object.prototype.hasOwnProperty.call(value,k)))throw Error("Metadata order precondition");
   const ordered=Object.fromEntries(keys.map(k=>[k,value[k]]));if(o.path.length)setAt(root,o.path,ordered);else root=ordered;
  }
  return J(root);
 }
 check("metadata_current_scope",meta.documents.length===1&&meta.documents[0].name==="ACTIVATION.TEMPLATE.json"&&meta.operation_count===80&&meta.order_group_count===3);
 check("whole_template_forward",metadataApply(I.template.body,false)===C.template.body);
 check("whole_template_inverse",metadataApply(C.template.body,true)===I.template.body);
 check("template_source_and_peer",eq(now.current_source_authority.source,I.source.pin)&&eq(now.current_source_authority.audit,I.audit.pin)&&eq(now.current_source_peer,I.peer.pin)&&eq(now.current_source_authority.source_peer,I.peer.pin));
 check("template_published_authority",eq(now.current_source_authority.source_origin,I.source.origin)&&eq(now.current_source_authority.peer_origin,I.peer.origin)&&eq(now.required_source_publication_binding.source_origin,I.source.origin)&&eq(now.required_source_publication_binding.genuine_peer_origin,I.peer.origin)&&eq(now.required_source_publication_binding.audit_origin,previous.audit_origin));
 check("template_current_hashes",now.approved_runner_sha256===C.runner.pin.sha256&&now.approved_workflow_sha256===C.workflow.pin.sha256);
 check("scope_disabled",now.scope_id==="281core-repair01"&&now.current_revision==="281core-repair01"&&now.current_scope_qualification.current_revision==="281core-repair01"&&now.enabled===false&&now.status==="DISABLED_CURRENT_ROOT_CONTROL_REVIEW_REQUIRED");
 const fresh=["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task","deduplication","required_actual_actor","required_current_control_review"];
 check("all_fresh_authority_null",fresh.every(k=>now[k]===null));
 check("operative_accounting_null",now.prior_accounting.prior_consumed_seconds===null&&now.prior_accounting.all_column50_seconds===null&&now.prior_accounting.all_column50_known_lower_bound_seconds===null&&now.latest_root_accounting_observation.known_lower_bound_seconds===null&&now.latest_root_accounting_observation.exact_total_seconds===null&&now.latest_root_accounting_observation.operative_ledger===false);
 check("bounds_provider_gate_metadata_exact",["limits","runner_budget_seconds","provider_restoration","required_activation_status","target_order","maximum_new_targets","closed_manifest_pin","physical_custody_sha256","standard_pins_sha256","zero_admission_export_provenance","required_actual_parent278_admission","current_closure_origins","parent_source_compatibility"].every(k=>eq(now[k],old[k])));
 check("actual_original281_baseline",now.current_executed_baseline.head===failure.head&&now.current_executed_baseline.run===failure.run_id&&now.current_executed_baseline.job===failure.job_id&&eq(now.current_executed_baseline.runner,I.runner.pin)&&eq(now.current_executed_baseline.workflow,I.workflow.pin)&&eq(now.current_executed_baseline.consumed_activation,I.consumedActivation.pin)&&now.current_executed_baseline.admission===false);
 check("old278_lineage_retained",eq(now.retained_preceding_template_baseline.template_pin,I.template.pin)&&now.retained_preceding_template_baseline.field==="current_executed_baseline"&&eq(now.required_actual_parent278_admission,old.required_actual_parent278_admission));
 check("complete_failure_binding",eq(now.original281_failure_closure.record,I.failure.pin)&&eq(now.original281_failure_closure.complete_compile_log,I.log.pin)&&eq(now.original281_failure_closure.public_receipt,failure.public_receipt)&&eq(now.original281_failure_closure.original_raw_receipt,failure.original_receipt)&&now.original281_failure_closure.actual_errors.length===4);
 check("failure_once_cost_not_new",now.original281_failure_closure.whole_seconds_already_closed_once==="37.743920712"&&now.original281_failure_closure.leaf_seconds_included_not_added==="5.129371568"&&now.original281_failure_closure.accounting.added_once==="37.743920712"&&bindings.original_failure.charged_by_this_packet===false);
 check("no_stale_current_never_entered_claim",!now.qualification.includes("never-entered")&&!t.source_review_scope.includes("no native281 failure")&&now.current_executed_baseline.status==="ACTUALLY_EXECUTED_ORIGINAL281_FAILED_STRICT_COMPILE_NO_ADMISSION");
 check("current_reviewer_independent",now.expected_current_control_reviewer.startsWith("Root797, independent of current controller author Uniform952"));
 const manifest=JSON.parse(I.manifest.body),ids=JSON.parse(I.identities.body);
 check("unchanged_closure_pins",eq(bindings.closure.manifest,I.manifest.pin)&&eq(bindings.closure.identity_manifest,I.identities.pin)&&eq(now.closed_manifest_pin,[I.manifest.pin.bytes,I.manifest.pin.sha256])&&now.physical_custody_sha256===I.identities.pin.sha256);
 check("unchanged_exact_closure_totals",manifest.objects.length===57&&ids.objects.length===61&&manifest.objects.reduce((s,x)=>s+x.parts.length,0)===234&&manifest.objects.reduce((s,x)=>s+x.expected_object.bytes,0)===124832528&&bindings.closure.changed_provider_records===0);
 check("unchanged_exact_target_closure",eq(manifest.target_order,[t.module])&&Object.keys(manifest.accepted_imports).length===57&&!Object.prototype.hasOwnProperty.call(manifest.accepted_imports,t.module));
 const files=alias.required_current_files;
 check("operative_runner_workflow_aliases",files.some(x=>x.path===I.packet+"/HOSTED_RUNNER.py"&&eq(x.pin,C.runner.pin))&&files.some(x=>x.path===".github/workflows/p196-five-three-three-two-residual-core.yml"&&eq(x.pin,C.workflow.pin)));
 check("operative_source_audit_aliases",files.some(x=>x.path===I.packet+"/source/"+t.module+".lean.txt"&&eq(x.pin,I.source.pin)&&eq(x.origin,I.source.origin))&&files.some(x=>x.path===I.packet+"/source/"+t.module+"Audit.lean.txt"&&eq(x.pin,I.audit.pin)&&eq(x.origin,t.audit_origin)));
 check("operative_current_source_peer_alias",files.some(x=>x.path===I.packet+"/CURRENT_SOURCE_REVIEW.json"&&eq(x.pin,I.peer.pin)&&eq(x.origin,I.peer.origin)));
 check("operative_fresh_control_ACT_aliases",alias.fresh_root_only_files.length===2&&alias.fresh_root_only_files.every(x=>x.pin===null)&&alias.fresh_root_only_files[0].path===I.packet+"/CURRENT_CONTROL_REVIEW.json"&&alias.fresh_root_only_files[1].path===I.packet+"/ACTIVATION.json");
 check("all_prior_closure_aliases_exact",alias.required_unchanged_files.length===2&&eq(alias.required_unchanged_files[0].pin,I.manifest.pin)&&eq(alias.required_unchanged_files[1].pin,I.identities.pin));
 check("input_bindings_current",eq(bindings.current.runner,C.runner.pin)&&eq(bindings.current.workflow,C.workflow.pin)&&eq(bindings.current.disabled_template,C.template.pin)&&eq(bindings.current.source,I.source.pin)&&eq(bindings.current.source_peer,I.peer.pin));
 check("input_bindings_disabled_history",bindings.current_control_review===null&&bindings.activation===null&&bindings.task===null&&bindings.operative_ledger===null&&Object.values(bindings.actions).every(x=>x===0)&&bindings.actual_baseline.prior80_12_rerun===false);
 return{schema:"p196-native281repair01-current-author-comparisons-v1",count:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,scope:"Current source pin/current authority/complete failure/template/alias delta only; no prior engine or source suite, native or provider execution."};
}
