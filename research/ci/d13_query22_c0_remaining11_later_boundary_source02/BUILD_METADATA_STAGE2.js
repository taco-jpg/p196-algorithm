function buildRemaining11Stage2(W,I,H,U,D){
  const out=U.clone(W),P=W.config.package,files=out.files;
  const pin=(name,text,path=P+"/"+name)=>{const q={path,...H.pinText(text)};files[path]={...q,text};return q;};
  const alias=q=>{const r={path:q.path,blob:q.blob,sha256:q.sha256,bytes:q.bytes};if(!r.path||!r.blob)throw Error("bad pin");const p=files[r.path];if(p&&(p.blob!==r.blob||p.sha256!==r.sha256||p.bytes!==r.bytes))throw Error("alias collision "+r.path);files[r.path]=p||r;return r;};
  alias(out.closed.archive_readback);
  const c=U.clone(I.caller);
  c.branch=W.config.branch;c.parent_commit=W.config.parent;c.original_source_commit=I.baselineHandoff.candidate;
  c.verified_dependency_count=373;c.restoration_helper=out.controls.wrapper;
  c.target_order=out.order;c.targets=out.targets;
  c.target_reachable_project_dependencies=out.closure.accepted_order;
  c.target_reachable_project_dependency_count=out.closure.accepted_import_count;
  c.scope=out.scope;c.modules=U.clone(I.context.modules);c.files=U.clone(I.context.files);
  for(const m of out.order){const t=out.targets[m];if(t.source in c.files)throw Error("new target source already accepted "+m);c.files[t.source]={sha256:t.source_sha256,bytes:t.source_bytes};}
  c.controller_sha256=out.controls.gate.sha256;
  c.base369_context=U.clone(I.caller.accepted_context);
  c.accepted_context=U.clone(I.closedPins.context);
  c.accepted_after322_groups.push(U.clone(I.group));
  c.current_accepted_import_closure=out.closure.accepted_order;
  c.query22_c0_remaining11_later_boundary_source02_preparation={
    status:"INERT_CURRENT_SCOPE_NATIVE_PENDING",plan:out.planPin,context:I.closedPins.context,base369_context:c.base369_context,
    copy_plan:out.copyPin,target_spec:out.targetSpecPin,source_inventory:out.inventoryPin,source_records:out.recordPin,closure:out.closurePin,
    source_revision:out.revision,closed_original:out.closed,baseline:out.baseline,wrapper_delta:out.deltas.wrapper,controller_delta:out.deltas.controllers,
    counts:out.counts,guard_label_only:out.config.guard_label_only,guard_created:false,activation_owner:"Root",original_and_proof_calls:0,
    historical_preparation_fields_retained_as_provenance:true,all10_other_target_records_exact:true,all369_previous_module_records_exact:true
  };
  for(const f of Object.values(files)){
    const p={sha256:f.sha256,bytes:f.bytes};
    if(c.public_files[f.path]&&JSON.stringify(c.public_files[f.path])!==JSON.stringify(p))throw Error("old public pin changed "+f.path);
    c.public_files[f.path]=p;
  }
  const ct=U.json(c),caller=pin("source_pins_chain.json",ct);
  const cd=D.delta(I.callerText,ct),callerDelta=pin("CALLER_DELTA.json",U.json(cd));
  const wf=U.editText(I.workflow,[
    ["hyphen_scope",I.oldOutput,W.config.output_prefix,12],
    ["underscore_package",I.baselineHandoff.package,W.config.package,5],
    ["target_step_name","Verify15 remaining C0 HighPair SOURCE03 sources","Verify11 remaining C0 LaterBoundary SOURCE02 sources"],
    ["caller_hash",I.baselineHandoff.controls.caller.sha256,caller.sha256],
    ["report_hash",I.baselineHandoff.controls.report.sha256,out.controls.report.sha256],
    ["publisher_hash",I.baselineHandoff.controls.publisher.sha256,out.controls.publisher.sha256],
    ["controller_delta_hash",I.baselineHandoff.deltas.controllers.sha256,out.deltas.controllers.sha256]
  ],"fresh_remaining11_workflow_bindings_only");
  const workflow=pin("WORKFLOW.yml",wf.text,W.config.workflow_path),workflowDelta=pin("WORKFLOW_DELTA.json",U.json(wf.delta));
  out.caller=c;out.controls.caller=caller;out.controls.workflow=workflow;out.deltas.caller=callerDelta;out.deltas.workflow=workflowDelta;
  out.counts.current_public_pins=Object.keys(c.public_files).length;
  out.editCounts.caller=cd.operations.length;out.editCounts.caller_forward_orders=cd.serialization.forward_key_orders.length;out.editCounts.caller_inverse_orders=cd.serialization.inverse_key_orders.length;out.editCounts.workflow=wf.delta.edits.length;
  return out;
}
