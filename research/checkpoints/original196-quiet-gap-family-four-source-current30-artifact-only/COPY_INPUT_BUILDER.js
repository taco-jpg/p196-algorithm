function buildFamilyCopyInputs(B) {
  const J = k => JSON.parse(B[k].text), I=k=>B[k].identity;
  const base=J("current33_providers"), union=J("union_record");
  const r=J("family_receipt"), a=J("family_adoption"), om=J("family_original_manifest");
  const oc=J("family_original_catalog"), op=J("family_original_providers"), b=J("family_original_binding");
  const tr=J("family_transport_receipt"), tm=J("family_transport_manifest"), ph=J("family_physical"), q=J("family_qualification");
  const originalPins={
    receipt:I("family_receipt"), adoption:I("family_adoption"),
    original_manifest:I("family_original_manifest"), original_source_catalog:I("family_original_catalog"),
    original_provider_catalog:I("family_original_providers"), original_binding:I("family_original_binding")
  };
  const physicalPins={
    transport_receipt:I("family_transport_receipt"), transport_manifest:I("family_transport_manifest"),
    reconstruction:I("family_reconstruction"), physical_response:I("family_physical"), qualification:I("family_qualification")
  };
  const row={
    module:r.module,source:r.source,object:r.object,imports:r.imports,
    transport:{kind:"RAW_GIT",payload:r.object},
    status:"EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY",
    qualified_receipt:originalPins.receipt,root_adoption:originalPins.adoption,
    original_run:String(a.run),original_job:a.job,original_head:a.head,original_target_index:1,
    original_entry_kind:oc.sources[0].entry_kind,
    ordered_audits:oc.sources[0].exact_ordered_audit_names,
    imported_full_type_names:r.imported_api_type_checks.names,
    imported_full_type_driver:r.imported_api_type_checks.source,
    original_manifest:originalPins.original_manifest,
    original_source_catalog:originalPins.original_source_catalog,
    original_provider_catalog:originalPins.original_provider_catalog,
    original_binding:originalPins.original_binding,
    original_binding_commit:r.original_entry.commit,
    physical_copy_available:true,
    transport_receipt:physicalPins.transport_receipt,physical_readback:physicalPins.physical_response,
    materialization:physicalPins.reconstruction,physical_qualification:physicalPins.qualification,
    physical_path:ph.request.path,physical_commit:ph.request.ref,
    original_transport_manifest:physicalPins.transport_manifest,
    compiler_invocations_in_current_context:0,checker_replays_in_current_context:0
  };
  const old=base.accepted_pairs.concat(base.compiled_proof_providers);
  const selected=union.ordered_owners.slice(0,-1).map(o=>{
    const p=old.find(x=>x.module===o.module);
    if(!p)throw Error("absent original provider "+o.module);
    for(const k of ["source","object","imports"])if(JSON.stringify(p[k])!==JSON.stringify(o[k]))throw Error("union tuple "+k);
    return p;
  }).concat([row]);
  const projection=op.accepted_pairs.concat(op.compiled_proof_providers)
    .map(p=>Object.fromEntries(["module","source","object","imports","transport"].map(k=>[k,p[k]])));
  const policy={
    schema:"P196_QUIET_GAP_FAMILY_ACCEPTED_ORIGINAL_AND_RAW_COPY_POLICY_V1",
    status:"EXACT_ORIGINAL_NATIVE_QUALIFICATION_AND_LATER_COMPLETE_RAW_PHYSICAL_READBACK",
    original:{run:a.run,job:a.job,head:a.head,workflow_id:b.workflow_id,
      controller:om.controller_identity,owner_anchor:om.owner_anchor,
      binding_commit:r.original_entry.commit,probe_artifact:b.probe_artifact,
      initial_context_artifact:b.initial_context_artifact,
      runtime_root:r.stages.compile.cwd.slice(0,-"/context".length)},
    original_provider_projection:projection,
    original_evidence:originalPins,
    physical_evidence:physicalPins,
    transport:{run:Number(tr.current_run),job:q.transport.job,head:tr.current_head,
      controller:tr.controller,limits:tm.limits,root_review:tm.distinct_root_review,
      path:ph.request.path,commit:ph.request.ref,
      prefix:tm.prefix,workflow_path:tm.workflow_path,
      allowed_members:tm.allowed_members,
      frames:39,chunks:36,chunk_bytes:16384,last_chunk_bytes:608},
    current_context:{copied_count:30,prior_copied_count:29,original_provider_context:16,
      original33_catalog:I("current33_providers"),selected_source_union:I("union_record"),
      inherited_historical_qualification_count:33,omitted_from_installation:union.omitted},
    original_endpoint_reads_in_this_preparation:0,archive_acquisitions_in_this_preparation:0,
    native_execution_in_this_preparation:false,
    qualification_scope:"One original three-stage family PASS and its exact later RAW physical copy; no new native credit, no literal196 reachability claim."
  };
  return {row,selected,policy,originalPins,physicalPins};
}
