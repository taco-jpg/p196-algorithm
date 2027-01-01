function rebindContact(kind, old, oldSource, newSource, driver, context, H) {
  const clone=x=>JSON.parse(JSON.stringify(x));
  const currentSource=H.textPin(newSource), oldAPI=context.oldAPI, replacements=context.regions;
  const declarations=old.own_declarations.map((prior,index)=>{
    if(oldSource.slice(prior.source_start_utf16,prior.source_end_utf16)!==prior.full_declaration)throw Error("old declaration extent "+prior.name);
    let body=prior.full_declaration;
    for(const r of replacements){if(body.includes(r.before))body=body.replace(r.before,r.after);}
    const at=newSource.indexOf(body);
    if(at<0||newSource.indexOf(body,at+1)>=0)throw Error("new declaration occurrence "+prior.name);
    const hp=newSource.indexOf(prior.full_header,at);
    if(hp<at||hp+prior.full_header.length>at+body.length)throw Error("header extent "+prior.name);
    return {...clone(prior),source:currentSource,source_start_utf16:at,source_end_utf16:at+body.length,
      source_header_start_utf16:hp,source_header_end_utf16:hp+prior.full_header.length,full_declaration:body,
      declaration_identity:H.textPin(body),previous_source_declaration:{API:oldAPI,path:["own_declarations",index],source:old.subject.source}};
  });
  const publicTypes=old.public_types.map((prior,index)=>{
    const d=declarations.find(x=>x.qualified_name===prior.qualified_name);if(!d)throw Error("type declaration");
    if(driver.slice(prior.driver_start_utf16,prior.driver_end_utf16)!==prior.full_imported_example)throw Error("driver extent");
    return {...clone(prior),source:currentSource,source_start_utf16:d.source_start_utf16,source_end_utf16:d.source_end_utf16,
      source_header_start_utf16:d.source_header_start_utf16,source_header_end_utf16:d.source_header_end_utf16,
      previous_source_type:{API:oldAPI,path:["public_types",index],source:old.subject.source}};
  });
  const graphBy=new Map(context.graph.modules.map(r=>[r.module,r]));
  const closure=clone(old.complete_source_closure);delete closure.reference;
  closure.schema="P196_FIRST_CONTACT_ORIGINAL36_CURRENT_CLOSURE_V1";
  closure.status="SOURCE_ONLY_CURRENT_OWNER_REBIND_ORIGINAL36_FINAL_ADOPTION_PENDING";
  closure.modules=old.complete_source_closure.modules.map((prior,index)=>{
    const base=graphBy.get(prior.module);if(!base)throw Error("missing Root module "+prior.module);
    if(!H.equal(base.imports,prior.imports))throw Error("import change "+prior.module);
    const row=clone(base);
    row.historical_parent_closure={document:old.complete_source_closure.reference,path:["modules",index]};
    row.current_graph_reference={document:context.graphPin,path:["modules",context.graph.modules.indexOf(base)]};
    const replacement=context.subjects.find(s=>s.module===row.module);
    if(replacement){
      row.historical_source=row.source;row.source=replacement.source;
      row.historical_author_API=row.author_API??null;delete row.author_API;
      row.historical_source_peer=row.current_source_peer??null;row.current_source_peer=null;
      row.historical_qualification=row.qualification??null;
      row.qualification={document:context.ownerPin,path:["subjects",context.subjects.indexOf(replacement)],source_only:true};
      row.status=row.module===old.subject.module?"OWN_SOURCE_ONLY_CURRENT_DELTA_PEER_PENDING":"REPAIRED_PARENT_SOURCE_ONLY_CURRENT_DELTA_PEER_PENDING";
      row.object=null;
    }
    if(row.module==="P196.CarrySwitchOriginalFirstReserveLoss"){
      row.historical_status=row.status;row.status="ORIGINAL36_PARENT_FINAL_ADOPTION_PENDING_ROOT";
      row.native_adoption_boundary={complete_observation:null,new_object:null,owner:"Root",preserved_source:row.source};
    }
    return row;
  });
  closure.current_owner_qualification=context.ownerPin;
  closure.current_graph_base=context.graphPin;closure.current_graph_owner=context.graphOwnerPin;
  closure.historical_current_closure=old.complete_source_closure.reference;
  closure.native_boundary="Original36 whole adoption is pending Root. Existing object scope is unchanged; current proof successors have no native admission.";
  closure.scope="Exact current source identities, unchanged imports, prior qualified objects and explicit source-only parents. No provider or compiler invocation.";
  const copies=clone(old.literal_private_adapter_copies);
  for(const cp of copies){const d=declarations.find(x=>x.name===cp.name);if(!d||cp.full_declaration!==d.full_declaration)throw Error("private copy changed");cp.historical_local_source=cp.local_source;cp.local_source=currentSource;cp.local_span=[d.source_start_utf16,d.source_end_utf16];}
  const api=clone(old);
  api.schema="P196_FIRST_CONTACT_ORIGINAL36_REPAIR_FULL_API_V1";
  api.status="COMPLETE_SOURCE_ONLY_FULL_TYPES_CURRENT_CLOSURE_DISTINCT_PEER_PENDING";
  api.subject={...clone(old.subject),source:currentSource};
  api.whole_source_utf8=newSource;api.own_declarations=declarations;api.public_types=publicTypes;
  api.literal_private_adapter_copies=copies;api.complete_source_closure=closure;
  api.standard_library_dependencies={reference:context.standardPin,...clone(context.standard)};
  api.historical_API=oldAPI;api.historical_proof_delta=clone(old.proof_delta);
  api.proof_delta={whole_inverse:context.inversePin,local_regions:2,changed_declaration:kind==="original"?"original_first_contact_negative_timer":"actual_first_contact_negative_timer",all_declaration_headers_unchanged:true,all_other_bodies_unchanged:true,all_public_types_and_driver_unchanged:true,status:kind==="original"?"MEASURED_ORIGINAL36_REJECTED_SOURCE_SUCCESSOR":"PREVENTIVE_UNINVOKED_MIRROR",reason:"Transport the rank-bound proposition by congrArg along the full Candidate phase equality; supply natural-quotient nonnegativity by Int.ofNat_nonneg."};
  api.current_source_owner_qualification=context.ownerPin;
  api.historical_independent_review=clone(old.independent_review);
  api.independent_review={status:"FRONTIER_ASSIGNED_CURRENT_PAIR_PEER_PENDING",prior_pair_peer:context.priorPeerPin,prior_subject_path:["subjects",kind==="original"?0:1],prior_scope:"Previous source/API/driver only; current two-site proof delta is not yet independently closed."};
  api.historical_author_static_checks=clone(old.author_static_checks);
  delete api.author_static_checks;
  api.original36_boundary={diagnostic:context.stdoutPin,receipt:context.receiptPin,measured_source:context.originalPriorSource,complete_adoption:null,status:"ROOT_FINAL_ADOPTION_PENDING_AT_PACKAGING",source_status:kind==="original"?"PREVIOUS_SOURCE_MEASURED_REJECTED":"PREVIOUS_SOURCE_UNINVOKED",current_source_compiler_invocations:0,current_type_invocations:0};
  return {api, declarations, publicTypes, closure};
}
