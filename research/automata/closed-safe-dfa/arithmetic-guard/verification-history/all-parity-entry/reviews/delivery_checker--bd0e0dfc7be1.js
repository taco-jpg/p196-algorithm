function guard11Delivery(q,H,splitFns){
 const checks=[];const C=(id,ok)=>checks.push({id,pass:!!ok});
 const J=x=>JSON.parse(x.raw),pin=x=>x&&x.pin;
 const local={...q.bag};for(const v of Object.values(q))if(v&&typeof v.raw==="string"&&v.pin)local[v.pin.git_blob]=v;
 const A=J(q.author_api),I=J(q.author_index),M=J(q.author_map),P=J(q.author_append),D=J(q.data_inverse),F=J(q.author_freeze_join),m=J(q.manifest),s=J(q.selection);
 const get=p=>local[p.git_blob];const same=(a,b)=>H.equal(a,b);
 const apiJoins={interface:"interface",stage_map:"author_map",selection:"selection",manifest:"manifest",complete_authored_controller:"controller",disabled_authority:"authority",authored_workflow:"workflow",activation_template:"template",complete_helper:"helper",helper_descriptor:"descriptor"};
 for(const [k,v] of Object.entries(apiJoins))C("api.pin."+k,same(A[k],q[v].pin));
 for(const k of ["source_bundle","complete_public_types","current_dependency_graph","current_parent_selection_overlay"]){const w=get(A[k]);C("api.complete_text."+k,!!w&&same(H.textPin(w.raw),A[k]));}
 const T=J(get(A.complete_public_types)),G=J(get(A.current_dependency_graph)),O=J(get(A.current_parent_selection_overlay));
 C("api.exact_subject_dictionaries",same(A.subjects,m.build_order)&&same(A.subjects,s.build_order));
 C("api.exact_full_public_types",same(A.public_types,T.new_modules));
 C("api.exact_provider_dictionary",same(A.complete_provider_dictionary,G.providers));
 C("api.exact_five_parent_contracts",A.current_parent_contracts.length===5&&same(A.current_parent_contracts,O.contracts));
 C("api.counts_limits",same(A.counts,m.counts)&&same(A.limits,m.limits));
 C("api.current_dependency_order",same(A.source_dependency_order.selected,m.build_order.map(x=>({index:x.index,module:x.module,imports:x.imports}))));
 C("api.no_execution_claim",Object.values(A.author_execution).every(x=>x===0)&&A.activation_owner==="Root");
 for(const [k,v] of Object.entries({helper:"helper_inverse",controller:"controller_inverse",workflow:"workflow_inverse",data:"data_inverse"}))C("api.inverse."+k,same(A.whole_inverses[k],q[v].pin));
 for(const [k,v] of Object.entries({controller:"frozen_controller",authority:"frozen_authority",workflow:"frozen_workflow",whole_inverse:"freeze_inverse",author_binding:"author_freeze_join"}))C("api.freeze."+k,same(A.root_freeze[k],q[v].pin));
 C("api.freeze_extent",A.root_freeze.changed_fields===5&&A.root_freeze.function_body_changes===0);
 const fs=splitFns(q.controller.raw),pfs=splitFns(q.parent.raw);
 C("function_catalog.complete_names",same(A.function_preservation.catalog.map(x=>x.name),Object.keys(fs)));
 for(const r of A.function_preservation.catalog){
  const body=fs[r.name].split("\nclass ")[0].trimEnd()+"\n";
  C("function_catalog."+r.name+".whole_nonblank_extent",same(H.textPin(body),r.body_identity)&&r.signature===body.split("\n")[0]);
  C("function_catalog."+r.name+".carrier",same(r.source_carrier,q.controller.pin)&&r.body_identity_is_separate_published_blob===false);
  if(r.full_source!==undefined)C("function_catalog."+r.name+".embedded_source",r.full_source===body);
  if(r.relationship==="LITERAL_HISTORICAL_FUNCTION")C("function_catalog."+r.name+".historical_literal",fs[r.name]===pfs[r.name]);
 }
 C("function_catalog.counts",A.function_preservation.old_functions===32&&A.function_preservation.current_functions===33&&A.function_preservation.literal_old_functions===29);
 C("function_catalog.parent_carrier",same(A.function_preservation.parent_controller,q.parent.pin));
 C("data_inverse.six_documents",D.subjects.length===6&&same(D.parent_controller,q.parent.pin));
 const rolePin={source_bundle:A.source_bundle,public_types:A.complete_public_types,dependency_graph:A.current_dependency_graph,selection:q.selection.pin,manifest:q.manifest.pin,disabled_authority:q.authority.pin};
 for(const r of D.subjects){
  const b=r.before,a=r.after,bj=JSON.parse(b.source_text),aj=JSON.parse(a.source_text);
  C("data_inverse."+r.role+".before_identity",same(H.textPin(b.source_text),b.pin)&&get(b.pin)?.raw===b.source_text);
  C("data_inverse."+r.role+".after_identity",same(H.textPin(a.source_text),a.pin)&&same(a.pin,rolePin[r.role])&&get(a.pin)?.raw===a.source_text);
  const changed=[...new Set([...Object.keys(bj),...Object.keys(aj)])].filter(k=>!same(bj[k],aj[k]));
  C("data_inverse."+r.role+".changed_field_set",same(changed.slice().sort(),r.changed_top_level_fields.slice().sort()));
  const forward=JSON.parse(b.source_text),reverse=JSON.parse(a.source_text);
  for(const k of changed){if(Object.hasOwn(aj,k))forward[k]=aj[k];else delete forward[k];if(Object.hasOwn(bj,k))reverse[k]=bj[k];else delete reverse[k];}
  C("data_inverse."+r.role+".both_json_directions",same(forward,aj)&&same(reverse,bj));
  C("data_inverse."+r.role+".whole_byte_replacement",r.operation==="REPLACE_WHOLE_EXACT_METADATA_ARTIFACT"&&r.whole_forward_exact===true&&r.whole_reverse_exact===true&&b.source_text!==a.source_text);
 }
 C("data_inverse.single_addition",D.additions.length===1&&D.additions[0].role==="current_parent_selection_overlay"&&D.additions[0].before===null);
 const add=D.additions[0].after;
 C("data_inverse.overlay_exact",same(H.textPin(add.source_text),add.pin)&&same(add.pin,A.current_parent_selection_overlay)&&get(add.pin)?.raw===add.source_text);
 C("delivery.append_base",same(P.base_map,q.author_map.pin)&&P.final_author_paths===94&&P.source_changes===0&&P.ACTIVATE_included===false);
 const entries=[...M.entries,...P.entries],paths=entries.map(x=>x.path),root=M.root+"/";
 C("delivery.path_cardinality",M.entries.length===91&&P.entries.length===3&&entries.length===94&&new Set(paths).size===94);
 C("delivery.no_live_activation",!paths.includes(m.activation_path)&&entries.every(x=>!/(^|\/)ACTIVATE\.json$/.test(x.path)||x.path.includes("/original-guard10/")));
 const binaries=[];
 for(const r of entries){
  C("delivery."+r.path+".path_mode_pin",r.mode==="100644"&&r.type==="blob"&&r.sha===r.pin.git_blob&&!r.path.split("/").some(x=>x===".."||x===".")&&!r.path.startsWith("/"));
  if(r.path.endsWith(".olean")){
   binaries.push(r);
   C("delivery."+r.path+".adopted_object_identity",G.providers.some(x=>same(x.object,r.pin))&&r.role==="EXACT_ALREADY_PUBLISHED_ORIGINAL_OBJECT");
  }else{
   const w=local[r.sha];C("delivery."+r.path+".whole_text",!!w&&w.readback===true&&same(H.textPin(w.raw),r.pin));
  }
 }
 C("delivery.binary_count_and_no_acquisition",binaries.length===3&&binaries.every(x=>!local[x.sha]));
 for(const [path,v] of [[root+"CONTROLLER.py","frozen_controller"],[root+"AUTHORITY.json","frozen_authority"],[m.workflow_path,"frozen_workflow"]])C("delivery.frozen_primary."+v,entries.some(x=>x.path===path&&same(x.pin,q[v].pin)));
 for(const v of ["controller","authority","workflow"])C("delivery.disabled_history."+v,entries.some(x=>same(x.pin,q[v].pin)));
 for(const row of m.build_order){C("delivery.selected_source."+row.index,entries.some(x=>same(x.pin,row.source)));C("delivery.selected_driver."+row.index,entries.some(x=>same(x.pin,row.public_type_audit.source)));}
 for(const [k,v] of Object.entries({api:"author_api",interface:"interface",stage_map:"author_map",manifest:"manifest",selection:"selection",controller:"controller",root_frozen_controller:"frozen_controller",root_freeze_binding:"author_freeze_join",activation_template:"template",whole_data_inverse:"data_inverse"}))C("index."+k,same(I[k],q[v].pin));
 C("index.fixed_counts",same(I.current_counts,{copied_objects:34,copied_object_bytes:34169576,prior_source_audits:350,prior_public_types:293,new_sources:3,new_source_bytes:29872,new_source_audits:25,new_public_types:30}));
 for(const [n,r] of I.selected_sources.entries()){const x=m.build_order[n];C("index.subject."+n,r.module===x.module&&same(r.source,x.source)&&same(r.driver,x.public_type_audit.source)&&same(r.author_api,x.author_api));}
 C("index.no_execution",I.source_execution===0&&I.provider_execution===0&&I.control_execution===0&&I.activation_performed===false);
 for(const [k,v] of Object.entries({controller:"controller",authority:"authority",workflow:"workflow"})){C("freeze_binding.disabled."+k,same(F.disabled[k],q[v].pin));C("freeze_binding.frozen."+k,same(F.frozen[k],q["frozen_"+v].pin));}
 C("freeze_binding.exact_inputs",same(F.interface,q.interface.pin)&&same(F.whole_inverse,q.freeze_inverse.pin)&&same(F.manifest,q.manifest.pin)&&same(F.selection,q.selection.pin));
 C("freeze_binding.extent_and_counts",F.five_field_count===5&&F.function_changes===0&&F.source_changes===0&&F.driver_changes===0&&same(F.counts,m.counts)&&same(F.limits,m.limits)&&F.activation_performed===false);
 C("append.frozen_inputs",same(P.root_frozen_inputs,A.root_freeze)&&same(M.root_freeze,q.author_freeze_join.pin));
 for(const v of ["author_index","author_api","author_map","interface","frozen_controller","frozen_authority","frozen_workflow"])C("handoff.pin."+v,q.author_handoff.raw.includes(q[v].pin.git_blob));
 const authorChecks=J(get(A.static_review.checks));
 C("author.checker_result_bound",authorChecks.checks_count===460&&authorChecks.open_findings===0&&I.checks_count===460&&same(I.closed_author_checks,A.static_review.checks));
 C("historical_probe.qualified",A.historical_probe.theorem_count===0&&A.historical_probe.source_audits===0&&A.historical_probe.public_types===4&&A.historical_probe.current_source_calls===0&&A.historical_probe.kind==="BOUNDED_COMPUTATIONAL_EVIDENCE_NO_THEOREM");
 const fail=checks.filter(x=>!x.pass);
 return {schema:"P196_FRONTIER_GUARD11_FINAL_DELIVERY_CHECKS_V1",comparison_count:checks.length,open_findings:fail,checks,controller_execution:0,source_execution:0,provider_replay:0,binary_acquisition:0,original_endpoint_acquisition:0,physical_stage_claim:false};
}
