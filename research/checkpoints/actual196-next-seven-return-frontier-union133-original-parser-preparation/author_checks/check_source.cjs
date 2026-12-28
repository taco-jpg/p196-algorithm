"use strict";
function check(I,H){
 const rows=[];const ck=(name,pass,detail)=>{const r={name,pass:pass===true};if(detail!==undefined)r.detail=detail;rows.push(r);};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const J=id=>JSON.parse(I.files[id].text),T=id=>I.files[id].text;
 const pin=id=>H(T(id)),keys=x=>Object.keys(x).sort();
 for(const[id,f]of Object.entries(I.files))ck("whole_ref_"+id,eq(H(f.text),f.pin));
 const B=J("baseline_static"),S=J("current_static"),scope=J("runtime_scope"),types=J("runtime_types"),union=J("runtime_union"),P=T("current_parser"),old=T("baseline_parser");
 ck("current_static_schema",S.schema==="p196-next-seven-return-frontier-union133-parser-static-v1");
 ck("exact_fixed_counts",eq(S.fixed_counts,{modules:7,endpoints:16,native_stages:21,retained_providers:133,prospective_modules:140}));
 ck("current_actual_runtime_core",S.source_core===I.runtime_core&&/^[a-f0-9]{40}$/.test(I.runtime_core));
 ck("current_runtime_prefix",S.source_prefix===I.runtime_prefix);
 ck("current_controller_complete_pin",eq(S.controller_pin,pin("runtime_controller")));
 ck("current_scope_complete",eq(S.scope_template,scope));
 ck("current_full_types_complete",eq(S.fullTypes,types));
 ck("current_union_complete_pin",eq(S.provider_union_pin,pin("runtime_union")));
 ck("generic25151_literal",P.slice(0,25151)===old.slice(0,25151));
 ck("generic25151_pin",eq(H(P.slice(0,25151)),{bytes:25151,sha256:"5bf976e42cf9ede69ad4d98a908ea1a163a062224d9beb86c333e3cd314159e5",git_blob:"30c6a501955854458c77529902222c84b7fa877c"}));
 ck("two_literal_separators",P.slice(25151,25153)==="\n\n"&&old.slice(25151,25153)==="\n\n");
 let fwd=old;
 for(const f of I.delta.frames){ck("forward_count_"+f.index,fwd.split(f.before).length-1===f.count);fwd=fwd.split(f.before).join(f.after);}
 ck("complete_forward",fwd===P);
 let inv=P;
 for(const f of I.delta.frames.slice().reverse()){ck("inverse_count_"+f.index,inv.split(f.after).length-1===f.count);inv=inv.split(f.after).join(f.before);}
 ck("complete_inverse",inv===old);
 ck("compiled_complete_static_pin",P.includes("const NEXT_SEVEN_RETURN_FRONTIER_STATIC_PIN = "+JSON.stringify(pin("current_static"))+";"));
 ck("compiled_actual_core",P.includes('fixed.source_core === "'+I.runtime_core+'"'));
 ck("all_template_slots_resolved",!P.includes("__ACTUAL_"));
 ck("fixed_export",P.includes("function verifyNextSevenReturnFrontierNativeTranscript(input, staticText, U)")&&P.endsWith("module.exports = {\n  verifyNextSevenReturnFrontierNativeTranscript,\n  NEXT_SEVEN_RETURN_FRONTIER_STATIC_PIN,\n  NEXT_SEVEN_RETURN_FRONTIER_BASELINE_PIN\n};\n"));

 ck("seven_scope_targets",scope.targets.length===7&&scope.new_module_count===7);
 ck("sixteen_scope_endpoints",scope.new_endpoint_count===16&&scope.targets.reduce((n,t)=>n+t.endpoints.length,0)===16);
 ck("twenty_one_scope_stages",scope.new_native_stages===21);
 ck("retained133_scope",scope.old_module_count===133&&scope.provider_union_count===133);
 ck("seven_complete_type_modules",types.modules.length===7&&types.new_module_count===7&&types.new_endpoint_count===16);
 const A=I.source_authority.targets,maps=["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"];
 for(let i=0;i<7;i++){
  const t=scope.targets[i],a=A[i],m=types.modules[i],b=B.fullTypes.modules[i+1];
  ck("target_order_"+i,t.module===a.module&&m.module===t.module&&b.module===t.module);
  ck("target_endpoints_"+i,eq(t.endpoints,a.endpoints)&&eq(m.endpoints,t.endpoints));
  for(const k of ["source","audit"]){
   ck(k+"_origin_commit_"+i,t[k+"_origin_commit"]===a[k].commit);
   ck(k+"_origin_path_"+i,t[k+"_origin_path"]===a[k].path);
   ck(k+"_origin_pin_"+i,t[k+"_bytes"]===a[k].bytes&&t[k+"_sha256"]===a[k].sha256&&t[k+"_git_blob"]===a[k].git_blob);
  }
  ck("genuine_origin_"+i,Object.entries(a.genuine).every(([k,v])=>t.original_source_review[k]===v));
  for(const k of ["imports","source_axiom_commands","audit_axiom_commands","source_review_schema","source_review_representation","argument_order","explicit_argument_counts"])ck("authority_"+i+"_"+k,eq(t[k],a[k]));
  for(const map of maps){
   ck("complete_map_keys_"+i+"_"+map,eq(keys(m[map]),t.endpoints.slice().sort()));
   ck("unchanged_full_map_"+i+"_"+map,eq(m[map],b[map]));
  }
  for(const ep of t.endpoints){
   ck("raw_source_audit_"+ep,m.raw_public_types[ep]===m.raw_expanded_types[ep]);
   ck("trimmed_source_audit_"+ep,m.full_public_types[ep]===m.full_expanded_types[ep]&&m.full_public_types[ep]===m.raw_public_types[ep].trim());
   ck("explicit_caller_count_"+ep,m.argument_order[ep].length===m.explicit_argument_counts[ep]&&eq(m.argument_order[ep],t.argument_order[ep]));
  }
 }
 const oldUnion=J("baseline_union"),accepted=I.accepted_import_only;
 ck("union133_count",union.providers.length===133&&union.provider_count===133&&union.ready_provider_count===133);
 ck("all132_prior_provider_rows_literal",eq(union.providers.slice(0,132),oldUnion.providers));
 ck("removed_accepted_provider_is_import_only",!scope.targets.some(t=>t.module===accepted.module)&&union.providers[132].module===accepted.module);
 ck("appended_original_object",union.providers[132].object.bytes===accepted.object.bytes&&union.providers[132].object.sha256===accepted.object.sha256);
 const expected=Object.fromEntries(union.providers.map(p=>[p.module,{bytes:p.object.bytes,sha256:p.object.sha256}]));
 ck("complete_expected133_old_objects",eq(S.expectedOldObjects,expected)&&keys(expected).length===133);
 ck("old132_object_map_literal",Object.entries(B.expectedOldObjects).every(([m,v])=>eq(S.expectedOldObjects[m],v)));
 ck("no_selected_rebuild",scope.targets.every(t=>!Object.hasOwn(S.expectedOldObjects,t.module)));

 ck("literal_checker_digest",S.expectedCheckerSha256===B.expectedCheckerSha256);
 ck("literal_strict_stage_pin",eq(S.native_stage_pin,B.native_stage_pin)&&S.native_stage_pin.bytes===5290);
 const ctl=T("runtime_controller"),at=ctl.indexOf("    def stage("),end=ctl.indexOf("    def execute(",at);
 ck("actual_current_strict_stage",at>=0&&end>at&&eq(H(ctl.slice(at,end)),S.native_stage_pin));
 for(const k of ["freeze_fields","parser_limits","transport_member","expected_workflow_path","expected_job_name"])ck("literal_static_guard_"+k,eq(S[k],B[k]));
 ck("scope_unarmed",scope.status!=="FROZEN"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 const wf=T("runtime_workflow"),clean=x=>x.trim().replace(/^(['"])(.*)\1$/,"$2");
 const workflowName=wf.match(/^name:\s*(.+)$/m);
 ck("actual_workflow_name",workflowName&&clean(workflowName[1])===S.expected_workflow_name);
 const stepNames=Array.from(wf.matchAll(/^\s*- name:\s*(.+)$/gm),m=>clean(m[1]));
 let prev=-1;
 for(const role of ["preflight","prepare","native","collect"]){const name=S.expected_step_names[role],ix=stepNames.indexOf(name);ck("workflow_step_"+role,typeof name==="string"&&stepNames.filter(x=>x===name).length===1&&ix>prev);prev=ix;}
 ck("actual_workflow_runtime_prefix",wf.includes(I.runtime_prefix));
 ck("exact_terminal_pin_shape",P.includes('H.eq(input.terminalPin,\n      {bytes:terminal.bytes,sha256:terminal.sha256})'));
 ck("actual_saved_git_origin_guard",P.includes('check("saved_original_complete_origin", origin(suppliedOrigin)')&&P.includes('check("saved_original_commit_and_tree", suppliedCommit'));
 ck("five_field_freeze_only",P.includes('check("only_five_activation_fields_changed",\n      H.eq(stripFreeze(scope), stripFreeze(fixed.scope_template)))'));
 ck("ordered_workflow_guards",P.includes('check("ordered_native_workflow_steps"')&&P.includes('nativeLines.length === 0 || (cleanStep(preflight) && cleanStep(prepare))'));
 ck("success_requires_seven_twentyone",P.includes("base.verified_accepted_modules.length === 7 && base.native_stage_count === 21"));
 ck("full_selected_count_seven",P.includes("all_selected_modules_admitted:valid && accepted.length === 7"));
 ck("global_fail_closed",P.includes("const valid = failures.length === 0 && base?.transcript_valid === true;")&&P.includes("const verifiedNames = valid ? base.verified_accepted_modules : [];"));
 ck("failure_sorry_diagnostic_only",P.includes("Failure-stage sorryAx is diagnostic only."));
 ck("external_one_shot_owner_literal",P.includes("Root owns the external original-acquisition/parser latch. This pure function cannot independently enforce that an external caller invokes it only once."));
 ck("no_custody_promotion",P.includes("retained_provider_count:133, provider_retention_performed:false")&&P.includes("received_carrier:null"));
 ck("metadata_only_author_scope",I.actions.parser_function_evaluations===0&&I.actions.actual_parser_invocations===0&&I.actions.synthetic_parser_invocations===0&&I.actions.native_invocations===0&&I.actions.original_requests===0&&I.actions.archive_requests===0);
 ck("current_parser_author_distinct_from_runtime",I.parser_author==="/root/native117_retry"&&I.runtime_author==="/root/verification_access");
 ck("actual_d84b_authorship",J("baseline_author").author==="Serotine95 /root"&&I.provenance.actual_author==="Serotine95 /root");


 let staticForward=JSON.parse(T("baseline_static"));
 for(const f of I.delta.static_property_replacements){ck("static_forward_before_"+f.property,eq(staticForward[f.property],f.before));staticForward[f.property]=f.after;}
 ck("static_complete_forward",JSON.stringify(staticForward,null,2)+"\n"===T("current_static"));
 let staticInverse=JSON.parse(T("current_static"));
 for(const f of I.delta.static_property_replacements.slice().reverse()){ck("static_inverse_before_"+f.property,eq(staticInverse[f.property],f.after));staticInverse[f.property]=f.before;}
 ck("static_complete_inverse",JSON.stringify(staticInverse,null,2)+"\n"===T("baseline_static"));
 ck("static_before_complete_pin",eq(I.delta.static_before,pin("baseline_static")));
 ck("static_after_complete_pin",eq(I.delta.static_after,pin("current_static")));

 const Bound=J("runtime_binding"),Contract=J("runtime_contract"),meta=I.runtime_metadata;
 ck("actual_binding_current_core",Bound.source_commit===I.runtime_core&&Contract.reviewed_commit===I.runtime_core);
 ck("actual_source_tree",meta.commit.sha===I.runtime_core&&meta.commit.tree.sha===Bound.source_tree);
 ck("sole_actual_data_parent",meta.commit.parents.length===1&&meta.commit.parents[0].sha===Bound.sole_parent&&Bound.sole_parent==="3f7aeaebf7ce4552d48c0667f7f38d3c70767c7a");
 ck("bound_prefix_and_preparation",Bound.prefix===I.runtime_prefix&&Bound.source_preparation_tree===meta.preparation_tree.sha);
 let address=meta.commit.tree.sha;
 const segments=["research","checkpoints","actual196-next-seven-return-frontier-union133-native-preparation"];
 for(let i=0;i<segments.length;i++){const tree=meta.path_chain[i],leaf=tree.tree.find(x=>x.path===segments[i]);ck("actual_prefix_chain_"+i,tree.sha===address&&leaf&&leaf.type==="tree"&&leaf.mode==="040000");address=leaf?.sha;}
 ck("actual_preparation_tree_address",address===meta.preparation_tree.sha);
 ck("current_binding_scope",eq(Bound.fixed_scope,{old_module_count:133,new_module_count:7,new_endpoint_count:16,new_native_stages:21,prospective_provider_count:140}));
 ck("target_descriptor_actual",H(JSON.stringify(canon(scope.targets))).sha256===Bound.target_descriptor_sha256&&Bound.target_descriptor_sha256===Contract.target_descriptor_sha256);
 for(const id of ["controller","scope","workflow","types","union"]){
  const f=I.files["runtime_"+id],local=f.path.slice(I.runtime_prefix.length+1),leaf=meta.preparation_tree.tree.find(x=>x.path===local);
  ck("actual_leaf_"+id,leaf&&leaf.mode==="100644"&&leaf.type==="blob"&&leaf.size===f.pin.bytes&&leaf.sha===f.pin.git_blob);
  if(id!=="scope"){const br=Object.values(Bound.roles).filter(x=>x.path===f.path),cr=Object.values(Contract.roles).filter(x=>x.path===f.path);ck("bound_role_"+id,br.length===1&&cr.length===1&&eq(br[0],cr[0])&&br[0].bytes===f.pin.bytes&&br[0].sha256===f.pin.sha256&&br[0].git_blob===f.pin.git_blob);}
 }
 ck("binding_does_not_change_executable",Bound.source_executable_modified_by_binding===false);
 ck("binding_freeze_fields_literal",eq(Bound.freeze_fields,S.freeze_fields)&&eq(Contract.freeze_fields,S.freeze_fields));
 const admit=J("custody_admission"),desc=J("custody_descriptor"),batch=J("custody_batch"),last=union.providers[132];
 ck("actual_root_admission_status",admit.status==="ROOT_ADMITTED_RECEIVED_PROVIDER133"&&admit.checks_failed===0);
 ck("actual_root_admission_count",admit.previous_provider_count===132&&admit.retained_provider_count===133&&admit.new_provider_count===1);
 ck("one_admitted_module",admit.admitted_module===accepted.module&&eq(batch.module_order,[accepted.module])&&eq(desc.module_order,[accepted.module]));
 ck("actual_descriptor_carrier",desc.carrier.commit===admit.data_core.sha&&desc.carrier.tree===admit.data_core.tree.sha);
 ck("exact_admitted_object_origin",eq(last.object,admit.object_origin)&&last.object.git_blob===accepted.object.git_blob);
 ck("exact_received_source_origin",last.source.received_commit===admit.source_origin.commit&&last.source.received_path===admit.source_origin.path&&last.source.received_git_blob===admit.source_origin.git_blob);
 ck("exact_descriptor_pin",eq(last.descriptor_origin,admit.descriptor)&&eq(batch.groups[0].descriptor_origin,admit.descriptor));
 ck("actual_root_admission_union_origin",eq(union.custody_admission_origin,accepted.admission));
 ck("historical132_context_literal",eq(desc.expected_old_objects,B.expectedOldObjects)&&desc.historical_context_provider_count===132);
 ck("retained_original_receipts",batch.original_stage_receipts===3&&batch.full_endpoint_count===5&&batch.selected_member_count===10);
 ck("accepted_import_replay_prohibited",last.accepted_proof_replay_allowed===false);
 ck("all_author_parser_evaluations_zero",I.actions.parser_function_evaluations===0&&I.actions.actual_parser_invocations===0&&I.actions.synthetic_parser_invocations===0);


 const PB=J("parser_binding/ACTUAL_PARSER_BINDING.json"),PC=J("parser_binding/PARSER_CONTRACT.json"),PA=J("parser_binding/API_BINDINGS.json"),PM=I.parser_metadata;
 ck("actual_parser_core",PB.source_commit===I.parser_core&&PM.commit.sha===I.parser_core);
 ck("actual_parser_tree_parent",PB.source_tree===PM.commit.tree.sha&&PM.commit.parents.length===1&&PM.commit.parents[0].sha===PB.source_parent&&PB.source_parent===I.files.runtime_binding.commit);
 ck("native_source_binding_in_parser",PB.runtime_core===I.runtime_core&&PB.runtime_binding===I.files.runtime_binding.commit);
 ck("actual_parser_complete_pin",eq({bytes:PB.parser.bytes,sha256:PB.parser.sha256,git_blob:PB.parser.git_blob},pin("current_parser"))&&PB.parser.commit===I.parser_core);
 ck("actual_static_complete_pin",eq({bytes:PB.static_packet.bytes,sha256:PB.static_packet.sha256,git_blob:PB.static_packet.git_blob},pin("current_static"))&&PB.static_packet.commit===I.parser_core);
 ck("parser_binding_does_not_change_source",PB.source_changed_by_binding===false);
 ck("bound_contract_current",PC.parser_core===I.parser_core&&PC.runtime_core===I.runtime_core&&PC.source_identity_binding_pending===false);
 ck("bound_contract_actual_counts",eq(PC.scope,S.fixed_counts));
 ck("bound_api_current",PA.source_core===I.parser_core&&PA.native_core===I.runtime_core&&eq(PA.full_type_inventory,S.fullTypes));
 ck("future_original_not_fabricated",PB.actual_original_identity===null&&PC.actual_future_identity===null&&PA.actual_future_identity===null);
 ck("no_independent_selfapproval",PB.independent_parser_approval===false&&PC.boundary.independent_parser_review===false);
 const inputTemplate=J("parser_core/ORIGINAL_INPUT_TEMPLATE.json");
 ck("future_input_still_unbound",inputTemplate.log===null&&inputTemplate.terminalPin===null&&inputTemplate.terminalOrigin===null&&inputTemplate.originalMetadata===null&&inputTemplate.scope===null);
 for(const[name,p]of Object.entries(PB.core_files)){const leaf=PM.preparation_tree.tree.find(x=>x.path===name);ck("actual_parser_core_leaf_"+name,leaf&&leaf.type==="blob"&&leaf.mode==="100644"&&leaf.sha===p.git_blob&&leaf.size===p.bytes);}
 for(const[name,p]of Object.entries(PB.historical_files)){const leaf=PM.preparation_tree.tree.find(x=>x.path===name);ck("literal_historical_parser_leaf_"+name,leaf&&leaf.type==="blob"&&leaf.sha===p.git_blob&&leaf.size===p.bytes);}

 return{schema:"p196-seven-return-parser-source-checks-v1",checks_passed:rows.filter(r=>r.pass).length,checks_failed:rows.filter(r=>!r.pass).length,checks:rows,actual_parser_invocations:0,synthetic_parser_invocations:0};
}module.exports={check};
