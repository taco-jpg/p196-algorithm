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
 return{schema:"p196-seven-return-parser-source-checks-v1",checks_passed:rows.filter(r=>r.pass).length,checks_failed:rows.filter(r=>!r.pass).length,checks:rows,actual_parser_invocations:0,synthetic_parser_invocations:0};
}module.exports={check};
