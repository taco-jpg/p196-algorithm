"use strict";
function check(I,H){
 const rows=[]; const ck=(name,pass)=>rows.push({name,pass:pass===true});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const B=JSON.parse(I.baseline_static), V=JSON.parse(I.current_inventory), C=JSON.parse(I.current_closure), A=I.authority;
 ck("fixed_seven_modules",V.modules.length===7&&V.new_module_count===7);
 ck("fixed_sixteen_endpoints",V.new_endpoint_count===16&&V.modules.reduce((n,m)=>n+m.endpoints.length,0)===16);
 ck("selected_scope",C.selected_module_count===7&&C.selected_endpoint_count===16&&C.new_native_stages===21);
 ck("actual_custody_pending",C.accepted_import_only.carrier===null&&C.accepted_import_only.descriptor===null&&C.current_received_provider_count===132&&C.required_received_provider_count===133);
 ck("removed_accepted_target",!V.modules.some(m=>m.module===C.accepted_import_only.module));
 const maps=["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"];
 for(let i=0;i<7;i++){
  const n=V.modules[i],o=B.fullTypes.modules[i+1],t=C.targets[i],u=A.targets[i];
  ck("ordered_module_"+i,n.module===o.module&&n.module===u.module);
  for(const m of maps)ck("literal_"+i+"_"+m,eq(n[m],o[m]));
  for(const [kind,pre]of [["source","source"],["audit","audit"]])ck(kind+"_origin_"+i,t[pre+"_origin_commit"]===u[kind].commit&&t[pre+"_origin_path"]===u[kind].path&&t[pre+"_bytes"]===u[kind].bytes&&t[pre+"_sha256"]===u[kind].sha256&&t[pre+"_git_blob"]===u[kind].git_blob);
  ck("genuine_origin_"+i,Object.entries(u.genuine).every(([k,v])=>t.original_source_review[k]===v));
 }
 ck("current_task14_source",A.targets[0].source.commit==="709d12001c07c661abdf2c8de66489ba1fd8daaa");
 ck("current_task14_genuine",A.targets[0].genuine.commit==="faea681581de936cfc85cade3644642cbabc26fc");
 ck("unchanged_original_task14_audit",A.targets[0].audit.commit==="52b3f378f8e5dbf507dbbb3ea7f7a0ece4ad601f");
 let fwd=I.baseline_parser;
 for(const f of I.delta.frames){ck("forward_count_"+f.index,fwd.split(f.before).length-1===f.count);fwd=fwd.split(f.before).join(f.after);}
 ck("complete_template_forward",fwd===I.template);
 let inv=I.template;
 for(const f of I.delta.frames.slice().reverse()){ck("inverse_count_"+f.index,inv.split(f.after).length-1===f.count);inv=inv.split(f.after).join(f.before);}
 ck("complete_template_inverse",inv===I.baseline_parser);
 const marker="/* Fixed",a=I.baseline_parser.indexOf(marker),b=I.template.indexOf(marker);
 ck("literal_generic_prefix",a===b&&I.baseline_parser.slice(0,a)===I.template.slice(0,b));
 ck("generic_exact25151",eq(H(I.template.slice(0,25151)),{bytes:25151,sha256:"5bf976e42cf9ede69ad4d98a908ea1a163a062224d9beb86c333e3cd314159e5",git_blob:"30c6a501955854458c77529902222c84b7fa877c"}));
 ck("literal_two_separator_newlines",I.template.slice(25151,b)==="\n\n");
 ck("actual_static_pending",I.template.includes("= __ACTUAL_STATIC_PACKET_PIN_PENDING__;"));
 ck("actual_runtime_pending",I.template.includes('fixed.source_core === "__ACTUAL_RUNTIME_CORE_PENDING__"'));
 ck("not_activation_ready",A.activation_ready===false&&A.current_runtime_core===null&&A.current_runtime_binding===null);
 ck("baseline_authorship_from_actual",JSON.parse(I.baseline_author).author==="Serotine95 /root"&&I.provenance.actual_author==="Serotine95 /root");
 ck("metadata_checks_only",I.actions.parser_function_evaluations===0&&I.actions.original_requests===0&&I.actions.archive_requests===0&&I.actions.native_invocations===0);
 return {schema:"p196-seven-parser-conditional-source-checks-v1",checks_passed:rows.filter(r=>r.pass).length,checks_failed:rows.filter(r=>!r.pass).length,checks:rows,parser_function_evaluations:0};
}module.exports={check};
