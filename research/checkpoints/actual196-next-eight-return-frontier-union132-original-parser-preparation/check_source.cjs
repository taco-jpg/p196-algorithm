"use strict";
function checkParserSource(T,E,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),put=(name,pass)=>checks.push({name,pass:pass===true}),J=k=>JSON.parse(T[k]);
 for(const r of E)put("complete_input_pin:"+r.id,eq(H(T[r.id]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
 const S=J("static"),B=J("baseline_static"),scope=J("scope"),types=J("types"),U=J("union"),D=J("delta");
 let text=T.baseline_parser;
 D.frames.forEach((f,i)=>{put("forward_frame_count:"+i,text.split(f.before).length-1===f.count);text=text.split(f.before).join(f.after);});
 put("all_forward_frames_exact",text===T.parser);
 for(let i=D.frames.length-1;i>=0;i--){const f=D.frames[i];put("inverse_frame_count:"+i,text.split(f.after).length-1===f.count);text=text.split(f.after).join(f.before);}
 put("all_inverse_frames_exact",text===T.baseline_parser);
 put("literal_generic_prefix",T.parser.slice(0,25151)===T.baseline_parser.slice(0,25151));
 put("generic_pin",eq(H(T.parser.slice(0,25151)),D.generic_prefix));
 put("actual_core",S.source_core==="b6f003fd882dafd709f38e792815b65e7bc9beeb");
 put("actual_prefix",S.source_prefix==="research/checkpoints/actual196-next-eight-return-frontier-union132-native-preparation");
 put("current_schema",S.schema==="p196-next-eight-return-frontier-union132-parser-static-v1");
 put("fixed_counts",eq(S.fixed_counts,{modules:8,endpoints:21,native_stages:24,retained_providers:132,prospective_modules:140}));
 put("full_scope_literal",eq(S.scope_template,scope));
 put("full_type_inventory_literal",eq(S.fullTypes,types));
 put("controller_pin",eq(S.controller_pin,H(T.controller)));
 put("union_pin",eq(S.provider_union_pin,H(T.union)));
 put("scope_unarmed",scope.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 put("static_complete_compiled_pin",T.parser.includes("const NEXT_EIGHT_RETURN_FRONTIER_STATIC_PIN = "+JSON.stringify(H(T.static))+";"));
 put("no_placeholders",!/__CURRENT_/.test(T.parser));
 put("explicit_current_export",T.parser.includes("module.exports = {\n  verifyNextEightReturnFrontierNativeTranscript,"));
 put("only_current_wrapper",!T.parser.includes("verifyNextThreeUpperFourthNativeTranscript"));
 put("fixed_source_in_wrapper",T.parser.includes('fixed.source_core === "'+S.source_core+'"'));
 put("current_input_schema",T.parser.includes('input.schema !== "p196-next-eight-return-frontier-union132-original-input-v1"'));
 put("old_objects_exact",eq(S.expectedOldObjects,Object.fromEntries(U.providers.map(p=>[p.module,{bytes:p.object.bytes,sha256:p.object.sha256}]))));
 put("retained_count",Object.keys(S.expectedOldObjects).length===132);
 put("baseline129_preserved",Object.entries(B.expectedOldObjects).every(([m,p])=>eq(p,S.expectedOldObjects[m]))&&Object.keys(B.expectedOldObjects).length===129);
 put("checker_preserved",S.expectedCheckerSha256===B.expectedCheckerSha256);
 put("stage_pin_preserved",eq(S.native_stage_pin,B.native_stage_pin)&&S.native_stage_pin.bytes===5290);
 put("five_freeze_fields_literal",eq(S.freeze_fields,B.freeze_fields)&&S.freeze_fields.length===5);
 put("limits_literal",eq(S.parser_limits,B.parser_limits));
 put("workflow_path_literal",S.expected_workflow_path===B.expected_workflow_path);
 put("job_literal",S.expected_job_name===B.expected_job_name);
 put("transport_member_literal",S.transport_member===B.transport_member);
 put("actual_workflow_name",T.workflow.startsWith("name: "+S.expected_workflow_name+"\n"));
 for(const[k,n]of Object.entries(S.expected_step_names))put("actual_step:"+k,T.workflow.includes("      - name: "+n+"\n"));
 put("target_modules",eq(scope.targets.map(t=>t.module),types.modules.map(t=>t.module))&&types.modules.length===8);
 put("target_endpoint_count",types.modules.reduce((n,t)=>n+t.endpoints.length,0)===21);
 for(let i=0;i<8;i++){
  const t=scope.targets[i],v=types.modules[i];
  put("target_endpoints:"+i,eq(t.endpoints,v.endpoints));
  for(const field of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])put("all_type_keys:"+i+":"+field,eq(Object.keys(v[field]),t.endpoints));
  put("type_argument_keys:"+i,eq(Object.keys(v.argument_order),t.endpoints)&&eq(Object.keys(v.explicit_argument_counts),t.endpoints));
 }
 put("generic_marker_names_preserved",T.parser.slice(0,25151)===T.baseline_parser.slice(0,25151));
 put("no_new_io",!/\b(require|fetch|exec|spawn|readFileSync|writeFileSync)\s*\(/.test(T.parser.slice(25151)));
 return {schema:"p196-next-eight-parser-source-checks-v1",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,parser_invocations:0,native_processes:0,old_suites_replayed:0};
}
module.exports={checkParserSource};
