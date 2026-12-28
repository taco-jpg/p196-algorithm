function checkReboundParser(I,H){
 const C=[],ck=(name,pass)=>C.push({name,pass:pass===true});
 const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const A=I.adaptation,K=I.contract,O=JSON.parse(I.old_static),S=JSON.parse(I.static_text);
 ck("old_parser_exact",eq(H(I.old_parser),A.baseline.parser));
 ck("old_static_exact",eq(H(I.old_static),A.baseline.static));
 ck("current_parser_exact",eq(H(I.parser),A.current.parser)&&eq(H(I.parser),K.parser_pin));
 ck("current_static_exact",eq(H(I.static_text),A.current.static)&&eq(H(I.static_text),K.static_packet_pin));
 ck("exact_two_identity_frames",A.parser_frames.length===2);
 let s=I.old_parser;for(const [i,f]of A.parser_frames.entries()){ck("unique_forward_frame:"+i,s.split(f.before).length===2);s=s.replace(f.before,f.after);}
 ck("whole_forward_parser",s===I.parser);
 for(const [i,f]of [...A.parser_frames].reverse().entries()){ck("unique_inverse_frame:"+i,s.split(f.after).length===2);s=s.replace(f.after,f.before);}
 ck("whole_inverse_parser",s===I.old_parser);
 ck("literal_generic_prefix",I.parser.slice(0,25151)===I.old_parser.slice(0,25151)&&eq(H(I.parser.slice(0,25151)),{bytes:K.baseline_parser.bytes,sha256:K.baseline_parser.sha256,git_blob:K.baseline_parser.git_blob}));
 ck("exact_appended_wrapper",eq(H(I.parser.slice(25151)),K.appended_wrapper_pin));
 const expected={...O,source_core:I.core,controller_pin:I.controller_pin};
 ck("only_two_static_fields",eq(S,expected)&&A.static_fields.length===2);
 ck("whole_serialized_static",I.static_text===JSON.stringify(expected,null,2)+"\n");
 ck("fixed_current_source",S.source_core===I.core&&K.current_native_source===I.core&&A.current.source===I.core);
 ck("current_controller_pin",eq(S.controller_pin,I.controller_pin));
 ck("complete124_objects_literal",Object.keys(S.expectedOldObjects).length===124&&eq(S.expectedOldObjects,O.expectedOldObjects));
 ck("complete_four_type_maps_literal",eq(S.fullTypes,O.fullTypes));
 ck("fixed_counts",eq(S.fixed_counts,{modules:1,endpoints:4,native_stages:3,retained_providers:124,prospective_modules:125})&&eq(S.fixed_counts,K.fixed_counts));
 ck("entire_prepared_scope",eq(S.scope_template,JSON.parse(I.scope_text)));
 ck("strict_stage_literal",eq(S.native_stage_pin,O.native_stage_pin)&&eq(S.native_stage_pin,K.native_stage_pin));
 ck("unchanged_cli",I.cli===I.old_cli);
 ck("unchanged_template",I.template===I.old_template);
 ck("unchanged_hash_runtime",eq(H(I.hash_runtime),K.hash_runtime_pin));
 ck("no_future_authority_claim",K.future_original_read===false&&K.future_original_parsed===false&&K.actual_native_acceptance_claimed===false);
 ck("old_original_explicitly_closed",K.prior_parser_packet.closed_original_run===52263498556&&K.prior_parser_packet.log_requests_closed===1&&K.prior_parser_packet.formal_parser_invocations_closed===1&&K.prior_parser_packet.archive_requests_closed===0);
 ck("Root_retains_original_owner",K.one_shot_owner==="Root"&&K.current_actual_original_invocations===0);
 return C;
}
module.exports={checkReboundParser};
