function validatePacket(files,H,D){
 const checks=[];
 const check=(id,pass,detail)=>checks.push({id,pass,...(detail?{detail}:{})});
 const read=p=>{if(typeof files[p]!=="string")throw Error("Missing file "+p);return files[p];};
 const source=read("RootEightPhaseFortyThreeSevenEightSixteenEarlierPreimages.lean");
 const identity=JSON.parse(read("source_identity.json"));
 const pin=H.pin(source);
 for(const k of ["bytes","sha256","git_blob_computed"])check("subject_"+k,pin[k]===identity[k]);
 check("subject_no_holes",!/\bsorry\b|\badmit\b|\baxiom\s/.test(source));
 check("subject_no_native_evaluation",!/\bnative_decide\b|#eval|#reduce/.test(source));
 const declarations=JSON.parse(read("complete_new_declarations.json"));
 check("thirteen_bodies",declarations.filter(x=>x.kind==="theorem").length===13);
 check("five_definitions",declarations.filter(x=>x.kind!=="theorem").length===5);
 check("seven_audits",(source.match(/^#print axioms /gm)||[]).length===7);
 for(const r of declarations){
  check("declaration_exact_"+r.name,D.decl(source,r.name)===r.complete_declaration);
  check("declaration_pin_"+r.name,H.sha256(r.complete_declaration)===r.pin.sha256);
  check("declaration_offset_"+r.name,source.slice(r.offset,r.offset+r.complete_declaration.length)===r.complete_declaration);
  if(r.kind==="theorem"){
   check("closed_body_"+r.name,r.complete_declaration.includes(":= by"));
   if(r.visibility==="public")check("no_list_context_omega_"+r.name,!/\bomega\b/.test(r.complete_declaration));
  }
 }
 const full=JSON.parse(read("full_direct_project_sources.json"));
 check("fourteen_full_sources",Object.keys(full).length===14);
 for(const[m,r]of Object.entries(full)){
  const p=H.pin(r.text);
  check("supplier_bytes_"+m,p.bytes===r.bytes);
  check("supplier_sha_"+m,p.sha256===r.sha256);
  check("supplier_git_"+m,p.git_blob_computed===r.git_blob_computed);
  if(r.authority.status==="ACCEPTED_654_EXACT_TUPLE")
   check("accepted_tuple_"+m,r.authority.tuple.module===m&&r.authority.tuple.source_sha256===r.sha256);
 }
 const contracts=JSON.parse(read("project_contracts.json"));
 check("thirtytwo_project_contracts",contracts.length===32);
 check("unique_project_contracts",new Set(contracts.map(r=>r.module+"."+r.name)).size===contracts.length);
 for(const r of contracts){
  const supplier=full[r.module];
  check("contract_in_full_source_"+r.name,!!supplier&&supplier.text.includes(r.complete_declaration));
  check("contract_source_sha_"+r.name,!!supplier&&supplier.sha256===r.source_pin.sha256);
 }
 const std=JSON.parse(read("standard_contracts.json"));
 check("thirtytwo_standard_contracts",std.length===32);
 check("nine_standard_files",new Set(std.map(x=>x.full_source_path)).size===9);
 for(const r of std){
  const t=read(r.full_source_path);
  check("standard_full_pin_"+r.name,H.sha256(t)===r.full_source_pin.sha256);
  check("standard_complete_segment_"+r.name,t.includes(r.complete_segment));
  check("standard_segment_pin_"+r.name,H.sha256(r.complete_segment)===r.segment_pin.sha256);
 }
 const aliases=JSON.parse(read("private_aliases.json"));
 check("four_pure_aliases",aliases.length===4);
 for(const r of aliases){
  check("macro_exact_"+r.name,source.includes(r.complete_macro));
  check("macro_is_identifier_only_"+r.name,r.complete_macro.includes("pure (Lean.mkIdent (Lean.mkPrivateNameCore"));
  check("private_target_full_"+r.name,full[r.target_module].text.includes(r.target_complete_declaration));
  check("private_target_module_"+r.name,r.complete_macro.includes(String.fromCharCode(96)+r.target_module));
  check("private_target_name_"+r.name,r.complete_macro.includes(String.fromCharCode(96)+r.target_user_name));
 }
 check("private_name_fixed_zero",read("standard/Lean/PrivateName.lean").includes("Name.mkNum (privateHeader ++ mainModule) 0 ++ n"));
 const parents=JSON.parse(read("physical_parent_preservation.json"));
 for(const r of parents){
  const type=D.result(source,r.next),p1=D.topAnd(type),p2=D.topAnd(p1[1]),p3=D.topAnd(p2[1]);
  check("whole_phase44_parent_"+r.next,D.norm(p1[0])===D.norm(r.parent_type));
  check("whole_noeight_parent_"+r.next,D.norm(p2[0])===D.norm(r.no_eight_type));
  check("whole_accepted479_pair_"+r.next,D.norm(p3[0])===D.norm("PhaseThirtyOneThirtyEightTrace Q ∧ PhaseThirtySevenFortyTerminalTrace Q"));
  check("caller_order_"+r.next,D.decl(source,r.next).includes(r.parent+" "+r.call));
  check("noeight_caller_order_"+r.next,D.decl(source,r.next).includes(r.no+" "+r.noCall));
 }
 const notes=JSON.parse(read("body_obligations.json"));
 check("thirteen_complete_obligations",notes.length===13);
 check("body_obligation_coverage",declarations.filter(x=>x.kind==="theorem").every(r=>notes.some(x=>x.name===r.name)));
 const delta=JSON.parse(read("history/exact_generic_adapter_delta.json"));
 check("generic_adapter_inverse",delta.inverse_exact===true);
 const bindings=JSON.parse(read("adopted_peer_bindings.json"));
 check("five_established_peer_bindings",bindings.length===5);
 for(const b of bindings)check("complete_peer_report_"+b.label,b.complete_report_read===true);
 const authority=JSON.parse(read("authority/current654.json"));
 check("frozen_authority654",authority.accepted_count===654);
 check("original_intake_not_reassessed",authority.original_intake_reassessed===false);
 check("source_bank_not_build_plan",authority.source_bank_is_build_plan===false);
 check("complete_phase40_residual",source.includes("phase40FourteenTail b D=R++[10]"));
 check("actual_low_inlet_after_rows",source.includes("D=aligned P 1 1")&&source.includes("phase40_six_eight_inlet a b c hrows.2"));
 check("actual_following_reverse_port",source.includes("exitCarry P.reverse 1=1"));
 check("generic_prefix_only_full_map",source.includes("phase8Prefix R 8=11::6::z::Z"));
 check("no_empty_following_premise",!D.result(source,"phase40_six_eight_complete_sources").includes("P≠[]"));
 return {schema:"p196-t16-phase38-author-static-checks/v1",scope:"Exact text, interfaces, parent preservation and byte custody; no Lean execution.",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length};
}
