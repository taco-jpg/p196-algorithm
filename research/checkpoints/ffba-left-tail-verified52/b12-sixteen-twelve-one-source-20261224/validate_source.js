function validateSourcePacket(files, H) {
  const checks=[];
  function check(name, ok, detail) { checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})}); }
  const source=files["RootEightThirteenTwelveSixteenTwelveOne.lean"];
  const deps=JSON.parse(files["dependency_bindings.json"]);
  const iface=JSON.parse(files["complete_headers.json"]);
  const registry=JSON.parse(files["registry.json"]);
  const core=JSON.parse(files["evidence/accepted514_core.json"]);
  const si=H.inspectLeanSource(source);
  check("source_sha256",H.sha256(source)==="9de1ed8694889ddb100329ec72ff69e7fc5d7e1c4c1668d6d5415c78abd2f2a4");
  check("source_utf8_bytes",H.utf8(source).length===34218);
  check("source_endpoint_count",si.audits.length===2);
  check("source_declaration_count",Object.keys(si.declarations).length===11);
  check("sole_direct_import",JSON.stringify(si.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenTwelveZero"]));
  check("explicit_accounting_namespace",source.includes("open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge"));
  check("fixed_heartbeat_limit",source.includes("set_option maxHeartbeats 4000000"));
  check("fixed_recursion_limit",source.includes("set_option maxRecDepth 10000"));
  check("auto_implicit_disabled",source.includes("set_option autoImplicit false"));
  check("async_disabled",source.includes("set_option Elab.async false"));
  check("no_admissions_or_runtime_tactics",!(/\b(sorry|admit|axiom|native_decide|run_tac|evalTactic)\b/.test(source)));
  check("no_global_state_simplification",!source.includes("simp_all"));
  check("no_unavailable_reduction_procedures",!source.includes("Nat.reduceEq")&&!source.includes("Nat.reduceLeDiff"));
  check("no_rewrite_simplifier_procedure",!(/\brw\s*\[[^\]]*Nat\.reduce/.test(source)));
  check("registry_module",registry.module==="P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenTwelveOne");
  check("registry_imports",JSON.stringify(registry.imports)===JSON.stringify(si.imports));
  check("registry_audits",JSON.stringify(registry.endpoints)===JSON.stringify(si.audits));
  check("all_headers_exact",JSON.stringify(iface.all_headers)===JSON.stringify(Object.fromEntries(Object.entries(si.declarations).map(([k,v])=>[k,v.header]))));
  for(const [name,header] of Object.entries(iface.all_headers))
    check("header:"+name,si.declarations[name]?.header===header);
  check("accepted514_core_digest",H.sha256(files["evidence/accepted514_core.json"])===deps.accepted_api_boundary.sha256);
  check("accepted514_count",core.pairs.length===514&&deps.accepted_api_boundary.count===514);
  const accepted=new Map(core.pairs.map(x=>[x.module,x]));
  check("new_module_not_accepted",!accepted.has(registry.module));
  check("fifteen_accepted_api_tuples",deps.exact_accepted_api_tuples.length===15);
  for(const row of deps.exact_accepted_api_tuples) {
    const a=accepted.get(row.module);
    check("accepted_tuple:"+row.module,!!a&&a.source_sha256===row.source_sha256&&a.object_sha256===row.object_sha256&&JSON.stringify(a.imports)===JSON.stringify(row.imports));
  }
  for(const row of deps.source_snapshots) {
    const text=files[row.path];
    check("snapshot_digest:"+row.path,typeof text==="string"&&H.sha256(text)===row.sha256);
    check("snapshot_size:"+row.path,H.utf8(text).length===row.utf8_bytes);
    const a=accepted.get(row.module);
    const isAccepted=!!a&&a.source_sha256===row.sha256;
    check("snapshot_status:"+row.path,isAccepted?
      row.status==="ACCEPTED514_SOURCE_API_METADATA_ONLY"&&row.accepted_tuple.object_sha256===a.object_sha256:
      row.status==="SOURCE_REVIEWED_OWN_NATIVE_GATE_PENDING");
    if(isAccepted) check("snapshot_imports:"+row.module,JSON.stringify(H.inspectLeanSource(text).imports)===JSON.stringify(a.imports));
  }
  for(const review of deps.adopted_reviews){
    check("review_digest:"+review.path,H.sha256(files[review.path])===review.sha256);
    check("review_size:"+review.path,H.utf8(files[review.path]).length===review.utf8_bytes);
  }
  const parent=files["support/RootEightThirteenTwelveSixteenTwelveZero.lean"];
  const parentInspection=H.inspectLeanSource(parent);
  const parentName="UniformCapLeftTailDynamics.returning_phase10_twelve_one_sixteen_twelve_zero";
  const currentName="UniformCapLeftTailDynamics.returning_phase10_twelve_one_sixteen_twelve_one";
  check("current_direct_parent_digest",H.sha256(parent)==="43b9b4e931dabe322031e83c68a206841155de641e0926ca9af965d6878570b6");
  check("direct_parent_binding",deps.direct_imports.length===1&&deps.direct_imports[0].source_sha256===H.sha256(parent)&&deps.direct_imports[0].status==="SOURCE_REVIEWED_NATIVE_PENDING");
  check("parent_header_exact",iface.parent_header===parentInspection.declarations[parentName].header);
  check("current_header_exact",iface.current_header===si.declarations[currentName].header);
  const prefix=iface.parent_header.replace("returning_phase10_twelve_one_sixteen_twelve_zero","returning_phase10_twelve_one_sixteen_twelve_one").slice(0,-3);
  check("literal_complete_parent_result_prefix",iface.current_header===prefix+" ∧\n          "+iface.append_only_conditional+" :=");
  check("parent_entry_count",iface.parent_entry_count===74&&iface.parent_witness_names.length===74);
  check("current_entry_count",iface.current_entry_count===75&&iface.current_witness_names.length===75);
  check("only_prior_local_name_change",iface.parent_witness_names.slice(0,-1).join(",")===iface.original_parent_witness_names.slice(0,-1).join(",")&&iface.original_parent_witness_names.at(-1)==="htwelve"&&iface.parent_witness_names.at(-1)==="htwelve0");
  check("all_parent_entries_retained_in_order",iface.current_witness_names.slice(0,74).join(",")===iface.parent_witness_names.join(",")&&iface.current_witness_names.at(-1)==="htwelve1");
  const cons=source.match(/  exact ⟨hold,([^⟩]+)⟩\n\n#print axioms/);
  check("full_constructor_exact",!!cons&&("hold,"+cons[1]).replace(/\s/g,"")===iface.current_witness_names.join(","));
  const take=source.match(/  obtain ⟨hold,([^⟩]+)⟩ :=\n    returning_phase10_twelve_one_sixteen_twelve_zero/);
  check("parent_destructure_same_witnesses",!!take&&("hold,"+take[1]).replace(/\s/g,"")===iface.parent_witness_names.join(","));
  check("one_complete_parent_producer_call",(source.match(/\n    returning_phase10_twelve_one_sixteen_twelve_zero\n/g)||[]).length===1);
  const nine=files["support/RootEightThirteenTwelveSixteenNineExclusion.lean"];
  const ni=H.inspectLeanSource(nine);
  for(const api of deps.private_parent_api_bindings)
    check("exact_inherited_private_header:"+api.name,ni.declarations[api.name]?.header===api.header&&api.source_sha256===H.sha256(nine));
  const following=files["support/RootEightThirteenTwelveSixteenFollowingCarry.lean"];
  const macros=[...new Set(source.match(/ffba_sixteen_following_[A-Za-z0-9_]+/g)||[])];
  check("six_inherited_macro_uses",macros.length===6);
  for(const macro of macros)check("existing_term_macro:"+macro,following.includes('macro "'+macro+'" : term =>'));
  check("full_aligned_source_terminal",source.includes("A2++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned H 1 1"));
  check("full_phase14_terminal",source.includes("phase14Prefix U=(11::B)++[16]"));
  check("same_actual_phase14_transport",source.includes("simpa only [hrow14,hrow15] using hmap14"));
  check("bounded_B_from_same_trace",source.includes("rcases h16 with ⟨hB,_,hrow15,_⟩"));
  check("actual_phase14_frame_bound",source.includes("change Accept (leftFrame (tableFrame 14) 0 8 16)"));
  check("phase14_length_boundary",source.includes("have hBlen : 3≤B.length"));
  check("both_source_scalar_cases",source.includes("(hz : z=5 ∨ z=14)"));
  check("empty_residual_exact_terminal",source.includes("have hword : residualImage [] 6 z=[11]"));
  check("residual_actual_reverse_inlet",source.includes("exitCarry A2.reverse ((z+1)/10)"));
  check("same_two_six_residual",source.includes("T=10::8::residualImage A2 6 z"));
  check("actual_P_forward_zero",source.includes("have hPf : exitCarry P 0=1"));
  check("actual_P_nonempty",source.includes("have hPne : P≠[]"));
  check("actual_P_lower",source.includes("have hPlo : 6≤P.headD 0"));
  check("phase12_fourth_correlation",source.includes("V.tail.tail.tail.headD 0=9+exitCarry P.reverse 1"));
  check("phase12_fifth_formula",source.includes("(k+w/10)%10+(w+exitCarry (k::J).reverse 0)%10"));
  check("phase12_small_reverse_zero_bound",source.includes("have hklo : 12≤k")&&source.includes("have hkhi : k≤18"));
  check("phase12_actual_fifth_lower",source.includes("(V.tail.tail.tail.headD 0=9 → 11≤V.tail.tail.tail.tail.headD 0)"));
  check("actual_fourth_suffix_carry_one",source.includes("have hfr : exitCarry (f::H).reverse 0=1"));
  check("aligned_fourth_cases",source.includes("(hj : j=0 ∨ j=1 ∨ j=9)"));
  check("same_B_second_ten",source.includes("have hb1 : b1=10"));
  check("same_B_third_small",source.includes("have hb2 : b2=1 ∨ b2=2 ∨ b2=3"));
  check("same_B_actual_reverse_one_zero",source.includes("have hz : exitCarry (b2::B3).reverse 1=0"));
  check("dependent_cons_witness_reflexive",source.includes("exact ⟨f,H,rfl,hf⟩")&&!source.includes("exact ⟨f,H,hword,hf⟩"));
  check("source_only_outside39",deps.scope.outside_frozen_cohort===39&&deps.native_status==="PENDING");
  check("zero_execution_boundary",Object.values(deps.execution).every(x=>x===0));
  return {schema:"p196-data-only-source-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,check_count:checks.length,checks,execution:{native:0,lean:0,proof:0,intake:0,object_reads:0,numerical_enumerations:0},scope:"Text, source identity, inherited API, and complete witness transport only; this report is not a Lean proof or performance result."};
}
