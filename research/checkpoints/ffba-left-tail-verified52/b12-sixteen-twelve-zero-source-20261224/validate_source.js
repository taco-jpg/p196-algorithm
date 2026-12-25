function validate(packet,H) {
 const checks=[]; function check(name,condition,detail){checks.push({name,pass:!!condition,...(detail===undefined?{}:{detail})});}
 const src=packet["RootEightThirteenTwelveSixteenTwelveZero.lean"];
 const deps=JSON.parse(packet["dependency_bindings.json"]);
 const iface=JSON.parse(packet["complete_headers.json"]);
 const core=JSON.parse(packet[deps.accepted_api_boundary.path]);
 const inspect=H.inspectLeanSource(src);
 const parent=packet["support/RootEightThirteenTwelveSixteenFollowingCarry.lean"];
 const pins=deps.direct_imports[0];
 check("source_sha256",H.sha256(src)==="887a698198f188dc34aac176180ddbd8060f259c9c345198e6648e5f46eb53af");
 check("source_utf8_bytes",H.utf8(src).length===25642);
 check("one_direct_import",JSON.stringify(inspect.imports)===JSON.stringify([pins.module]));
 check("two_audits",inspect.audits.length===2);
 check("eight_declarations",Object.keys(inspect.declarations).length===8);
 check("six_private_declarations",Object.values(inspect.declarations).filter(x=>x.header.startsWith("private theorem ")).length===6);
 check("source_names_are_current",inspect.audits.every(x=>x.includes("TwelveZero")||x.includes("sixteen_twelve_zero")));
 check("parent_source_hash",H.sha256(parent)===pins.source_sha256);
 check("parent_source_bytes",H.utf8(parent).length===pins.utf8_bytes);
 const parentPrefix=iface.parent_header.replace("returning_phase10_twelve_one_sixteen_following_carry","returning_phase10_twelve_one_sixteen_twelve_zero").slice(0,-3);
 check("full_parent_header_literal_prefix",iface.current_header.startsWith(parentPrefix+" ∧\n          "));
 check("exact_appended_conditional",iface.current_header===parentPrefix+" ∧\n          "+iface.append_only_conditional+" :=");
 check("parent_73_entries",iface.parent_witness_names.length===73);
 check("current_74_entries",iface.current_witness_names.length===74);
 check("all_73_original_entries_unchanged",JSON.stringify(iface.current_witness_names.slice(0,73))===JSON.stringify(iface.parent_witness_names));
 check("same_witness_constructor",src.includes("exact ⟨"+iface.current_witness_names.join(",")+"⟩"));
 check("same_parent_supplier_once",(src.match(/:=\s*\n\s*returning_phase10_twelve_one_sixteen_following_carry/g)||[]).length===1);
 check("accepted509_context",core.pairs.length===509&&H.sha256(packet[deps.accepted_api_boundary.path])===deps.accepted_api_boundary.sha256);
 check("fifteen_existing_accepted_API_tuples",deps.exact_accepted_api_tuples.length===15);
 for(const row of deps.exact_accepted_api_tuples) {
   const actual=core.pairs.find(x=>x.module===row.module);
   check("accepted_tuple:"+row.module,actual&&actual.source_sha256===row.source_sha256&&actual.object_sha256===row.object_sha256&&JSON.stringify(actual.imports)===JSON.stringify(row.imports));
 }
 for(const row of deps.source_snapshots) {
   const t=packet[row.path];
   check("support_hash:"+row.path,typeof t==="string"&&H.sha256(t)===row.sha256&&H.utf8(t).length===row.utf8_bytes);
 }
 for(const row of deps.adopted_reviews) {
   const t=packet[row.path];
   check("review_hash:"+row.path,typeof t==="string"&&H.sha256(t)===row.sha256&&H.utf8(t).length===row.utf8_bytes);
 }
 const inherited=H.inspectLeanSource(packet["support/RootEightThirteenTwelveSixteenNineExclusion.lean"]);
 for(const row of deps.private_parent_api_bindings) {
   check("private_API_header:"+row.name,inherited.declarations[row.name]?.header===row.header);
   const short=row.name.split(".").at(-1);
   check("inherited_macro:"+short,parent.includes('macro "ffba_sixteen_following_'+short+'" : term =>')&&src.includes("ffba_sixteen_following_"+short));
 }
 for(const [name,row] of Object.entries(inspect.declarations)) check("complete_header:"+name,iface.all_headers[name]===row.header);
 const required=[
  ["accounting_namespace","open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge"],
  ["unchanged_heartbeat_limit","set_option maxHeartbeats 4000000"],
  ["unchanged_recursion_limit","set_option maxRecDepth 10000"],
  ["full_phase14_terminal","(hmap : phase14Prefix U=(11::B)++[16])"],
  ["actual_B_reverse_inlet","(hBout : exitCarry B.tail.tail.reverse 1=1)"],
  ["short_B_length_boundary","have hBlen : 3≤B.length := by omega"],
  ["actual_fourth_source_carry","let j := 2*f+exitCarry H.reverse 0"],
  ["complete_aligned_source_tail","A2++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned H 1 1"],
  ["actual_D_next_reverse_inlet","(hrr : exitCarry D.tail.tail.reverse 1=0)"],
  ["true_terminal_z","(hz : z=5 ∨ z=14)"],
  ["singleton_terminal_image","have hTsingle : T=[10,7] := by"],
  ["singleton_forward_port","simpa only [hTsingle,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hTf"],
  ["full_residual_tail","T=10::7::residualImage A2 5 z := by"],
  ["true_residual_reverse_inlet","exitCarry A2.reverse ((z+1)/10)≤1"],
  ["actual_phase12_fourth_correlation","V.tail.tail.tail.headD 0=7+exitCarry P.reverse 1"],
  ["same_Q14_Accept","(Q 14++[8,8]) (Q 15++[16,16]) at h14"],
  ["ten_field_original_trace","⟨hrow13,hrow14,hB12,htrace15,hlater,hearly,hthird,hhead2,hsecond4,hrest⟩"],
  ["dependent_cons_reflexive_witness","exact ⟨f,H,rfl,hf⟩"],
  ["same_original_B_state","_ _ _ _ _ _ hlater.2.2.2.1 hB9"],
  ["same_Q_tail_four_outlet","exitCarry (Q 13).tail.tail.tail.tail.reverse 0=1"],
  ["same_B_third_outlet","exitCarry B.tail.tail.tail.reverse 1=1"],
  ["main_uses_forward_port","hports.2 hTi8 hTf hlate10.2.1 rfl h13 hlate10.2.2"]
 ];
 for(const [n,t] of required) check(n,src.includes(t));
 check("no_admitted_proofs",!/(^|\s)(sorry|admit|axiom|unsafe)(\s|$)/m.test(src));
 check("no_execution_tactics",!/(native_decide|run_tac|evalTactic|by_contra)/.test(src));
 check("no_simp_procedure_in_rw",!/^\s*(rw|rewrite)\s*\[[^\]\n]*Nat\.reduce/m.test(src));
 check("no_unknown_reduceEq",!src.includes("Nat.reduceEq"));
 check("all_packet_values_are_text",Object.values(packet).every(x=>typeof x==="string"));
 check("outside38_scope",deps.scope.outside_frozen_cohort===38);
 check("zero_execution_counters",Object.values(deps.execution).every(x=>x===0));
 return {schema:"p196-author-cloud-text-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,check_count:checks.length,passed:checks.filter(x=>x.pass).length,execution:{native:0,lean:0,proof:0,intake:0,object_reads:0,numerical_enumerations:0},limitation:"Text/hash/interface validation only. This is not Lean compilation or independent mathematical review."};
}
