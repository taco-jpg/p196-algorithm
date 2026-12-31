return function runCoverage(B,M,C) {
  const H=Function(B.HASH)(), Z=JSON.parse(B.HELPERS);
  const E=Function(Z.E+";return {apiDecl,binderArgs};")();
  const R=Function(Z.R+";return {maskLeanPreservingLength,topBoundary};")();
  const P=Function(B.PARSER)();
  const results=[];
  const add=(id,ok,detail)=>results.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});
  const equal=(id,a,b)=>add(id,JSON.stringify(a)===JSON.stringify(b));
  const norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g,"");
  const sourceDecl=(role,name)=>E.apiDecl(B[role],name,H.ident(B[role]).git_blob);
  for(const row of M.inputs){
    const actual=H.ident(B[row.role]);
    for(const key of ["git_blob","bytes","sha256"])equal("input."+row.role+"."+key,actual[key],row[key]);
  }
  const carrier=JSON.parse(B.SHARED_COMPLETE),receipt=JSON.parse(B.SHARED_RECEIPT);
  const members=Object.fromEntries(carrier.records.map(r=>[r.path,r.body]));
  equal("carrier.member_count",carrier.records.length,11);
  for(const row of carrier.records){
    const actual=H.ident(row.body);
    for(const key of ["git_blob","bytes","sha256"])equal("carrier."+row.path+"."+key,actual[key],row.identity[key]);
  }
  equal("carrier.selected_source",carrier.selected.source,H.ident(B.SHARED_SOURCE));
  equal("carrier.source_body",members["SOURCE.lean"],B.SHARED_SOURCE);
  equal("receipt.complete",receipt.complete,H.ident(B.SHARED_COMPLETE));
  equal("receipt.no_native",receipt.executed_native,false);
  equal("source.status",carrier.status,"SOURCE_ONLY_UNCOMPILED");
  equal("source.lean_false",carrier.execution.lean,false);
  equal("source.native_false",carrier.execution.native,false);
  equal("source.no_new_admissions",carrier.execution.new_admissions,0);
  equal("source.pending_at_author_seal",carrier.independent_review.status,"ACTIVE");
  add("source.explicit_uncompiled_header",B.SHARED_SOURCE.includes("SOURCE_ONLY_UNCOMPILED."));
  for(const stored of C.declarations){
    const actual=sourceDecl(stored.role,stored.name);
    for(const key of ["qualified","owner","header","binders","type","args","arity","body","declaration","offset"])
      equal("contract."+stored.role+"."+stored.name+"."+key,actual[key],stored[key]);
  }
  const root=JSON.parse(B.ROOT_REDUCTION);
  const roleByOwner=Object.fromEntries(M.inputs.map(r=>[r.git_blob,r.role]));
  for(const [key,d] of Object.entries(root.formal_inputs)){
    const actual=sourceDecl(roleByOwner[d.owner],d.name);
    for(const field of ["qualified","owner","header","type","body","args"])
      equal("root_span."+key+"."+field,actual[field],d[field]);
  }
  const API=JSON.parse(members["API.json"]);
  const publicBlocks=P.blocks(members["PUBLIC_FULL_5_45_3.lean"]);
  const fullBlocks=P.blocks(members["FULL_354_2925_191.lean"]);
  equal("public.assertions",publicBlocks.length,5);
  equal("public.arguments",publicBlocks.reduce((a,b)=>a+b.args.length,0),45);
  equal("full.assertions",fullBlocks.length,354);
  equal("full.arguments",fullBlocks.reduce((a,b)=>a+b.args.length,0),2925);
  for(const d of API.own){
    const actual=sourceDecl("SHARED_SOURCE",d.name);
    equal("api.own."+d.name+".header",actual.header,d.header);
    equal("api.own."+d.name+".body",actual.body,d.body);
    for(const [scope,blocks,audit] of [["public",publicBlocks,members["PUBLIC_FULL_5_45_3.lean"]],["full",fullBlocks,members["FULL_354_2925_191.lean"]]]){
      const selected=blocks.filter(b=>b.query===actual.qualified);
      equal(scope+"."+d.name+".unique",selected.length,1);
      if(selected.length!==1)continue;
      const b=selected[0];
      equal(scope+"."+d.name+".binders",norm(b.binders),norm(actual.binders));
      equal(scope+"."+d.name+".args",b.args,actual.args);
      const expected=actual.kind==="def"?
        actual.qualified+" "+actual.args.join(" ")+" ↔ ("+actual.body+")":actual.type;
      equal(scope+"."+d.name+".full_type_body",norm(b.type),norm(expected));
      add(scope+"."+d.name+".axiom_request",audit.includes("#print axioms "+actual.qualified));
    }
  }
  for(const b of C.authenticated_imported_assertions){
    const selected=fullBlocks.filter(x=>x.query===b.query);
    equal("imported."+b.query+".unique",selected.length,1);
    if(selected.length===1)equal("imported."+b.query+".literal_block",selected[0].block,b.block);
    add("imported."+b.query+".axiom_request",members["FULL_354_2925_191.lean"].includes("#print axioms "+b.query));
  }
  for(const name of ["EightEntrySystem","EightEntryPorts","EightFirstExitData"]){
    const selected=sourceDecl("CURRENT_SYSTEM",name),historic=API.used.find(d=>d.name===name);
    equal("selected_owner."+name,selected.owner,"32e190756b755826b57422246af4c528bd66edca");
    equal("historical_owner."+name,historic.owner,"d69310daf476c952e87fba3d1a15b2b35293538a");
    equal("owner_interface_equal."+name+".header",selected.header,historic.header);
    equal("owner_interface_equal."+name+".body",selected.body,historic.body);
  }
  const outer=sourceDecl("OLD_OUTER_SOURCE","supply_same_outer_history");
  const helper=sourceDecl("SHARED_SOURCE","supply_same_outer_history");
  equal("existing_generic_helper_literal",helper.declaration,outer.declaration);
  const retain=sourceDecl("SHARED_SOURCE","retain_same_ten_eight_remaining_upstream");
  const phase=sourceDecl("SHARED_SOURCE","TenEightRemainingUpstreamAt");
  const actual=sourceDecl("SHARED_SOURCE","ActualTenEightRemainingUpstreamHistory");
  const enrich=sourceDecl("SHARED_SOURCE","enrich_same_ten_eight_remaining_upstream");
  const oldEnrich=sourceDecl("OLD_OUTER_SOURCE","enrich_same_ten_eight_seven_outer");
  const remaining=sourceDecl("SHARED_SOURCE","EightRemainingUpstreamData");
  const parent=API.used.find(d=>d.name==="retain_same_ten_eight_excluded_exit_join");
  equal("original_nine.literal_binders",retain.binders,parent.binders);
  equal("original_nine.literal_order",retain.args,["t","P","d","p","g","ht","old","fourth","start"]);
  add("original_nine.late_age",retain.header.includes("(ht : 110 ≤ t)"));
  add("original_nine.old_retained_first",norm(actual.body).startsWith(norm("ActualTenEightExcludedExitJoinHistory t P d p g ∧")));
  add("pointwise.old_retained_first",norm(phase.body).startsWith(norm("TenEightExcludedExitJoinAt t W P w d p g ∧")));
  equal("original_nine.parent_call_once",(retain.body.match(/\bretain_same_ten_eight_excluded_exit_join\b/g)||[]).length,1);
  add("original_nine.same_w_enrich",retain.body.includes("enrich_same_ten_eight_remaining_upstream t W P w d p g (oldJoinEnrich q10)"));
  add("original_nine.q3_gate",retain.body.includes("have enrich (q10 : columnSum w W 3 = 10)"));
  const remStart=enrich.body.indexOf("have remaining :"),remEnd=enrich.body.indexOf("intro q48",remStart);
  const remHeader=enrich.body.slice(remStart,remEnd);
  add("remaining.only_q4_case_guard",norm(remHeader).includes(norm("have remaining : columnSum w W 4 = 8 → ∃ e I f J n,"))&&!remHeader.includes("columnSum u U 5 ="));
  add("remaining.actual_outer_first",remHeader.includes("EightSevenOuterActualSupply t L H I J n c e f"));
  add("remaining.all_same_rows",norm(remHeader).includes(norm("EightRemainingUpstreamData L W P J (columnSum a L) (columnSum r M) (columnSum u U) (columnSum v V) (columnSum w W) (columnSum d P) p g (columnSum b K) (columnSum c H) (columnSum e I) (columnSum f J)")));
  add("system.from_same_eight",enrich.body.includes("have system := (eight q48).1"));
  add("first_exit.from_same_eight",enrich.body.includes("have firstExit := (eight q48).2.2"));
  add("incoming_B.from_same_accepted",enrich.body.includes("have incoming := (accepted q48).1"));
  add("zero_join.same_joined",enrich.body.includes("simpa only [ql5] using joined"));
  add("zero_join.ql5_from_entry_ports",enrich.body.includes("_h0, _h1, _h2, _h3, _h4, _p3, _p4, _g4, _q4, low, _rest")&&enrich.body.includes("exact low"));
  add("room.derived",enrich.body.includes("have room : 8 < L := system.1"));
  add("C.same_existing_step",enrich.body.includes("same_c_incoming t L K H b c beforeB.2.1 beforeC"));
  add("EF.same_existing_step",enrich.body.includes("supply_same_outer_history t L K H b c room beforeB.2.1 beforeC"));
  equal("EF.supplier_call_once",(enrich.body.match(/\bsupply_same_outer_history\b/g)||[]).length,1);
  const u17call="seventeen_older_from_original_supplied L W P J (columnSum a L) (columnSum r M) (columnSum u U) (columnSum v V) (columnSum w W) (columnSum d P) p g (columnSum b K) (columnSum c H) (columnSum e I) (columnSum f J) system zeroJoin incoming firstExit u17 incomingC physical";
  add("u17.exact_ordered_supplier_call",norm(enrich.body).includes(norm(u17call)));
  equal("u17.supplier_call_once",(enrich.body.match(/\bseventeen_older_from_original_supplied\b/g)||[]).length,1);
  add("u17.guard_retained",enrich.body.includes("have seventeenData : columnSum u U 5 = 17 →")&&enrich.body.includes("intro u17"));
  add("u17.same_supplied_outer",norm(remaining.body).includes(norm("(u 5 = 17 → EightSeventeenOlderData L W P J a r u v q h p g b c e f)")));
  add("u15.retained",remaining.body.includes("(u 5 = 15 →"));
  add("u18.retained",remaining.body.includes("(u 5 = 18 →"));
  add("old_outer.strict_four_guards",norm(oldEnrich.body).includes(norm("have outerResult : columnSum w W 4 = 8 → columnSum u U 5 = 15 → columnSum w W 6 = 8 → columnSum w W 7 = 7 →")));
  add("old_outer.not_u17_generalization",oldEnrich.body.includes("intro q8 u15 q68 q77"));
  add("same_C.canonical_clock",helper.body.includes("Canonical (orbit 196 (t - 11)) c H"));
  add("same_E.canonical_clock",helper.body.includes("Canonical (orbit 196 (t - 12)) e I"));
  add("same_F.canonical_clock",helper.body.includes("Canonical (orbit 196 (t - 13)) f J"));
  add("clock.normalization_exact",helper.body.includes("simpa only [Nat.sub_sub] using hc")&&helper.body.includes("simpa only [Nat.sub_sub] using he")&&helper.body.includes("simpa only [Nat.sub_sub] using hf"));
  add("actual_supplier.same_C",norm(helper.body).includes(norm("actual_two_fourteen_incoming_history (t - 11) H c (by omega) canonicalC prefixC")));
  equal("actual_supplier.one_call",(helper.body.match(/\bactual_two_fourteen_incoming_history\b/g)||[]).length,1);
  add("actual_supplier.room_only_from_system",helper.header.includes("(room : 8 < L)")&&helper.header.includes("(hKL : K = L)"));
  const h548=sourceDecl("OUTER_OWNER","actual_two_fourteen_incoming_history");
  equal("actual_supplier.six_args",h548.args,["t","L","d","hL","hd","hp"]);
  add("actual_supplier.no_caller_u_phase",!/\bu\b|\bseventeen\b/.test(h548.header));
  const supply=sourceDecl("OLD_OUTER_SOURCE","EightSevenOuterActualSupply");
  for(const [name,fragment] of [
    ["H_L","H = L"],["I_H","I = H"],["J_I","J + 1 = I"],["J_room","7 ≤ J"],
    ["E_end_zero","carry (columnSum e I) I = 0"],["F_end_one","carry (columnSum f J) J = 1"],
    ["true_center","(J = 7 → n = 1)"],["E_prefix","wordPrefix (columnSum e I) 4 = [1,7,5,18]"],
    ["F_prefix","wordPrefix (columnSum f J) 4 = [10,15,9,8]"]])
    add("supplied."+name,norm(supply.body).includes(norm(fragment)));
  for(const [name,fragment] of [
    ["actual_age","101 ≤ t - 9"],
    ["same_B","SameNongrowingFourStep (t - 9) L a b K [10,18,9,12] [5,9,4,16]"],
    ["same_C","SameNongrowingFourStep ((t - 9) - 1) K b c H [5,9,4,16] [2,14,11,17]"],
    ["widths","W = V ∧ V = U"],
    ["A_canonical","Canonical (orbit 196 (t - 9)) a L"]])
    add("pointwise."+name,norm(phase.body).includes(norm(fragment)));
  for(const q3 of [1,6,15,18])add("actual.retains_q3_"+q3,actual.body.includes("columnSum w W 3 = "+q3));
  equal("reduction.remaining_condition_count",root.dependency_reduction.independent_condition_count,6);
  equal("defining_GrowingTenJoin_source_gap_explicit",C.growing_join_owner_qualification.defining_source_pin,"NOT_RECOVERED_IN_THIS_BOUNDED_INPUT_SET");
  const failed=results.filter(r=>!r.pass);
  return {schema:"p196.agent295.u17_actual_coverage.checks.v1",scope:"SOURCE_DATA_ONLY_NO_LEAN_EXECUTION",passed:results.length-failed.length,total:results.length,failed,checks:results};
};
