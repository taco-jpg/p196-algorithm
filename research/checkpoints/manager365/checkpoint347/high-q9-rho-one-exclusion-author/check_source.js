function check(input, manifest) {
  const {H,P}=Function(input.helper)();
  const parserPrefix=input.parser_carrier.slice(0,input.parser_carrier.indexOf("\nfunction "))+"\n";
  const {P:AP,A}=Function(parserPrefix+";return {P,A};")();
  const records=[];
  const put=(id,pass)=>records.push({id,pass:!!pass});
  const eq=(id,a,b)=>put(id,JSON.stringify(a)===JSON.stringify(b));
  const norm=s=>P.scanLean(s).replace(/\s+/g," ").trim();
  const parsed=k=>JSON.parse(input[k]);
  const byPin={};
  for(const item of manifest.inputs) {
    const body=input[item.key];
    put("input."+item.key+".present",typeof body==="string");
    if(typeof body!=="string")continue;
    const actual=H.ident(body);
    for(const field of ["bytes","sha256","git_blob"])eq("input."+item.key+"."+field,actual[field],item.identity[field]);
    byPin[item.identity.git_blob]=body;
  }
  const source=input.source,api=parsed("api"),inverse=parsed("inverse"),supply=parsed("supply"),
    equations=parsed("equations"),topics=parsed("topics");
  eq("api.selected.source",api.selected.source,H.ident(source));
  eq("api.selected.public",api.selected.public_audit,H.ident(input.public));
  eq("api.selected.full",api.selected.full_audit,H.ident(input.full));
  const ownNames=[...P.scanLean(source).matchAll(/^(?:private )?(?:noncomputable )?(?:def|theorem|abbrev|lemma)\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
  eq("source.declaration_names",ownNames,api.own_declarations.map(x=>x.name));
  eq("source.declaration_count",ownNames.length,10);
  for(const d of api.own_declarations) {
    const actual=P.apiDecl(source,d.name,H.ident(source).git_blob);
    for(const field of ["kind","header","binders","type","args","body","declaration","qualified"])
      eq("own."+d.name+"."+field,actual[field],d[field]);
  }
  for(const copy of api.literal_private_copies) {
    const owner=byPin[copy.owner.git_blob];
    put("copy."+copy.name+".owner",typeof owner==="string");
    if(typeof owner!=="string")continue;
    const exact=P.apiDecl(owner,copy.name,copy.owner.git_blob);
    eq("copy."+copy.name+".literal",P.apiDecl(source,copy.name,H.ident(source).git_blob).declaration,exact.declaration);
    eq("copy."+copy.name+".record",copy.declaration,exact.declaration);
    eq("copy."+copy.name+".identity",copy.identity,H.ident(exact.declaration));
  }
  eq("copy.count",api.literal_private_copies.length,7);
  let rebuilt=inverse.source.template;
  for(const copy of inverse.source.copies) {
    eq("inverse."+copy.name+".placeholder_count",rebuilt.split(copy.placeholder).length-1,1);
    rebuilt=rebuilt.replace(copy.placeholder,()=>copy.declaration);
  }
  const adapter=inverse.source.adapter;
  const adapterOwner=byPin[adapter.owner.git_blob];
  const adapterOriginal=P.apiDecl(adapterOwner,"actual_four_inlets_impossible",adapter.owner.git_blob).declaration;
  eq("adapter.owner_original",adapterOriginal,adapter.original);
  eq("adapter.span_count",adapter.spans.length,3);
  let adapted=adapter.original;
  for(const [i,span] of adapter.spans.entries()) {
    eq("adapter.forward."+i+".count",adapted.split(span.before).length-1,1);
    adapted=adapted.replace(span.before,()=>span.after);
  }
  eq("adapter.forward",adapted,adapter.selected);
  eq("adapter.selected_source",adapted,P.apiDecl(source,"actual_earlier_profile_impossible",H.ident(source).git_blob).declaration);
  let reverted=adapted;
  for(const [i,span]of [...adapter.spans].reverse().entries()){
    eq("adapter.reverse."+i+".count",reverted.split(span.after).length-1,1);
    reverted=reverted.replace(span.after,()=>span.before);
  }
  eq("adapter.reverse",reverted,adapter.original);
  eq("adapter.api_record",api.adapted_consumer.identity,H.ident(adapted));
  eq("inverse.adapter.placeholder_count",rebuilt.split(inverse.source.adapter_placeholder).length-1,1);
  rebuilt=rebuilt.replace(inverse.source.adapter_placeholder,()=>adapted);
  eq("inverse.source.forward",rebuilt,source);
  let restored=source;
  for(const copy of inverse.source.copies) {
    eq("inverse."+copy.name+".body_count",restored.split(copy.declaration).length-1,1);
    restored=restored.replace(copy.declaration,()=>copy.placeholder);
  }
  restored=restored.replace(adapted,()=>inverse.source.adapter_placeholder);
  eq("inverse.source.reverse",restored,inverse.source.template);
  eq("inverse.source.identity",inverse.source.selected,H.ident(source));
  const generate=Function("return "+input.generator)();
  const generated=generate({helper:input.helper,parser:parserPrefix,source,
    source_identity:H.ident(source),parent_full:input.parent_full});
  eq("audit.public.regenerated",generated.publicBody,input.public);
  eq("audit.full.regenerated",generated.fullBody,input.full);
  eq("audit.public.counts",generated.public_counts,{assertions:2,arguments:35,complete_body_assertions:1,terminal_exact_rfl_subset:1});
  eq("audit.full.counts",generated.full_counts,{assertions:422,arguments:4085,complete_body_assertions:242,terminal_exact_rfl_subset:236});
  eq("api.public.counts",api.counts.public,generated.public_counts);
  eq("api.full.counts",api.counts.full,generated.full_counts);
  const full=A(input.full,AP),pub=A(input.public,AP),parent=A(input.parent_full,AP);
  eq("audit.parent.count",parent.length,420);
  eq("audit.full.parent_plus_own",full.length,parent.length+pub.length);
  for(let n=0;n<parent.length;n++)for(const field of ["query","block","binders","type","proof","args"])
    eq("audit.parent."+n+"."+field,full[n][field],parent[n][field]);
  for(let n=0;n<pub.length;n++)for(const field of ["query","block","binders","type","proof","args"])
    eq("audit.own."+n+"."+field,full[parent.length+n][field],pub[n][field]);
  const fmap=new Map(full.map(x=>[x.query,x]));
  eq("audit.unique_queries",fmap.size,full.length);
  for(const d of api.supplied_and_used_contracts) {
    const owner=byPin[d.owner];
    put("used."+d.name+".owner",typeof owner==="string");
    if(typeof owner!=="string")continue;
    const actual=P.apiDecl(owner,d.name,d.owner);
    for(const field of ["header","binders","type","body","args"])
      eq("used."+d.name+"."+field,actual[field],d[field]);
    const expected=A(P.publicExample(actual)+"\n\n#print axioms "+actual.qualified,AP)[0];
    const supplied=fmap.get(actual.qualified);
    put("used."+d.name+".audit_present",!!supplied);
    if(supplied)for(const field of ["binders","type","proof"])
      eq("used."+d.name+".audit_"+field,norm(supplied[field]),norm(expected[field]));
  }
  eq("used.count",api.supplied_and_used_contracts.length,50);



  const parentDecl=P.apiDecl(input.parent_source,"high_nine_four_inlets_from_older_history",H.ident(input.parent_source).git_blob);
  const endpoint=P.apiDecl(source,"high_nine_rho_one_from_older_history",H.ident(source).git_blob);
  eq("raw17.binders",endpoint.binders,parentDecl.binders);
  eq("raw17.args",endpoint.args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"]);
  put("raw17.whole_parent_first",endpoint.type.startsWith("("+parentDecl.type+") ∧"));
  eq("raw17.api_parent",api.original17.parent_declaration,parentDecl);
  eq("raw17.api_binders",api.original17.child_binders,endpoint.binders);
  eq("raw17.no_new_premise",api.original17.new_caller_premises,0);
  eq("raw17.no_new_exit",api.original17.new_exit_witness,false);
  eq("raw17.supply",supply.raw17.exact_inputs,endpoint.args);
  const refined=P.apiDecl(source,"HighNineRhoOneExcludedData",H.ident(source).git_blob);
  eq("pointwise.exact_body",norm(refined.body),"HighNineFourInletExcludedData L W P J a r u v q h p g b c e f s count ∧ (u s = 1 → r s = 0 → carry r s ≠ 1)");
  eq("pointwise.args",refined.args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","s","count"]);
  const uv=P.apiDecl(source,"actual_high_ten_previous_uv",H.ident(source).git_blob);
  const contradiction=P.apiDecl(source,"actual_earlier_profile_impossible",H.ident(source).git_blob);
  eq("consumer.exact_args",contradiction.args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","s","old","earlier"]);
  eq("consumer.conclusion",contradiction.type,"False");
  for(const name of ["count","one","zero","rho","bLow","bBack","cLow","cBack","profile","data"])
    put("consumer.no_added_binder."+name,!contradiction.args.includes(name));
  eq("consumer.earliest_record",api.earliest_sufficient_record.consumer_args,contradiction.args);
  eq("consumer.raw_projection",api.earliest_sufficient_record.raw_projection,"data.1.1.1.1.1.2.2 one zero rho");
  for(const field of ["requires_inlet_guards","requires_E_profile","requires_new_count_or_age"])
    eq("consumer."+field,api.earliest_sufficient_record[field],false);
  eq("consumer.common_original_suffix",adapter.original.slice(adapter.original.indexOf(adapter.common_suffix_start)),adapter.original_suffix);
  eq("consumer.common_selected_suffix",adapter.selected.slice(adapter.selected.indexOf(adapter.common_suffix_start)),adapter.selected_suffix);
  eq("consumer.suffix_one_deletion_count",adapter.original_suffix.split(adapter.removed_duplicate_B_destructuring).length-1,1);
  eq("consumer.suffix_exact",adapter.original_suffix.replace(adapter.removed_duplicate_B_destructuring,()=>""),adapter.selected_suffix);
  eq("consumer.api_adapter",api.adapted_consumer.selected,adapter.selected);
  eq("consumer.only_one_B_supplier",(contradiction.body.match(/rcases old\.1\.1\.2\.2\.1 with/g)||[]).length,1);
  const spans=[
    ["parent_call","high_nine_four_inlets_from_older_history L W P J a r u v q h p g b c e f old"],
    ["selected_count_j","retained.2 k positiveK before i highExit count positive bounded walk nine"],
    ["same_earlier","have earlier := data.1.1.1.1.1.2.2 one zero rho"],
    ["same_endpoint_index","(i + 2 * count) old earlier"],
    ["same_b_supplier","rcases old.1.1.2.2.1 with ⟨ab, endB, mapB, bZero, bOne, _b2, _b3, _a3⟩"],
    ["actual_b1_cell","actual_ng_cell L b 1 ab endB (by omega)"],
    ["actual_b1_map","rw [mapB 1 (by omega), bOne] at bAtOne"],
    ["a1_relation","a 1 + 9 * (carry b 1 + carry b (L - 2)) = 18"],
    ["a1_exclusion","have aOneNotEight : a 1 ≠ 8 := by omega"],
    ["actual_index_exclusion","have awayFromOne : s - 2 ≠ 1 := by"],
    ["same_a_now","simpa only [atOne] using aNow"],
    ["new_internal_room","have previousPositive : 0 < s - 3 := by omega"],
    ["generic_Q_previous","folded_carry_transition q W (t - 1) (by omega) aq.2.2.2.1"],
    ["generic_Q_shift","W - 1 - (t - 1) = W - t"],
    ["generic_Q_growing","actual_growing_eq W q t aq endQ positive room"],
    ["generic_Q_entry","rw [mapQ t (by omega), flat.1, qTen, qOut, qBack] at qEmitted"],
    ["generic_Q_modes","have qModes : q (t - 1) = 8 ∨ q (t - 1) = 17 := by"],
    ["actual_U_cell","actual_ng_cell W u (t - 1) au endU"],
    ["actual_V_cell","actual_ng_cell W v (t - 1) av endV"],
    ["whole_TrueUV","have actualUV : TrueUVAt W u v q (t - 1) := by"],
    ["whole_UV_pair","refine ⟨uCell, vCell, ?_⟩"],
    ["exact_inverse","true_uv_eight_seventeen_inverse W u v q (t - 1) actualUV qModes"],
    ["inverse_unfold","unfold EightSeventeenUVAt at inverse"],
    ["actual_inverse_cuts","rw [nextIndex, uOrdinary, vOrdinary, uBack, vBack] at inverse"],
    ["all_inverse_cases","rcases branches with first | second | third"],
    ["same_high_entry","widthQ au av aq endU endV endQ mapU mapV mapQ last"],
    ["same_U_back","(by omega) (by omega) uEarlyBack vEarlyBack"],
    ["same_R_current","actual_ng_cell W r (s - 3) ar endR"],
    ["same_R_ports","r (s - 3) = 8 ∧ carry r (s - 3) = 0 ∧ carry r (W - (s - 3)) = 0"],
    ["same_A_window","actual_a_window L W a r (s - 3) widthA aa endA mapA"],
    ["actual_A_values","aPrevious, aNow, aPreviousBack, aEarlyBack"],
    ["A_shape","a (s - 4) = 6 + 9 * carry a (s - 3)"],
    ["A_reflected_shape","carry a (L - (s - 4)) = carry a (s - 3)"],
    ["actual_B0_cell","actual_ng_cell L b 0 ab endB"],
    ["actual_B0_output","rw [mapB 0 (by omega), bZero] at bStart"],
    ["actual_begin_B","have beginB : carry b 0 = 0 := rfl"],
    ["actual_A0_interval","have aZero : 10 ≤ a 0 ∧ a 0 ≤ 11 := by"],
    ["positive_s4","have earlierPositive : 0 < s - 4 := by"],
    ["prior_A_growing","actual_growing_cell L a (s - 4) aa endA earlierPositive"],
    ["prior_A_actual_map","rw [beforeNext, mapA (s - 4) (by omega), aShape.1, aShape.2.1] at aEarlier"],
    ["prior_A_quotient","folded_carry_transition a L (s - 4 - 1) (by omega) aa.2.2.2.1"],
    ["prior_A_reflection","L - 1 - (s - 4 - 1) = L - (s - 4)"],
    ["prior_A_floor","10 * carry a (L - (s - 4 - 1)) ≤ a (s - 4 - 1) + carry a (s - 3)"],
    ["same_R_lower","have rLower : 5 ≤ r (s - 4) := by"],
    ["prior_U_quotient","folded_carry_transition u W (s - 4) (by omega) au.2.2.2.1"],
    ["actual_U_zero","rw [beforeNext, uPorts.2.1] at uPrior"],
    ["prior_R_cell","actual_ng_cell W r (s - 4) ar endR"],
    ["prior_R_shared_cuts","rw [beforeNext, mapR (s - 4) (by omega), rPorts.2.1, rPorts.2.2] at rPrior"],
    ["same_R_upper","have rUpper : r (s - 4) ≤ 4 := by"]
  ];
  for(const [id,span]of spans)put("source."+id,norm(source).includes(norm(span)));
  const ordered=(id,body,left,right)=>put("ordering."+id,body.indexOf(left)>=0&&body.indexOf(left)<body.indexOf(right));
  ordered("B_supplier_before_B1",contradiction.body,"rcases old.1.1.2.2.1","have bAtOne");
  ordered("B1_relation_before_index",contradiction.body,"have aOneRelation","have awayFromOne");
  ordered("A1_exclusion_before_room",contradiction.body,"have aOneNotEight","have previousPositive");
  ordered("actual_entry_room_before_Q",uv.body,"have nextIndex","have qPrevious");
  ordered("UV_cells_before_inverse",uv.body,"have actualUV","have inverse");
  ordered("inverse_unfold_before_rw",uv.body,"unfold EightSeventeenUVAt","rw [nextIndex, uOrdinary");
  ordered("positive_s3_before_prior_Q",contradiction.body,"have previousPositive","have uPorts");
  ordered("positive_s3_before_A_window",contradiction.body,"have previousPositive","have actualA");
  ordered("A0_before_positive_s4",contradiction.body,"have aZero","have earlierPositive");
  ordered("positive_s4_before_A_map",contradiction.body,"have earlierPositive","have aEarlier");
  ordered("positive_s4_before_prior_quotient",contradiction.body,"have earlierPositive","have aPrior");
  ordered("same_lower_before_upper",contradiction.body,"have rLower","have rUpper");
  eq("public_inverse.calls",(P.scanLean(uv.body).match(/\btrue_uv_eight_seventeen_inverse\b/g)||[]).length,1);
  eq("scope.no_new_walk_call",(P.scanLean(contradiction.body).match(/\bwalk\s+/g)||[]).length,0);
  eq("source.imports",[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighNineFourInletExclusion"]);
  const ns="Direct196Nongrowth.TwoEntryDirectFlatHighNineRhoOneExclusion";
  for(const key of ["public","full"]) {
    const body=input[key],ownOpen=body.lastIndexOf("open "+ns);
    put("audit."+key+".own_open",ownOpen>=0&&body.indexOf("example",ownOpen)>ownOpen);
    for(const [i,line]of (body.match(/^open .+$/gm)||[]).entries())
      put("audit."+key+".open."+i,/^open [A-Za-z0-9_.]+(?: [A-Za-z0-9_.]+)*(?: \([A-Za-z0-9_.]+(?: [A-Za-z0-9_.]+)*\))?$/.test(line));
  }
  eq("source.queries",[...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),
    ["HighNineRhoOneExcludedData","high_nine_rho_one_from_older_history"]);
  for(const bad of [/\bsorry\b/,/\badmit\b/,/\bby_contra\b/,/^axiom /m,/^import Mathlib/m,/\bnative_decide\b/,/\bunsafe\b/,/\bpartial\b/])
    put("source.forbidden."+bad.toString(),!bad.test(P.scanLean(source)));
  put("source.autoImplicit",source.includes("set_option autoImplicit false"));
  put("source.async",source.includes("set_option Elab.async false"));
  eq("source_supply.no_new_room",api.source_supply.new_room_premise,false);
  eq("supply.no_new_room",supply.positivity.new_caller_premise,false);
  eq("supply.no_fixed_s",supply.positivity.fixed_s,false);
  eq("supply.removed_guards",supply.removed_guards,["ordinaryB(s-2)=0","reflectedB(s-2)=0","ordinaryC(s-2)=0","reflectedC(s-2)=0"]);

  const incoming=P.apiDecl(input.incoming_source,"EightAcceptedIncoming",H.ident(input.incoming_source).git_blob);
  for(const field of ["Admissible L b","carry b L = 0","∀ i, i < L → nextColumns b L i = a i","b 0 = 5","b 1 = 9"])
    put("supplier.B."+field,norm(incoming.body).includes(field));
  const entry=P.apiDecl(input.entry_source,"EightEntrySystem",H.ident(input.entry_source).git_blob);
  put("supplier.original_room",norm(entry.body).startsWith("8 < L"));
  const earlier=P.apiDecl(input.joint_source,"HighNineRhoOneEarlierData",H.ident(input.joint_source).git_blob);
  for(const field of ["3 ≤ s","s + 1 < J","a (s - 2) = 8"])
    put("supplier.earlier."+field,norm(earlier.body).includes(field));
  eq("symbolic.B1.source",equations.cell_at_one.source,9);
  eq("symbolic.B1.variables",equations.cell_at_one.vector_variables,["constant","a1","l","d"]);
  eq("symbolic.B1.vector",equations.cell_at_one.equation_vector,[-18,1,9,9]);
  eq("symbolic.B1.elimination",[0,1,10,10].map((x,i)=>x-([18,0,1,1][i])),equations.cell_at_one.equation_vector);
  eq("symbolic.B1.excluded_value",equations.cell_at_one.excluded_output,8);
  put("symbolic.B1.nondivisible",((18-equations.cell_at_one.excluded_output)%9)!==0);
  eq("symbolic.shared_consumer",equations.retained_chain.consumer,"actual_four_inlets_impossible");
  eq("symbolic.shared_owner",equations.retained_chain.owner,H.ident(input.parent_source));
  put("contribution.Root",typeof api.contributions.Root==="string"&&api.contributions.Root.includes("B1=9"));
  put("contribution.argument",input.argument.includes("Root proposed"));
  put("contribution.source",source.includes("Root proposed using the original B1=9 cell"));
  const parentComplete=parsed("parent_complete"),parentReceipt=parsed("parent_receipt");
  eq("parent.selected.source",parentComplete.selected.source,H.ident(input.parent_source));
  eq("parent.selected.full",parentComplete.selected.full_audit,H.ident(input.parent_full));
  eq("parent.receipt.complete",parentReceipt.complete,H.ident(input.parent_complete));
  for(const record of parentComplete.records)for(const field of ["bytes","sha256","git_blob"])
    eq("parent.member."+record.path+"."+field,H.ident(record.body)[field],record.identity[field]);
  const countPeer=parsed("count_peer_decision"),entryPeer=parsed("entry_peer_decision"),
    priorPeer=parsed("prior_peer_complete"),priorReceipt=parsed("prior_peer_receipt");
  eq("prior_count_peer.source",countPeer.selected.source,H.ident(input.count_source));
  eq("prior_entry_peer.source",entryPeer.selected.source,H.ident(input.reflected_one_source));
  eq("prior_entry_peer.parent",entryPeer.parent_independent_decision,H.ident(input.count_peer_decision));
  eq("prior_peer.count_decision",priorPeer.decisions.c356,H.ident(input.count_peer_decision));
  eq("prior_peer.entry_decision",priorPeer.decisions.reflected_one,H.ident(input.entry_peer_decision));
  eq("prior_peer.receipt",priorReceipt.complete,H.ident(input.prior_peer_complete));
  for(const record of priorPeer.records)for(const field of ["bytes","sha256","git_blob"])
    eq("prior_peer.member."+record.path+"."+field,H.ident(record.body)[field],record.identity[field]);
  for(const [key,value]of Object.entries({count:countPeer,entry:entryPeer}))
    put("prior_peer."+key+".scope",value.status.endsWith("SOURCE_API_SCOPE_ONLY_UNCOMPILED")&&value.execution.native===false);
  eq("scope.native",api.native,false);
  eq("scope.actual196_exclusion",api.scope.actual196_exclusion,false);
  eq("scope.raw_PostReturn",api.scope.raw_FirstGReturn_PostReturn,false);
  eq("scope.fresh_exit",supply.raw17.fresh_exit,false);
  eq("scope.fresh_row",supply.raw17.fresh_row,false);
  eq("topics.count",topics.count,topics.topics.length);
  eq("topics.expected",topics.count,34);
  put("scope.independent_pending",api.independent_review.startsWith("PENDING"));
  const passed=records.filter(x=>x.pass).length;
  return {schema:"p196.replayable_source_data_report.v1",status:passed===records.length?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"CHANGES_REQUESTED_SOURCE_DATA",
    selected_source:H.ident(source),total:records.length,passed,failed:records.length-passed,records,mathematical_topics:topics.count,
    execution:{lean:false,native:false,host:false,provider:false,ref:false,scalar_enumeration:false},
    qualification:"Text/API/identity and fixed symbolic equation checks do not assert Lean elaboration, independent mathematical approval or native acceptance."};
}
