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
  eq("source.declaration_count",ownNames.length,13);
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
  eq("copy.count",api.literal_private_copies.length,6);
  let rebuilt=inverse.source.template;
  for(const copy of inverse.source.copies) {
    eq("inverse."+copy.name+".placeholder_count",rebuilt.split(copy.placeholder).length-1,1);
    rebuilt=rebuilt.replace(copy.placeholder,()=>copy.declaration);
  }
  const adapter=inverse.source.adapter;
  const adapterOwner=byPin[adapter.owner.git_blob];
  const adapterOriginal=P.apiDecl(adapterOwner,"crossed_e_inlet_outputs",adapter.owner.git_blob).declaration;
  eq("adapter.owner_original",adapterOriginal,adapter.original);
  eq("adapter.span_count",adapter.spans.length,6);
  let adapted=adapter.original;
  for(const [i,span] of adapter.spans.entries()) {
    eq("adapter.forward."+i+".count",adapted.split(span.before).length-1,1);
    adapted=adapted.replace(span.before,()=>span.after);
  }
  eq("adapter.forward",adapted,adapter.selected);
  eq("adapter.selected_source",adapted,P.apiDecl(source,"both_e_one_inlet_outputs",H.ident(source).git_blob).declaration);
  let reverted=adapted;
  for(const [i,span]of [...adapter.spans].reverse().entries()){
    eq("adapter.reverse."+i+".count",reverted.split(span.after).length-1,1);
    reverted=reverted.replace(span.after,()=>span.before);
  }
  eq("adapter.reverse",reverted,adapter.original);
  eq("adapter.api_record",api.adapted_e_helper.identity,H.ident(adapted));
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
  eq("audit.public.counts",generated.public_counts,{assertions:3,arguments:40,complete_body_assertions:2,terminal_exact_rfl_subset:2});
  eq("audit.full.counts",generated.full_counts,{assertions:420,arguments:4050,complete_body_assertions:241,terminal_exact_rfl_subset:235});
  eq("api.public.counts",api.counts.public,generated.public_counts);
  eq("api.full.counts",api.counts.full,generated.full_counts);
  const full=A(input.full,AP),pub=A(input.public,AP),parent=A(input.parent_full,AP);
  eq("audit.parent.count",parent.length,417);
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
  eq("used.count",api.supplied_and_used_contracts.length,47);


  const parentDecl=P.apiDecl(input.parent_source,"high_nine_reflected_one_from_older_history",H.ident(input.parent_source).git_blob);
  const endpoint=P.apiDecl(source,"high_nine_four_inlets_from_older_history",H.ident(source).git_blob);
  eq("raw17.binders",endpoint.binders,parentDecl.binders);
  eq("raw17.args",endpoint.args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"]);
  put("raw17.whole_parent_first",endpoint.type.startsWith("("+parentDecl.type+") ∧"));
  eq("raw17.api_parent",api.original17.parent_declaration,parentDecl);
  eq("raw17.no_new_premise",api.original17.new_caller_premises,0);
  eq("raw17.no_new_exit",api.original17.new_exit_witness,false);
  eq("raw17.supply",supply.raw17.exact_inputs,endpoint.args);
  const refined=P.apiDecl(source,"HighNineFourInletExcludedData",H.ident(source).git_blob);
  const profile=P.apiDecl(source,"HighNineBothEInletData",H.ident(source).git_blob);
  put("pointwise.parent_first",refined.body.startsWith("HighNineReflectedOneData L W P J a r u v q h p g b c e f s count ∧"));
  const guard="u s = 1 → r s = 0 → carry r s = 1 → carry b (s - 2) = 0 → carry b (L - (s - 2)) = 0 → carry c (s - 2) = 0 → carry c (L - (s - 2)) = 0 →";
  put("guard.profile_antecedents",norm(refined.body).includes(guard));
  put("guard.exact_negative_conjunction",norm(refined.body).endsWith("¬ (carry b (s - 2) = 0 ∧ carry b (L - (s - 2)) = 0 ∧ carry c (s - 2) = 0 ∧ carry c (L - (s - 2)) = 0))"));
  eq("profile.args",profile.args,["L","J","a","e","s"]);
  const fields=["carry a (s - 2) ≤ 1","0 < s - 3","s + 1 < J","e (s - 3) = 9 + carry a (s - 2)","e (s - 2) = 10","e (s - 1) = 10",
    "carry e (s - 3) = 1","carry e (L - (s - 3)) = 1","carry e (s - 2) = 1","carry e (L - (s - 2)) = 1",
    "carry e (s - 1) = 1","carry e (L - (s - 1)) = 1","carry e s = 1","carry e (L - s) = 1"];
  for(const [i,field]of fields.entries())put("profile.field."+i,norm(profile.body).includes(field));
  eq("profile.conjunction_count",profile.body.split("∧").length,fields.length);
  const eProof=P.apiDecl(source,"actual_both_e_profile",H.ident(source).git_blob);
  const uv=P.apiDecl(source,"actual_high_ten_previous_uv",H.ident(source).git_blob);
  const contradiction=P.apiDecl(source,"actual_four_inlets_impossible",H.ident(source).git_blob);
  const spans=[
    ["parent_call","high_nine_reflected_one_from_older_history L W P J a r u v q h p g b c e f old"],
    ["selected_count_j","retained.2 k positiveK before i highExit count positive bounded walk nine"],
    ["same_endpoint_index","(i + 2 * count) count old data one zero rho bLow bBack cLow cBack"],
    ["same_dominance","have dominance := data.1.1"],
    ["same_entrance","dominance.1.2 one zero rho bLow bBack cLow cBack"],
    ["same_mu_one","data.2 one zero rho bLow bBack cLow cBack"],
    ["both_delta_E","have ePrevious : e (s - 3) = 9 + carry a (s - 2) := by omega"],
    ["same_earlier","dominance.1.1.2.2 one zero rho"],
    ["same_RA","have ra := dominance.1.1.1"],
    ["same_A_next","have aNext : a (s - 1) = 9 := by"],
    ["actual_B_supplier","rcases old.1.1.2.2.1 with"],
    ["actual_C_supplier","rcases old.2.1 with"],
    ["actual_EF_supplier","rcases old.2.2.1 with"],
    ["positive_s3","have previousPositive : 0 < s - 3 := by"],
    ["actual_E0","rw [atZero] at ePrevious"],
    ["both_E_helper","both_e_one_inlet_outputs L a b c e (s - 2)"],
    ["E_actual_inlets","bLow bBack cLow cBack eOrdinary muOne"],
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
  ordered("E_positive_before_following",eProof.body,"have previousPositive","have both");
  ordered("actual_entry_room_before_Q",uv.body,"have nextIndex","have qPrevious");
  ordered("UV_cells_before_inverse",uv.body,"have actualUV","have inverse");
  ordered("inverse_unfold_before_rw",uv.body,"unfold EightSeventeenUVAt","rw [nextIndex, uOrdinary");
  ordered("positive_s3_before_prior_Q",contradiction.body,"have previousPositive","have uPorts");
  ordered("positive_s3_before_A_window",contradiction.body,"have previousPositive","have actualA");
  ordered("A0_before_positive_s4",contradiction.body,"have aZero","have earlierPositive");
  ordered("positive_s4_before_A_map",contradiction.body,"have earlierPositive","have aEarlier");
  ordered("positive_s4_before_prior_quotient",contradiction.body,"have earlierPositive","have aPrior");
  ordered("same_lower_before_upper",contradiction.body,"have rLower","have rUpper");
  eq("public_inverse.calls",P.scanLean(uv.body).match(/\btrue_uv_eight_seventeen_inverse\b/g).length,1);
  eq("scope.no_new_walk_call",P.scanLean(contradiction.body).match(/\bwalk\s+/g)?.length||0,0);
  eq("source.imports",[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighNineReflectedOne"]);
  const ns="Direct196Nongrowth.TwoEntryDirectFlatHighNineFourInletExclusion";
  for(const key of ["public","full"]) {
    const body=input[key],ownOpen=body.lastIndexOf("open "+ns);
    put("audit."+key+".own_open",ownOpen>=0&&body.indexOf("example",ownOpen)>ownOpen);
    for(const [i,line]of (body.match(/^open .+$/gm)||[]).entries())
      put("audit."+key+".open."+i,/^open [A-Za-z0-9_.]+(?: [A-Za-z0-9_.]+)*(?: \([A-Za-z0-9_.]+(?: [A-Za-z0-9_.]+)*\))?$/.test(line));
  }
  eq("source.queries",[...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),
    ["HighNineBothEInletData","HighNineFourInletExcludedData","high_nine_four_inlets_from_older_history"]);
  for(const bad of [/\bsorry\b/,/\badmit\b/,/\bby_contra\b/,/^axiom /m,/^import Mathlib/m,/\bnative_decide\b/,/\bunsafe\b/,/\bpartial\b/])
    put("source.forbidden."+bad.toString(),!bad.test(P.scanLean(source)));
  put("source.autoImplicit",source.includes("set_option autoImplicit false"));
  put("source.async",source.includes("set_option Elab.async false"));
  eq("source_supply.no_new_room",api.source_supply.new_room_premise,false);
  eq("supply.no_new_room",supply.room.new_caller_premise,false);

  const correction=parsed("source_correction");
  eq("correction.before",correction.before,H.ident(input.source_initial));
  eq("correction.after",correction.after,H.ident(source));
  const beforeDecl=P.apiDecl(input.source_initial,correction.declaration,H.ident(input.source_initial).git_blob);
  const afterDecl=P.apiDecl(source,correction.declaration,H.ident(source).git_blob);
  eq("correction.original_decl",correction.before_declaration,beforeDecl.declaration);
  eq("correction.selected_decl",correction.after_declaration,afterDecl.declaration);
  let patched=beforeDecl.declaration;
  for(const [i,s]of correction.spans.entries()){eq("correction.span."+i+".count",patched.split(s.before).length-1,1);patched=patched.replace(s.before,()=>s.after);}
  eq("correction.declaration_forward",patched,afterDecl.declaration);
  eq("correction.whole_forward",input.source_initial.replace(beforeDecl.declaration,()=>patched),source);
  let reversed=afterDecl.declaration;
  for(const s of [...correction.spans].reverse())reversed=reversed.replace(s.after,()=>s.before);
  eq("correction.declaration_reverse",reversed,beforeDecl.declaration);
  eq("correction.whole_reverse",source.replace(afterDecl.declaration,()=>reversed),input.source_initial);
  eq("correction.proof_literal",beforeDecl.body,afterDecl.body);
  for(const name of ["HighNineBothEInletData","HighNineFourInletExcludedData","high_nine_four_inlets_from_older_history"])
    eq("correction.public."+name,P.apiDecl(input.source_initial,name,H.ident(input.source_initial).git_blob).declaration,P.apiDecl(source,name,H.ident(source).git_blob).declaration);
  eq("correction.count",correction.spans.length,4);

  eq("symbolic.E.delta_bound",equations.E_profile.delta_bound,1);
  eq("symbolic.E.previous",equations.E_profile.previous,"9+delta");
  eq("symbolic.E.current_next",[equations.E_profile.current,equations.E_profile.next],[10,10]);
  eq("symbolic.E.ordinary",equations.E_profile.ordinary,[1,1,1,1]);
  eq("symbolic.E.reflected",equations.E_profile.reflected,[1,1,1,1]);
  for(const [r,row]of equations.forward_projection.entries()){
    if(r)eq("symbolic."+row.row+".same_output",row.outputs,equations.forward_projection[r-1].values);
    for(let k=0;k<2;k++){
      const x=row.values[k],y=row.outputs[k],l=row.ordinary[k],b=row.reflected[k],lo=row.ordinary[k+1],bi=row.reflected[k+1];
      eq("symbolic."+row.row+k+".emission",y+10*(lo+b),2*x+l+bi);
      eq("symbolic."+row.row+k+".ordinary",Math.floor((x+l)/10),lo);
      eq("symbolic."+row.row+k+".reflected",Math.floor((x+bi)/10),b);
    }
  }
  eq("symbolic.lower.linear_combination",equations.earlier_A.emission_zero_vector.map((x,i)=>x+equations.earlier_A.prior_nonnegative_vector[i]),equations.earlier_A.sum_vector);
  eq("symbolic.lower.bound",equations.earlier_A.sum_vector,[-6,1,0,-1,1,0]);
  eq("symbolic.same_R.current_ports",equations.entry.R_previous,{coefficient:8,ordinary:0,reflected:0});
  eq("symbolic.scope.guards",equations.guards.length,7);
  const parentComplete=parsed("parent_complete"),parentReceipt=parsed("parent_receipt");
  eq("parent.selected.source",parentComplete.selected.source,H.ident(input.parent_source));
  eq("parent.selected.full",parentComplete.selected.full_audit,H.ident(input.parent_full));
  eq("parent.receipt.complete",parentReceipt.complete,H.ident(input.parent_complete));
  for(const record of parentComplete.records)for(const field of ["bytes","sha256","git_blob"])
    eq("parent.member."+record.path+"."+field,H.ident(record.body)[field],record.identity[field]);
  eq("scope.native",api.native,false);
  eq("scope.actual196_exclusion",api.scope.actual196_exclusion,false);
  eq("scope.raw_PostReturn",api.scope.raw_FirstGReturn_PostReturn,false);
  eq("scope.fresh_exit",supply.raw17.fresh_exit,false);
  eq("scope.fresh_row",supply.raw17.fresh_row,false);
  eq("topics.count",topics.count,topics.topics.length);
  eq("topics.expected",topics.count,39);
  put("scope.independent_pending",api.construction.independent_math_status.startsWith("PENDING"));
  const passed=records.filter(x=>x.pass).length;
  return {schema:"p196.replayable_source_data_report.v1",status:passed===records.length?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"CHANGES_REQUESTED_SOURCE_DATA",
    selected_source:H.ident(source),total:records.length,passed,failed:records.length-passed,records,mathematical_topics:topics.count,
    execution:{lean:false,native:false,host:false,provider:false,ref:false,scalar_enumeration:false},
    qualification:"Text/API/identity and fixed symbolic equation checks do not assert Lean elaboration, independent mathematical approval or native acceptance."};
}