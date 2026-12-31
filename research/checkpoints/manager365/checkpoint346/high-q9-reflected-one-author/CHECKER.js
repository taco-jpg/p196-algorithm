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
  eq("copy.count",api.literal_private_copies.length,6);
  let rebuilt=inverse.source.template;
  for(const copy of inverse.source.copies) {
    eq("inverse."+copy.name+".placeholder_count",rebuilt.split(copy.placeholder).length-1,1);
    rebuilt=rebuilt.replace(copy.placeholder,()=>copy.declaration);
  }
  eq("inverse.source.forward",rebuilt,source);
  let restored=source;
  for(const copy of inverse.source.copies) {
    eq("inverse."+copy.name+".body_count",restored.split(copy.declaration).length-1,1);
    restored=restored.replace(copy.declaration,()=>copy.placeholder);
  }
  eq("inverse.source.reverse",restored,inverse.source.template);
  eq("inverse.source.identity",inverse.source.selected,H.ident(source));
  const generate=Function("return "+input.generator)();
  const generated=generate({helper:input.helper,parser:parserPrefix,source,
    source_identity:H.ident(source),parent_full:input.parent_full});
  eq("audit.public.regenerated",generated.publicBody,input.public);
  eq("audit.full.regenerated",generated.fullBody,input.full);
  eq("audit.public.counts",generated.public_counts,{assertions:2,arguments:35,complete_body_assertions:1,terminal_exact_rfl_subset:1});
  eq("audit.full.counts",generated.full_counts,{assertions:417,arguments:4010,complete_body_assertions:239,terminal_exact_rfl_subset:233});
  eq("api.public.counts",api.counts.public,generated.public_counts);
  eq("api.full.counts",api.counts.full,generated.full_counts);
  const full=A(input.full,AP),pub=A(input.public,AP),parent=A(input.parent_full,AP);
  eq("audit.parent.count",parent.length,415);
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
  eq("used.count",api.supplied_and_used_contracts.length,45);

  const parentDecl=P.apiDecl(input.parent_source,"high_nine_reflected_zero_from_older_history",H.ident(input.parent_source).git_blob);
  const endpoint=P.apiDecl(source,"high_nine_reflected_one_from_older_history",H.ident(source).git_blob);
  eq("raw17.binders",endpoint.binders,parentDecl.binders);
  eq("raw17.args",endpoint.args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"]);
  put("raw17.whole_parent_first",endpoint.type.startsWith("("+parentDecl.type+") ∧"));
  eq("raw17.api_parent",api.original17.parent_declaration,parentDecl);
  eq("raw17.no_new_premise",api.original17.new_caller_premises,0);
  eq("raw17.no_new_exit",api.original17.new_exit_witness,false);
  eq("raw17.supply",supply.raw17.exact_inputs,endpoint.args);
  const refined=P.apiDecl(source,"HighNineReflectedOneData",H.ident(source).git_blob);
  put("pointwise.parent_first",refined.body.startsWith("HighNineZeroReflectedCountData L W P J a r u v q h p g b c e f s count ∧"));
  const guard="u s = 1 → r s = 0 → carry r s = 1 → carry b (s - 2) = 0 → carry b (L - (s - 2)) = 0 → carry c (s - 2) = 0 → carry c (L - (s - 2)) = 0 →";
  put("guard.complete_actual_antecedents",norm(refined.body).includes(guard));
  put("guard.reflected_conclusion",norm(refined.body).endsWith("carry e (L - (s - 2)) = 1)"));

  const extraction=api.extracted_consumer;
  const original=P.apiDecl(input.parent_source,extraction.name,H.ident(input.parent_source).git_blob).declaration;
  const consumer=P.apiDecl(source,"actual_zero_reflected_middle_impossible",H.ident(source).git_blob);
  const entry=P.apiDecl(source,"actual_zero_reflected_entry_impossible",H.ident(source).git_blob);
  eq("extraction.original",extraction.original,original);
  eq("extraction.selected",extraction.selected,consumer.declaration);
  eq("extraction.inverse_record",inverse.extracted_consumer,extraction);
  eq("extraction.owner",extraction.owner,H.ident(input.parent_source));
  const factsStart=original.indexOf("    have entrance");
  const factsEnd=original.indexOf("    have previousStep",factsStart);
  const suffixStart=original.indexOf("    have rCell",factsEnd);
  put("extraction.positions",factsStart>=0&&factsEnd>factsStart&&suffixStart>factsEnd);
  eq("extraction.facts",extraction.facts,original.slice(factsStart,factsEnd));
  eq("extraction.suffix",extraction.suffix,original.slice(suffixStart));
  eq("extraction.dedent",extraction.dedent_spaces,2);
  eq("extraction.inserted_index",extraction.inserted_index,"    have nextIndex : s - 3 + 1 = s - 2 := by omega\n");
  const extractedBody=(extraction.facts+extraction.inserted_index+extraction.suffix).replace(/^  /gm,"");
  eq("extraction.forward",extraction.header+extractedBody,consumer.declaration);
  const recoveredBody=consumer.declaration.slice(extraction.header.length).replace(/^/gm,"  ");
  eq("extraction.reverse",recoveredBody,extraction.facts+extraction.inserted_index+extraction.suffix);
  put("extraction.internal_U17",consumer.binders.includes("(uMiddle : u (s - 3) = 17)"));
  eq("extraction.result",consumer.type,"False");
  eq("entry.result",entry.type,"False");
  const spans=[
    ["parent_call","high_nine_reflected_zero_from_older_history L W P J a r u v q h p g b c e f old"],
    ["same_selected_count","retained.2 k positiveK before i highExit count positive bounded walk nine"],
    ["same_index_application","(i + 2 * count) i (3 + k) count old data rfl positive walk"],
    ["zero_uses_parent","obtain ⟨profile, countOne⟩ := data.2 one zero rho bLow bBack cLow cBack muZero"],
    ["same_earlier_record","have earlier := dominance.1.1.2.2 one zero rho"],
    ["same_system","rcases old.1.1.1 with"],
    ["same_B","rcases old.1.1.2.2.1 with"],
    ["same_C","rcases old.2.1 with"],
    ["same_EF","rcases old.2.2.1 with"],
    ["inherited_positive","have positiveF := profile.1"],
    ["inherited_room","have room := profile.2.1"],
    ["same_width","have widthF := old.2.2.1.1"],
    ["actual_Q_context","rcases context with ⟨widthQ, aq, endQ, mapQ, _coupled⟩"],
    ["legal_walk0","have baseStep := walk 0 (by omega)"],
    ["whole_start","have start := baseStep.1"],
    ["same_start_index","have startIndex : i + 2 * 0 = s - 2 := by omega"],
    ["start_reindex","rw [startIndex] at start"],
    ["prior_Q_transition","folded_carry_transition q W (s - 3) (by omega) aq.2.2.2.1"],
    ["prior_Q_reflection","W - 1 - (s - 3) = W - (s - 2)"],
    ["prior_Q_current","rw [nextIndex, reflectedIndex, qBack] at qPrevious"],
    ["growing_Q","actual_growing_eq W q (s - 2) aq endQ (by omega) (by omega)"],
    ["Q_shift","have previousIndex : s - 2 - 1 = s - 3 := by omega"],
    ["Q_entry_equation","rw [previousIndex, mapQ (s - 2) (by omega), flat.1, qTen, qOut, qBack] at qEmitted"],
    ["Q8_or17","have qModes : q (s - 3) = 8 ∨ q (s - 3) = 17 := by"],
    ["actual_Q_coefficient","have coefficient := aq.2.2.1 (s - 3) (by omega)"],
    ["actual_Q_bits","have bits := carry_bounded q W aq.2.2.1"],
    ["actual_U_cell","actual_ng_cell W u (s - 3) au endU"],
    ["actual_V_cell","actual_ng_cell W v (s - 3) av endV"],
    ["actual_U_map","rw [mapU (s - 3) (by omega)] at uCell"],
    ["actual_V_map","rw [mapV (s - 3) (by omega)] at vCell"],
    ["full_TrueUV","have actualUV : TrueUVAt W u v q (s - 3) := by"],
    ["full_cell_pair","refine ⟨uCell, vCell, ?_⟩"],
    ["exact_inverse_call","true_uv_eight_seventeen_inverse W u v q (s - 3) actualUV qModes"],
    ["inverse_unfold","unfold EightSeventeenUVAt at inverse"],
    ["actual_inverse_cuts","rw [nextIndex, uOrdinary, vOrdinary, uEarlyBack, vEarlyBack] at inverse"],
    ["actual_U17","have uMiddle : u (s - 3) = 17 := by"],
    ["actual_U_cap","have uCap := au.2.2.1 (s - 3) (by omega)"],
    ["all_inverse_branches","rcases branches with first | second | third"],
    ["same_ancestor_consumer","old dominance one zero rho bLow bBack cLow cBack muZero profile uMiddle"],
    ["actual_E_bound","have muBound := entrance.2.1"],
    ["actual_mu_split","by_cases muZero : carry e (L - (i + 2 * count - 2)) = 0"],
    ["same_R_cell","actual_ng_cell W r (s - 3) ar endR"],
    ["same_A_window","actual_a_window L W a r (s - 3) widthA aa endA mapA positiveF"],
    ["A_correlated","a (s - 4) = 6 + 9 * carry a (s - 3) ∧ carry a (s - 3) ≤ 1"],
    ["B_correlated","b (s - 4) = 3 + 4 * carry a (s - 3)"],
    ["C_correlated","c (s - 4) = 11 + 2 * carry a (s - 3)"],
    ["E_correlated","e (s - 4) = 5 + carry a (s - 3)"],
    ["earlier_F_positive","have earlierFPositive : 0 < s - 4 := by"],
    ["actual_F0","rw [atZero] at fPrevious"],
    ["earlier_reflected","folded_carry_transition f J (s - 4 - 1) (by omega) af.2.2.2.1"],
    ["true_reflected_index","J - 1 - (s - 4 - 1) = J - (s - 4)"],
    ["prior_floor","10 * carry f (J - (s - 4 - 1)) ≤ f (s - 4 - 1) + 1"],
    ["earlier_F_growing","actual_growing_eq J f (s - 4) af endF earlierFPositive"],
    ["actual_E_lower","have eLower : 8 ≤ e (s - 4) := by omega"]
  ];
  for(const [id,span]of spans)put("source."+id,norm(source).includes(norm(span)));
  for(const [id,left,right]of [
    ["room_before_Q","have room","have qPrevious"],
    ["room_before_U","have room","have uCell"],
    ["start_index_before_use","have startIndex","rcases start"],
    ["Q_mode_before_inverse","have qModes","have inverse"],
    ["actual_cells_before_inverse","have actualUV","have inverse"],
    ["unfold_before_rewrite","unfold EightSeventeenUVAt","rw [nextIndex, uOrdinary"],
    ["U17_before_consumer","have uMiddle","exact actual_zero_reflected_middle_impossible"]])
    put("ordering."+id,entry.body.indexOf(left)>=0&&entry.body.indexOf(left)<entry.body.indexOf(right));
  put("ordering.F_positive_before_recurrence",consumer.body.indexOf("have earlierFPositive")<consumer.body.indexOf("have previousF"));
  put("ordering.F_positive_before_map",consumer.body.indexOf("have earlierFPositive")<consumer.body.indexOf("have emitted"));
  put("ordering.same_E_bounds",consumer.body.indexOf("have eValue")<consumer.body.indexOf("have eLower"));
  eq("public_inverse.calls",P.scanLean(entry.body).match(/\btrue_uv_eight_seventeen_inverse\b/g).length,1);
  eq("source.imports",[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[
    "P196.Direct196Nongrowth.TwoEntryDirectFlatHighNineZeroReflectedCount",
    "P196.Direct196Nongrowth.TwoEntryDirectFlatUVInverse"]);
  const ns="Direct196Nongrowth.TwoEntryDirectFlatHighNineReflectedOne";
  for(const key of ["public","full"]) {
    const body=input[key],ownOpen=body.lastIndexOf("open "+ns);
    put("audit."+key+".own_open",ownOpen>=0&&body.indexOf("example",ownOpen)>ownOpen);
    for(const [i,line]of (body.match(/^open .+$/gm)||[]).entries())
      put("audit."+key+".open."+i,/^open [A-Za-z0-9_.]+(?: [A-Za-z0-9_.]+)*(?: \([A-Za-z0-9_.]+(?: [A-Za-z0-9_.]+)*\))?$/.test(line));
  }
  eq("source.queries",[...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),
    ["HighNineReflectedOneData","high_nine_reflected_one_from_older_history"]);
  for(const bad of [/\bsorry\b/,/\badmit\b/,/\bby_contra\b/,/^axiom /m,/^import Mathlib/m,/\bnative_decide\b/,/\bunsafe\b/,/\bpartial\b/])
    put("source.forbidden."+bad.toString(),!bad.test(P.scanLean(source)));
  put("source.autoImplicit",source.includes("set_option autoImplicit false"));
  put("source.async",source.includes("set_option Elab.async false"));
  eq("source_supply.no_new_room",api.source_supply.new_room_premise,false);
  eq("supply.no_fixed_index",supply.entry.fixed_i,false);
  eq("supply.no_new_phase",supply.entry.fresh_high_phase,false);
  eq("supply.internal_premise",supply.ancestor_consumer.new_caller_premise,false);

  const add=(a,b)=>a.map((v,i)=>v+b[i]),sub=(a,b)=>a.map((v,i)=>v-b[i]),mul=(n,a)=>a.map(v=>n*v);
  const range=a=>[a[0]+a.slice(1).reduce((s,c)=>s+Math.min(0,c),0),a[0]+a.slice(1).reduce((s,c)=>s+Math.max(0,c),0)];
  const f=equations.Q.affine_profile,zero=[0,0,0],one=[1,0,0],eight=[8,0,0];
  eq("symbolic.Q.profile.q",f.q_previous,[8,9,0]);
  eq("symbolic.Q.profile.ordinary",f.ordinary_current,[0,1,0]);
  eq("symbolic.Q.profile.reflected",f.reflected_previous,[0,1,0]);
  eq("symbolic.Q.growing_identity",add(f.q_previous,f.ordinary_current),add(eight,mul(10,f.reflected_previous)));
  const ordinary=range(sub(add(f.q_previous,f.ordinary_previous),mul(10,f.ordinary_current)));
  const reflected=range(sub(add(f.q_previous,one),mul(10,f.reflected_previous)));
  put("symbolic.Q.ordinary_remainder",ordinary[0]>=0&&ordinary[1]<=9);
  put("symbolic.Q.reflected_remainder",reflected[0]>=0&&reflected[1]<=9);
  const qRange=range(f.q_previous);
  put("symbolic.Q.coefficient_bounds",qRange[0]>=0&&qRange[1]<=18);
  eq("symbolic.Q.actual_entry",equations.entry.q,10);
  eq("symbolic.Q.actual_H",equations.entry.h,9);
  eq("symbolic.UV.outgoing",equations.UV.outgoing_ordinary,[1,1]);
  eq("symbolic.UV.inner",equations.UV.next_reflected,[0,0]);
  eq("symbolic.UV.inverse_modes",equations.UV.supplied_cases.map(x=>x.case),["Q8/ordinaryV0","Q8/ordinaryV1","Q17"]);
  eq("symbolic.consumer.owner",equations.common_consumer.source,H.ident(input.parent_source).git_blob);
  eq("symbolic.consumer.upper_lower",equations.common_consumer.chain.slice(-2),["E(s-4)=5+z<=6","8<=E(s-4) from the actual F18 cell and preceding quotient"]);

  const parentComplete=parsed("parent_complete"),parentReceipt=parsed("parent_receipt");
  eq("parent.selected.source",parentComplete.selected.source,H.ident(input.parent_source));
  eq("parent.selected.full",parentComplete.selected.full_audit,H.ident(input.parent_full));
  eq("parent.receipt.complete",parentReceipt.complete,H.ident(input.parent_complete));
  for(const record of parentComplete.records)for(const field of ["bytes","sha256","git_blob"])
    eq("parent.member."+record.path+"."+field,H.ident(record.body)[field],record.identity[field]);
  const peer=parsed("dominance_peer_decision"),peerComplete=parsed("dominance_peer_complete"),peerReceipt=parsed("dominance_peer_receipt");
  eq("dominance.peer.source",peer.source,H.ident(input.dominance_source));
  eq("dominance.peer.status",peer.status,"PASS_INDEPENDENT_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
  eq("dominance.peer.counts",peer.verification.root_counts,{total:1184,passed:1184,failed:0});
  for(const record of peerComplete.records)for(const field of ["bytes","sha256","git_blob"])
    eq("dominance.peer.member."+record.path+"."+field,H.ident(record.body)[field],record.identity[field]);
  eq("dominance.peer.receipt.complete",peerReceipt.complete,H.ident(input.dominance_peer_complete));
  eq("scope.native",api.native,false);
  eq("scope.actual196_exclusion",api.scope.actual196_exclusion,false);
  eq("scope.raw_PostReturn",api.scope.raw_FirstGReturn_PostReturn,false);
  eq("scope.fresh_exit",supply.raw17.fresh_exit,false);
  eq("scope.fresh_row",supply.raw17.fresh_row,false);
  eq("topics.count",topics.count,topics.topics.length);
  eq("topics.expected",topics.count,36);
  put("scope.guard_remains",api.scope.guard.includes("four actual B/C zero inlet"));
  put("scope.parent_peer_pending",supply.independent_peer.includes("parent independent review pending at construction"));
  const passed=records.filter(x=>x.pass).length;
  return {schema:"p196.replayable_source_data_report.v1",status:passed===records.length?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"CHANGES_REQUESTED_SOURCE_DATA",
    selected_source:H.ident(source),total:records.length,passed,failed:records.length-passed,records,mathematical_topics:topics.count,
    execution:{lean:false,native:false,host:false,provider:false,ref:false,scalar_enumeration:false},
    qualification:"Text/API/identity and fixed symbolic coefficient checks do not assert Lean elaboration or native acceptance."};
}