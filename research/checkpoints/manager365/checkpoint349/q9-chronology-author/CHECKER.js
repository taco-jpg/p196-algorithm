function check(input, manifest) {
  const {H,P}=Function(input.helper)();
  const prefix=input.parser_carrier.slice(0,input.parser_carrier.indexOf("\nfunction "))+"\n";
  const {P:AP,A}=Function(prefix+";return {P,A};")();
  const records=[];
  const put=(id,pass)=>records.push({id,pass:pass===true});
  const eq=(id,a,b)=>put(id,JSON.stringify(a)===JSON.stringify(b));
  const norm=x=>P.scanLean(x).replace(/\s+/g," ").trim();
  const parse=k=>JSON.parse(input[k]);
  const ident=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
  const byPin={};
  for(const row of manifest.inputs){
    const body=input[row.key];
    put("input."+row.key+".present",typeof body==="string");
    if(typeof body!=="string")continue;
    const actual=H.ident(body);
    for(const f of ["bytes","sha256","git_blob"])eq("input."+row.key+"."+f,actual[f],row.identity[f]);
    byPin[row.identity.git_blob]=body;
  }
  const api=parse("api"),inverse=parse("inverse"),supply=parse("supply"),
    equations=parse("equations"),topics=parse("topics"),history=parse("history");
  const source=input.source,residue=input.residue_source;
  eq("selected.source",api.selected.source,H.ident(source));
  eq("selected.public",api.selected.public_audit,H.ident(input.public));
  eq("selected.full",api.selected.full_audit,H.ident(input.full));
  eq("intermediate.source",api.intermediate.source,H.ident(residue));
  eq("intermediate.public",api.intermediate.public_audit,H.ident(input.residue_public));
  eq("intermediate.full",api.intermediate.full_audit,H.ident(input.residue_full));
  const ownNames=body=>[...P.scanLean(body).matchAll(/^(?:private )?(?:noncomputable )?(?:def|theorem|abbrev|lemma)\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
  for(const [label,body,decls,total] of [
      ["residue",residue,api.residue_declarations,13],["selected",source,api.own_declarations,10]]){
    eq(label+".declaration_names",ownNames(body),decls.map(x=>x.name));
    eq(label+".declaration_count",decls.length,total);
    for(const d of decls){
      const found=P.apiDecl(body,d.name,H.ident(body).git_blob);
      for(const f of ["kind","header","binders","type","args","body","declaration","qualified"])
        eq(label+".own."+d.name+"."+f,found[f],d[f]);
    }
    for(const copy of api.literal_private_copies[label]){
      const owner=byPin[copy.owner.git_blob];
      put(label+".copy."+copy.name+".owner",typeof owner==="string");
      if(typeof owner!=="string")continue;
      const original=P.apiDecl(owner,copy.name,copy.owner.git_blob);
      eq(label+".copy."+copy.name+".literal",P.apiDecl(body,copy.name,H.ident(body).git_blob).declaration,original.declaration);
      eq(label+".copy."+copy.name+".record",copy.declaration,original.declaration);
      eq(label+".copy."+copy.name+".identity",copy.identity,H.ident(original.declaration));
    }
    const inv=inverse[label];
    let forward=inv.template;
    for(const copy of inv.copies){
      eq(label+".inverse."+copy.name+".placeholder",forward.split(copy.placeholder).length-1,1);
      forward=forward.replace(copy.placeholder,()=>copy.declaration);
    }
    const p=inv.parent_type;
    const owner=byPin[p.owner];
    put(label+".inverse.parent_owner",typeof owner==="string");
    if(typeof owner==="string")eq(label+".inverse.parent_type",p.body,P.apiDecl(owner,p.name,p.owner).type);
    eq(label+".inverse.parent_placeholder",forward.split(p.placeholder).length-1,1);
    forward=forward.replace(p.placeholder,()=>p.body);
    eq(label+".inverse.forward",forward,body);
    let reverse=body;
    for(const copy of inv.copies){
      eq(label+".inverse."+copy.name+".literal_count",reverse.split(copy.declaration).length-1,1);
      reverse=reverse.replace(copy.declaration,()=>copy.placeholder);
    }
    eq(label+".inverse.parent_count",reverse.split(p.body).length-1,1);
    reverse=reverse.replace(p.body,()=>p.placeholder);
    eq(label+".inverse.reverse",reverse,inv.template);
    eq(label+".inverse.identity",inv.selected,H.ident(body));
    eq(label+".inverse.new_module",inv.base,"NEW_ADDITIVE_MODULE");
    for(const bad of [/\bsorry\b/,/\badmit\b/,/\bby_contra\b/,/^axiom /m,/^import Mathlib/m,/\bnative_decide\b/,/\bunsafe\b/,/\bpartial\b/])
      put(label+".forbidden."+bad.toString(),!bad.test(P.scanLean(body)));
    put(label+".autoImplicit",body.includes("set_option autoImplicit false"));
    put(label+".async",body.includes("set_option Elab.async false"));
  }
  eq("copies.residue_count",api.literal_private_copies.residue.length,9);
  eq("copies.selected_count",api.literal_private_copies.selected.length,7);
  eq("prior_source_mutations",inverse.prior_source_mutations,0);
  const gen=Function("return "+input.generator)()({
    helper:input.helper,parser_carrier:input.parser_carrier,
    residue_source:residue,source,parent_full:input.parent_full
  });
  for(const [key,gkey]of [["residue_public","residuePublic"],["residue_full","residueFull"],["public","publicBody"],["full","fullBody"]])
    eq("audit."+key+".exact_regeneration",gen[gkey],input[key]);
  const expectedCounts={
    residue_public:{assertions:3,arguments:42,complete_body_assertions:2,terminal_exact_rfl_subset:2},
    residue_full:{assertions:435,arguments:4247,complete_body_assertions:251,terminal_exact_rfl_subset:245},
    public:{assertions:2,arguments:35,complete_body_assertions:1,terminal_exact_rfl_subset:1},
    full:{assertions:437,arguments:4282,complete_body_assertions:252,terminal_exact_rfl_subset:246}
  };
  eq("audit.expected_counts",gen.counts,expectedCounts);
  for(const [key,value]of Object.entries(gen.counts))eq("audit.api_counts."+key,api.counts[key],value);
  eq("audit.inverse_counts",inverse.audits.counts,gen.counts);
  eq("audit.residue_section",inverse.audits.residue_section,H.ident(gen.residueSection));
  eq("audit.selected_section",inverse.audits.selected_section,H.ident(gen.selectedSection));
  const parent=A(input.parent_full,AP),rp=A(input.residue_public,AP),sp=A(input.public,AP),
    rf=A(input.residue_full,AP),full=A(input.full,AP);
  eq("audit.parent_count",parent.length,432);
  eq("audit.residue_composition_count",rf.length,parent.length+rp.length);
  eq("audit.selected_composition_count",full.length,parent.length+rp.length+sp.length);
  const all=[...parent,...rp,...sp];
  for(let i=0;i<all.length;i++)for(const f of ["query","block","binders","type","proof","args"])
    eq("audit.literal."+i+"."+f,full[i][f],all[i][f]);
  for(let i=0;i<rf.length;i++)eq("audit.residue_prefix."+i,rf[i].block,all[i].block);
  const fmap=new Map(full.map(x=>[x.query,x]));
  eq("audit.unique_queries",fmap.size,full.length);
  for(const d of api.supplied_and_used_contracts){
    const owner=byPin[d.owner];
    put("contract."+d.qualified+".owner",typeof owner==="string");
    if(typeof owner!=="string")continue;
    const actual=P.apiDecl(owner,d.name,d.owner);
    for(const f of ["header","binders","type","body","args","declaration","qualified"])
      eq("contract."+d.qualified+"."+f,actual[f],d[f]);
    const supplied=fmap.get(actual.qualified);
    put("contract."+d.qualified+".audit_present",!!supplied);
    if(!supplied)continue;
    if(d.qualified==="DecimalDigits.carry"){
      eq("carry.complete_recursive_declaration",norm(d.declaration),
        "def carry (q : Nat → Nat) : Nat → Nat | 0 => 0 | i + 1 => (q i + carry q i) / 10");
      eq("carry.audit_binders",norm(supplied.binders),"(q : Nat → Nat)");
      eq("carry.audit_full_body",norm(supplied.type),
        "DecimalDigits.carry q = (fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)");
      eq("carry.audit_proof",norm(supplied.proof),"funext n cases n <;> rfl");
    }else{
      const expected=A(P.publicExample(actual)+"\n\n#print axioms "+actual.qualified,AP)[0];
      for(const f of ["binders","type","proof"])
        eq("contract."+d.qualified+".audit_"+f,norm(supplied[f]),norm(expected[f]));
    }
  }
  eq("contracts.count",api.supplied_and_used_contracts.length,80);
  const parentEnd=P.apiDecl(input.parent_source,"high_nine_rho_zero_b_from_older_history",H.ident(input.parent_source).git_blob);
  const rEnd=P.apiDecl(residue,"high_nine_regular_ancestors_from_older_history",H.ident(residue).git_blob);
  const sEnd=P.apiDecl(source,"high_nine_zero_r_from_older_history",H.ident(source).git_blob);
  const args=["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"];
  for(const [label,d,p]of [["residue",rEnd,parentEnd],["selected",sEnd,rEnd]]){
    eq(label+".raw17.binders",d.binders,parentEnd.binders);
    eq(label+".raw17.args",d.args,args);
    put(label+".whole_parent_first",d.type.startsWith("("+p.type+") ∧"));
    put(label+".parent_record_first",d.body.includes("refine ⟨retained, ?_⟩"));
    put(label+".same_count_and_j",norm(d.body).includes("retained.2 k positiveK before i highExit count positive bounded walk nine"));
  }
  eq("api.original17.inputs",api.original17.exact_inputs,args);
  eq("supply.original17.inputs",supply.raw17.exact_inputs,args);
  eq("api.new_premises",api.original17.new_caller_premises,0);
  eq("api.new_count",api.original17.new_count,false);
  eq("api.new_exit",api.original17.new_exit_witness,false);
  const rData=P.apiDecl(residue,"HighNineRegularAncestorData",H.ident(residue).git_blob),
    sData=P.apiDecl(source,"HighNineZeroRExcludedData",H.ident(source).git_blob);
  eq("residue.pointwise_exact",norm(rData.body),
    "HighNineRhoZeroBData L W P J a r u v q h p g b c e f s count ∧ (u s = 1 → r s = 0 → b s = 4 + 10 * carry b (s - 1) → HighNineRegularAncestorCompatibility L J b c e f s)");
  eq("selected.pointwise_exact",norm(sData.body),
    "HighNineRegularAncestorData L W P J a r u v q h p g b c e f s count ∧ (u s = 1 → r s ≠ 0)");
  const sProof=P.apiDecl(source,"actual_rho_zero_chronology_impossible",H.ident(source).git_blob);
  const rProof=P.apiDecl(residue,"regular_ancestor_cells",H.ident(residue).git_blob);
  const rProfile=P.apiDecl(residue,"HighNineRegularAncestorCompatibility",H.ident(residue).git_blob);
  const sourceSpans=[
    ["prior_digit","(high_nine_prior_digit L W P a r u v q h p g s ra).2 one zero"],
    ["prior_A","a (s - 2) = 7 + 9 * carry a (s - 1)"],
    ["prior_A_back","carry a (L - (s - 2)) = carry a (s - 1)"],
    ["same_system","rcases old.1.1.1 with"],
    ["same_context","rcases context with ⟨widthQ, aq, endQ, mapQ, _coupled⟩"],
    ["R_previous","carry r (s - 1) = 1 ∧ carry r (W - (s - 1)) = 0"],
    ["original_U_gate","rcases gate with ⟨_middle, _departure, _actualUV, vIn, _vPrevious, uModes⟩"],
    ["same_last","have savedLast := last"],
    ["U_t","have uEarly : u (s - 2) = 1"],
    ["U_back_t","have uEarlyBack : carry u (W - (s - 2)) = 0"],
    ["V_back_t","have vEarlyBack : carry v (W - (s - 2)) = 0"],
    ["R_cell_t","actual_ng_cell W r (s - 2) ar endR (by omega)"],
    ["R10","r (s - 2) = 10 ∧ carry r (s - 2) = 1 ∧ carry r (W - (s - 2)) = 1"],
    ["A_growing_t","actual_growing_cell L a (s - 2) aa endA (by omega) (by omega)"],
    ["A_previous_transition","folded_carry_transition a L (s - 3) (by omega) aa.2.2.2.1"],
    ["A_both_previous_quotients","have previousLow := aPrevious.1 have previousBack := aPrevious.2"],
    ["A_previous_coefficient","a (s - 3) = 3 + 9 * carry a (s - 2)"],
    ["A_previous_reflected","carry a (L - (s - 3)) = carry a (s - 2)"],
    ["previous_UV","actual_high_ten_previous_uv W P u v q h p g (s - 2) widthQ au av aq endU endV endQ mapU mapV mapQ savedLast (by omega) (by omega) uEarlyBack vEarlyBack"],
    ["R_cell_previous","actual_ng_cell W r (s - 3) ar endR (by omega)"],
    ["R18","r (s - 3) = 18 ∧ carry r (s - 3) = 0 ∧ carry r (W - (s - 3)) = 1"],
    ["actual_remainder_bound","actual_prior_digit_bounds L W a r (s - 2) widthA aa endA mapA (by omega) (by omega)"],
    ["bound_substitution","rw [priorIndex, rEarlier.1, aEarlier.1] at actualBound"],
    ["rho_from_parent","have rho := (data.1.2 one zero).1"],
    ["RA_same_projection","rhoOneData.1.1.1.1.1.1.1"],
    ["entry_H","have hStart : h i = 9 := highExit.1.1.1"],
    ["original_H0","have hZero : h 0 = 3 := ports.1"],
    ["original_H1","have hOne : h 1 = 4 := ports.2.1"],
    ["i_room","have startAtLeastTwo : 2 ≤ i := by"],
    ["s_room","have four : 4 ≤ i + 2 * count := by omega"],
    ["original_last_walk","have last := walk (count - 1) (by omega)"],
    ["last_index","have lastIndex : i + 2 * (count - 1) = i + 2 * count - 2 := by omega"],
    ["same_last_call","(i + 2 * count) old ra last.1 four one zero rho"]
  ];
  for(const [id,span]of sourceSpans)put("chronology."+id,norm(source).includes(norm(span)));
  const rSpans=[
    ["same_C","rcases second with ⟨ac, endC, mapC, _c0, _c1, _c2, _c3⟩"],
    ["same_F_window","actual_a_window J L f e s (by omega) af endF mapF positive fRoom"],
    ["retained_C","have retainedC := cInverse"],
    ["retained_E","have retainedE := eInverse"],
    ["C_non9","have cNotNine : c s ≠ 9"],
    ["Cnext_non9","have cNextNotNine : c (s + 1) ≠ 9"],
    ["E_shared","carry e (s + 1) = carry e (L - s)"],
    ["E_next_shared","carry e (s + 2) = carry e (L - (s + 1))"],
    ["epsilon_parity","(carry c s + carry e s + carry e (L - (s + 1))) % 2"],
    ["eta_parity","(carry c (s + 1) + carry e (s + 1) + carry e (L - (s + 2))) % 2"],
    ["positive_join","have joined :"],
    ["actual_F_outer","carry f (J - (s - 1))"],
    ["residue","have residue :"],
    ["center","supplied_exit_center_bound W P q h p g k context.1 (by omega) before"],
    ["F_width","have widthF := old.2.2.1.1"],
    ["internal_F_room","have fRoom : i + 2 * count + 1 < J := by omega"],
    ["exact_old_suppliers","old.2.1 old.2.2.1 profile regular fRoom"]
  ];
  for(const [id,span]of rSpans)put("residue."+id,norm(residue).includes(norm(span)));
  const ordered=(id,body,left,right)=>put("ordering."+id,body.indexOf(left)>=0&&body.indexOf(left)<body.indexOf(right));
  ordered("room_before_last",sEnd.body,"have four","have last :");
  ordered("last_index_before_call",sEnd.body,"rw [lastIndex] at last","exact actual_rho_zero_chronology_impossible");
  ordered("RA_room_before_R",sProof.body,"_positive, room","have rCell");
  ordered("R10_before_A",sProof.body,"have rEarly","have aCell");
  ordered("both_A_quotients_before_U",sProof.body,"have previousBack := aPrevious.2","have uPrevious");
  ordered("R18_before_bound",sProof.body,"have rEarlier :","have actualBound");
  ordered("F_room_before_residue",rEnd.body,"have fRoom","exact regular_ancestor_cells");
  eq("same_walk_only_once",(P.scanLean(sEnd.body).match(/\bwalk \(/g)||[]).length,1);
  put("no_new_walk_constructor",!/\bhigh_direct_flat_to_existing_exit\b/.test(P.scanLean(source)));
  put("no_regular_B_premise_in_contradiction",!/\bregular\b/.test(P.scanLean(sProof.binders)));
  put("no_residue_use_in_contradiction",!/\b(?:residue|joined|regular_ancestor_cells)\b/.test(P.scanLean(sProof.body)));
  eq("local_rho_guard",sProof.args.slice(-4),["four","one","zero","rho"]);
  const rFields=[
    "0 < s","s + 1 < J","J + 1 = L","ActualAGrowingWindow J L f e s",
    "carry c (L - s) = carry c (s + 1)",
    "carry c (L - (s + 1)) = carry c s",
    "c s + carry c s = 2 + 5 * carry b (s - 1) + 10 * carry c (s + 1)",
    "c (s + 1) + carry c (s + 1) + 5 * carry b s = 6 + 10 * carry c s"
  ];
  for(const [i,span]of rFields.entries())put("residue.public_field."+i,norm(rProfile.body).includes(norm(span)));
  eq("residue.four_inverse_records",(P.scanLean(rProfile.body).match(/\bNongrowingBInverse\b/g)||[]).length,4);
  eq("residue.generic_inverse_calls",(P.scanLean(rProof.body).match(/\bcell_inverse\b/g)||[]).length,4);
  const uniformOwner=byPin["d3cfb322fc6b8c65551012d1b9de3c2967edb4eb"];
  put("uniform_owner.present",typeof uniformOwner==="string");
  if(typeof uniformOwner==="string"){
    const center=P.apiDecl(uniformOwner,"nine_state_not_at_center","d3cfb322fc6b8c65551012d1b9de3c2967edb4eb");
    eq("uniform_center.args",center.args,["P","g","i","hcenter","hstate"]);
    eq("uniform_center.type",center.type,"False");
  }
  for(const [key,ns]of [
    ["residue_public","Direct196Nongrowth.TwoEntryDirectFlatHighNineRegularAncestorBalance"],
    ["residue_full","Direct196Nongrowth.TwoEntryDirectFlatHighNineRegularAncestorBalance"],
    ["public","Direct196Nongrowth.TwoEntryDirectFlatHighNineZeroRExclusion"],
    ["full","Direct196Nongrowth.TwoEntryDirectFlatHighNineZeroRExclusion"]]){
    const body=input[key],offset=body.lastIndexOf("open "+ns);
    put("audit."+key+".own_open_before_first",offset>=0&&body.indexOf("example",offset)>offset);
    for(const [i,line]of (body.match(/^open .+$/gm)||[]).entries())
      put("audit."+key+".open."+i,/^open [A-Za-z0-9_.]+(?: [A-Za-z0-9_.]+)*(?: \([A-Za-z0-9_.]+(?: [A-Za-z0-9_.]+)*\))?$/.test(line));
  }
  eq("source.imports",[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),
    ["P196.Direct196Nongrowth.TwoEntryDirectFlatHighNineRegularAncestorBalance"]);
  eq("residue.imports",[...residue.matchAll(/^import (.+)$/gm)].map(x=>x[1]),
    ["P196.Direct196Nongrowth.TwoEntryDirectFlatHighNineRhoZeroBIncoming"]);
  eq("source.queries",[...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),
    ["HighNineZeroRExcludedData","high_nine_zero_r_from_older_history"]);
  eq("residue.queries",[...residue.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),
    ["HighNineRegularAncestorCompatibility","HighNineRegularAncestorData","high_nine_regular_ancestors_from_older_history"]);
  for(const row of equations.linear_rearrangements){
    const actual=row.left.map((x,i)=>x-row.right[i]);
    eq("symbolic."+row.id+".rearrangement",actual,row.left_minus_right);
    if(row.reduced_equation)eq("symbolic."+row.id+".reduced",actual.map(x=>-x),row.reduced_equation);
  }
  eq("symbolic.final_bound",equations.linear_rearrangements[1].left_minus_right,[6,1,-1]);
  eq("symbolic.chronology_steps",equations.chronology.length,8);
  const peerDecision=parse("parent_peer_decision"),peerComplete=parse("parent_peer_complete"),peerReceipt=parse("parent_peer_receipt");
  eq("parent_peer.source",peerComplete.selected.source,H.ident(input.parent_source).git_blob);
  eq("parent_peer.public",peerComplete.selected.public,H.ident(input.parent_public).git_blob);
  eq("parent_peer.full",peerComplete.selected.full,H.ident(input.parent_full).git_blob);
  eq("parent_peer.receipt",ident(peerReceipt.complete),H.ident(input.parent_peer_complete));
  put("parent_peer.native_field",peerDecision.execution!==null&&typeof peerDecision.execution==="object"&&Object.prototype.hasOwnProperty.call(peerDecision.execution,"native"));
  eq("parent_peer.native_exact",peerDecision.execution.native,false);
  put("parent_peer.uncompiled",peerDecision.status.includes("UNCOMPILED"));
  for(const row of peerComplete.records)for(const f of ["bytes","sha256","git_blob"])
    eq("parent_peer.member."+row.path+"."+f,H.ident(row.body)[f],row.identity[f]);
  eq("parent_peer.supply_decision",supply.independent_review.later_parent_decision,H.ident(input.parent_peer_decision));
  eq("parent_peer.supply_complete",supply.independent_review.later_parent_complete,H.ident(input.parent_peer_complete));
  eq("parent_peer.supply_receipt",supply.independent_review.later_parent_receipt,H.ident(input.parent_peer_receipt));
  eq("supply.room.new_caller",supply.room.new_caller_premise,false);
  eq("supply.room.fixed_i",supply.room.fixed_i,false);
  eq("supply.room.fixed_s",supply.room.fixed_s,false);
  eq("supply.no_new_row",supply.raw17.fresh_row,false);
  eq("supply.no_new_exit",supply.raw17.fresh_exit,false);
  eq("supply.no_new_count",supply.raw17.fresh_count,false);
  eq("scope.no_global_q9",api.scope.global_q9_exclusion,false);
  eq("scope.no_actual196",api.scope.actual196_exclusion,false);
  eq("scope.no_raw_return",api.scope.raw_FirstGReturn_PostReturn,false);
  eq("scope.native",api.native,false);
  put("scope.current_peer_pending",api.independent_review.startsWith("PENDING"));
  put("scope.residue_no_peer",api.intermediate.status.includes("NO_SEPARATE_CLOSED_PEER"));
  eq("topics.count",topics.count,topics.topics.length);
  eq("topics.expected",topics.count,38);
  put("history.parent_preserved",history.events.some(x=>x.event==="prior_parent_sealed"&&x.changed===false));
  put("history.residue_preserved",history.events.some(x=>x.event==="necessary_residue_preserved"&&x.source.git_blob===H.ident(residue).git_blob));
  const passed=records.filter(x=>x.pass).length;
  return {schema:"p196.replayable_source_data_report.v1",
    status:passed===records.length?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"CHANGES_REQUESTED_SOURCE_DATA",
    selected_source:H.ident(source),intermediate_source:H.ident(residue),total:records.length,passed,failed:records.length-passed,
    records,mathematical_topics:topics.count,
    execution:{cloud_javascript_source_data:true,lean:false,native:false,host:false,provider:false,ref:false,scalar_enumeration:false},
    qualification:"Identity/API/text and fixed symbolic equation checks do not assert Lean elaboration, independent mathematical approval, or native acceptance."};
}
