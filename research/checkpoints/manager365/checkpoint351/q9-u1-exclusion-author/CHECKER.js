function check(input,manifest){
  const {H,P}=Function(input.helper)();
  const prefix=input.parser_carrier.slice(0,input.parser_carrier.indexOf("\nfunction "))+"\n";
  const {P:AP,A}=Function(prefix+";return {P,A};")();
  const records=[],put=(id,pass)=>records.push({id,pass:pass===true}),eq=(id,a,b)=>put(id,JSON.stringify(a)===JSON.stringify(b));
  const norm=x=>P.scanLean(x).replace(/\s+/g," ").trim(),parse=k=>JSON.parse(input[k]);
  const ident=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),byPin={};
  for(const row of manifest.inputs){
    const body=input[row.key];put("input."+row.key+".present",typeof body==="string");
    if(typeof body!=="string")continue;const observed=H.ident(body);
    for(const f of ["bytes","sha256","git_blob"])eq("input."+row.key+"."+f,observed[f],row.identity[f]);
    byPin[observed.git_blob]=body;
  }
  const source=input.source,sourceId=H.ident(source),api=parse("api"),inverse=parse("inverse"),supply=parse("supply");
  const equations=parse("equations"),topics=parse("topics"),history=parse("history"),parentApi=parse("parent_api");
  eq("selected.source",api.selected.source,sourceId);eq("selected.public",api.selected.public_audit,H.ident(input.public));
  eq("selected.full",api.selected.full_audit,H.ident(input.full));eq("manifest.selected",manifest.selected_source,sourceId);
  const names=[...P.scanLean(source).matchAll(/^(?:private )?(?:noncomputable )?(?:def|theorem|abbrev|lemma)\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
  eq("own.names",names,api.own_declarations.map(x=>x.name));eq("own.count",names.length,10);
  for(const d of api.own_declarations){
    const actual=P.apiDecl(source,d.name,sourceId.git_blob);
    for(const f of ["qualified","kind","header","binders","type","args","body","declaration"])eq("own."+d.name+"."+f,actual[f],d[f]);
  }
  eq("private.literal_count",api.literal_private_copies.length,6);
  for(const copy of api.literal_private_copies){
    const owner=byPin[copy.owner.git_blob];put("copy."+copy.name+".owner",typeof owner==="string");
    if(typeof owner!=="string")continue;
    eq("copy."+copy.name+".owner_identity",H.ident(owner),copy.owner);
    const donor=P.apiDecl(owner,copy.name,copy.owner.git_blob),selected=P.apiDecl(source,copy.name,sourceId.git_blob);
    eq("copy."+copy.name+".exact",selected.declaration,donor.declaration);
    eq("copy."+copy.name+".record",copy.declaration,donor.declaration);
    eq("copy."+copy.name+".identity",H.ident(copy.declaration),copy.identity);
  }
  const inv=inverse.source;let forward=inv.template;
  for(const copy of inv.copies){
    eq("inverse.token."+copy.name,forward.split(copy.placeholder).length-1,1);
    eq("inverse.copy_api."+copy.name,copy.declaration,api.literal_private_copies.find(x=>x.name===copy.name)?.declaration);
    forward=forward.replace(copy.placeholder,()=>copy.declaration);
  }
  const parentType=inv.parent_type;
  eq("inverse.parent_owner",parentType.owner,H.ident(input.parent_source));
  eq("inverse.parent_type",parentType.body,P.apiDecl(input.parent_source,parentType.name,parentType.owner.git_blob).type);
  eq("inverse.parent_token",forward.split(parentType.placeholder).length-1,1);
  forward=forward.replace(parentType.placeholder,()=>parentType.body);eq("inverse.forward",forward,source);
  let reverse=source;
  for(const copy of inv.copies){
    eq("inverse.copy_body."+copy.name,reverse.split(copy.declaration).length-1,1);
    reverse=reverse.replace(copy.declaration,()=>copy.placeholder);
  }
  eq("inverse.parent_body",reverse.split(parentType.body).length-1,1);
  reverse=reverse.replace(parentType.body,()=>parentType.placeholder);eq("inverse.reverse",reverse,inv.template);
  eq("inverse.selected",inv.selected,sourceId);eq("inverse.base",inv.base,"NEW_ADDITIVE_MODULE");
  eq("inverse.prior_mutations",inverse.prior_source_mutations,0);eq("inverse.native",inverse.native,false);
  const gen=Function("return "+input.generator)()({helper:input.helper,parser_carrier:input.parser_carrier,source,parent_full:input.parent_full});
  eq("audit.public_regenerated",gen.publicBody,input.public);eq("audit.full_regenerated",gen.fullBody,input.full);
  eq("audit.public_counts",gen.public_counts,{assertions:2,arguments:35,complete_body_assertions:1,terminal_exact_rfl_subset:1});
  eq("audit.full_counts",gen.full_counts,{assertions:445,arguments:4411,complete_body_assertions:257,terminal_exact_rfl_subset:251});
  eq("audit.api_public_counts",api.counts.public,gen.public_counts);eq("audit.api_full_counts",api.counts.full,gen.full_counts);
  eq("audit.inverse_generator",inverse.audits.generator,H.ident(input.generator));
  eq("audit.inverse_parent",inverse.audits.parent_full,H.ident(input.parent_full));
  eq("audit.inverse_section",inverse.audits.own_section,H.ident(gen.section));
  eq("audit.inverse_parent_count",inverse.audits.literal_parent_assertions,443);eq("audit.inverse_added_count",inverse.audits.added_assertions,2);
  const inherited=A(input.parent_full,AP),own=A(input.public,AP),all=A(input.full,AP),expected=[...inherited,...own];
  eq("audit.inherited_count",inherited.length,443);eq("audit.own_count",own.length,2);eq("audit.total",all.length,445);
  for(let n=0;n<expected.length;n++)for(const f of["query","block","binders","type","proof","args"])eq("audit.literal."+n+"."+f,all[n][f],expected[n][f]);
  const fullMap=new Map(all.map(x=>[x.query,x]));eq("audit.unique",fullMap.size,all.length);
  eq("contracts.count",api.supplied_and_used_contracts.length,92);
  eq("contracts.parent_literal",api.supplied_and_used_contracts.slice(0,86),parentApi.supplied_and_used_contracts);
  for(const d of api.supplied_and_used_contracts){
    const owner=byPin[d.owner];put("contract."+d.qualified+".owner",typeof owner==="string");if(typeof owner!=="string")continue;
    const actual=P.apiDecl(owner,d.name,d.owner);
    for(const f of["header","binders","type","body","args","declaration","qualified"])eq("contract."+d.qualified+"."+f,actual[f],d[f]);
    const found=fullMap.get(actual.qualified);put("contract."+d.qualified+".audit",!!found);if(!found)continue;
    if(d.qualified==="DecimalDigits.carry"){
      eq("carry.recursive_declaration",norm(d.declaration),"def carry (q : Nat → Nat) : Nat → Nat | 0 => 0 | i + 1 => (q i + carry q i) / 10");
      eq("carry.binders",norm(found.binders),"(q : Nat → Nat)");
      eq("carry.complete_body",norm(found.type),"DecimalDigits.carry q = (fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)");
      eq("carry.proof",norm(found.proof),"funext n cases n <;> rfl");
    }else{
      const expression=A(P.publicExample(actual)+"\n\n#print axioms "+actual.qualified,AP)[0];
      for(const f of["binders","type","proof"])eq("contract."+d.qualified+".audit_"+f,norm(found[f]),norm(expression[f]));
    }
  }
  const parent=P.apiDecl(input.parent_source,"high_nine_positive_r_from_older_history",H.ident(input.parent_source).git_blob);
  const endpoint=P.apiDecl(source,"high_nine_positive_r_excluded_from_older_history",sourceId.git_blob);
  const data=P.apiDecl(source,"HighNinePositiveRExcludedData",sourceId.git_blob);
  const actual=P.apiDecl(source,"actual_count_one_positive_r_impossible",sourceId.git_blob);
  const upper=P.apiDecl(source,"actual_entry_prior_bound",sourceId.git_blob);
  const exactInputs=["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"];
  eq("raw17.binders",endpoint.binders,parent.binders);eq("raw17.inputs",endpoint.args,exactInputs);
  eq("raw17.api_parent",api.original17.parent_declaration,parent);eq("raw17.api_child",api.original17.child_declaration,endpoint);
  put("raw17.whole_parent_first",endpoint.type.startsWith("("+parent.type+") ∧"));
  put("raw17.parent_record_first",endpoint.body.includes("refine ⟨retained, ?_⟩"));
  put("raw17.same_count_j",norm(endpoint.body).includes("retained.2 k positiveK before i highExit count positive bounded walk nine"));
  put("raw17.same_exit_data",endpoint.body.includes("refine ⟨sameExit, data, ?_⟩"));
  put("raw17.count1_from_parent",norm(endpoint.body).includes("obtain ⟨countOne, profile⟩ := data.2 one ten"));
  put("raw17.derived_index",norm(endpoint.body).includes("have index : i + 2 * count = i + 2 := by omega"));
  put("raw17.actual_call",norm(endpoint.body).includes("(i + 2 * count) i k old before highExit index sameExit profile"));
  for(const f of["new_exit","new_count"])eq("raw17."+f,api.original17[f],false);
  eq("raw17.new_premises",api.original17.new_caller_premises,0);
  eq("pointwise.parent_and_guard",norm(data.body),"HighNinePositiveRHistoryData L W P J a r u v q h p g b c e f s count ∧ (u s = 1 → r s ≠ 10)");
  const copied=api.literal_actual_A_prefix,donor=P.apiDecl(input.parent_source,copied.donor_name,H.ident(input.parent_source).git_blob);
  const observedPrefix=donor.body.slice(donor.body.indexOf("  have aCell"),donor.body.indexOf("  have uPrevious"));
  eq("literal_A.prefix",observedPrefix,copied.body);eq("literal_A.identity",H.ident(observedPrefix),copied.identity);
  put("literal_A.selected",upper.body.includes(observedPrefix));eq("literal_A.inverse",inverse.literal_actual_A_prefix,copied);
  eq("literal_A.owner",copied.owner,H.ident(input.parent_source));
  const carry=api.supplied_and_used_contracts.find(d=>d.name==="EightSeventeenCarryData");
  let depth=0,start=0,fields=[];
  for(let k=0;k<carry.body.length;k++){const c=carry.body[k];if("([{⟨".includes(c))depth++;if(")]}⟩".includes(c))depth--;if(c==="∧"&&depth===0){fields.push(carry.body.slice(start,k).trim());start=k+1;}}
  fields.push(carry.body.slice(start).trim());
  eq("original_G5.conjunct24",fields[24],"g 5 = 9");eq("original_G6.conjunct31",fields[31],"g 6 = 9");
  const pat=actual.body.match(/rcases gFixed with\s*⟨([^⟩]+)⟩/);
  put("original_G.pattern_present",!!pat);
  if(pat){const ps=pat[1].split(",").map(x=>x.trim());eq("original_G.pattern_count",ps.length,33);eq("original_G.G5",ps[24],"gFive");eq("original_G.G6",ps[31],"gSix");eq("original_G.rest",ps[32],"_");}
  const spans=[
    ["same_parent_system","rcases old.1.1.1 with"],["same_RA_room","_positive, room"],
    ["original_low","have low : GrowingCoupledLowExit W P q h p g (3 + k) := highExit.2.1"],
    ["low_actual_g","have gLow : g (3 + k) ≤ 4 := low.1.1.1"],
    ["fixed_original_history","have gFixed := old.1.1"],
    ["internal_iTwo","have iTwo : 2 ≤ i := by omega"],
    ["internal_iFour","have iFour : 4 ≤ i := by"],
    ["boundary_i2","have jFive : 3 + k = 5 := by omega"],
    ["boundary_G5","have impossible : 9 ≤ 4 := by simpa only [jFive, gFive] using gLow"],
    ["boundary_i3","have jSix : 3 + k = 6 := by omega"],
    ["boundary_G6","have impossible : 9 ≤ 4 := by simpa only [jSix, gSix] using gLow"],
    ["s_positive","have sSix : 6 ≤ s := by omega"],
    ["original_before","have earlierNine := before (i - 4) (by omega)"],
    ["exact_before_index","have beforeIndex : 3 + (i - 4) = s - 3 := by omega"],
    ["same_G9","have earlierGNine : g (s - 3) = 9 := earlierNine.1.1.1"],
    ["same_context","rcases context with ⟨widthQ, aq, endQ, mapQ, coupled⟩"],
    ["same_H_P_maps","rcases coupled with ⟨ah, ap, _ag, endH, endP, _endG, mapH, mapP, _guard⟩"],
    ["actual_H_fold","folded_carry_transition h P (s - 2) (by omega) ah.2.2.2.1"],
    ["actual_P_fold","folded_carry_transition p P (s - 2) (by omega) ap.2.2.2.1"],
    ["current_H_ports","carry h (s - 2) = 0 ∧ carry h (P - (s - 2)) = 1"],
    ["current_P_ports","carry p (s - 2) = 0 ∧ carry p (P - (s - 2)) = 1"],
    ["actual_U_z","actual_ng_cell W u (s - 3) au endU (by omega)"],
    ["actual_U_z_inputs","uEarlier.1, uEarlier.2.1, uOrdinary, uEarlyBack"],
    ["actual_V14_Uback","v (s - 3) = 14 ∧ carry u (W - (s - 3)) = 1"],
    ["actual_V_z","actual_ng_cell W v (s - 3) av endV (by omega)"],
    ["actual_V_z_inputs","uPorts.1, uEarlier.2.2, vOrdinary, vEarlyBack"],
    ["actual_Q8_Vback","q (s - 3) = 8 ∧ carry v (W - (s - 3)) = 1"],
    ["actual_Q_z_fold","folded_carry_transition q W (s - 3) (by omega) aq.2.2.2.1"],
    ["Q_t_and_z_cuts","carry q (s - 2) = 0 ∧ carry q (W - (s - 3)) = 0"],
    ["actual_Q_w_quotients","folded_carry_transition q W (s - 4) (by omega) aq.2.2.2.1"],
    ["Q_w_true_reflection","rw [wNext, wReflected, qPorts.2] at qPrevious"],
    ["Q_z_actual_growing","actual_growing_eq W q (s - 3) aq endQ (by omega) (by omega)"],
    ["Q_z_true_shift","rw [zPrevious, zNext, mapQ (s - 3) (by omega), vPorts.1, qPorts.1, qPorts.2] at qEmitted"],
    ["H_remainder_lower","have hLower : 8 ≤ h (s - 3) := by have previousBack := qPrevious.2 omega"],
    ["actual_H_z","actual_ng_cell P h (s - 3) ah endH (by omega)"],
    ["actual_P_z","actual_ng_cell P p (s - 3) ap endP (by omega)"],
    ["P_true_outputG9","rw [zNext, mapP (s - 3) (by omega), earlierGNine, pPorts.1, pPorts.2] at pCell"],
    ["H_P_nine","h (s - 3) = 9 ∧ p (s - 3) = 9"],
    ["full_previous_flat","have previousFlat : FlatNineAt P h p g (s - 3)"],
    ["previous_band_original","⟨hpEarlier.1, hpEarlier.2, earlierNine.1.1, ?_, ?_, ?_, ?_⟩"],
    ["Q_w_modes","q (s - 4) = 1 ∨ q (s - 4) = 10"],
    ["Q_both_quotients","rcases qPrevious with ⟨previousLow, previousBack⟩"],
    ["U_w_actual","actual_ng_cell W u (s - 4) au endU (by omega)"],
    ["V_w_actual","actual_ng_cell W v (s - 4) av endV (by omega)"],
    ["U_w_shared_inlets","rw [wNext, mapU (s - 4) (by omega), uEarlier.2.1, uPorts.2] at uEarlierCell"],
    ["V_w_shared_inlets","rw [wNext, mapV (s - 4) (by omega), uEarlier.2.2, vPorts.2] at vEarlierCell"],
    ["Q1_actual_rejection","rcases qModes with qOne | qTen"],
    ["Q10_U1_V4","q (s - 4) = 10 ∧ u (s - 4) = 1 ∧ v (s - 4) = 4"],
    ["ordinaryUV11","carry u (s - 4) = 1 ∧ carry v (s - 4) = 1"],
    ["reflectedUV00","carry u (W - (s - 4)) = 0 ∧ carry v (W - (s - 4)) = 0"],
    ["R_w_actual","actual_ng_cell W r (s - 4) ar endR (by omega)"],
    ["R_w_shared_next","previousEntry.2.1, rEarlier.2.1, rEarlier.2.2"],
    ["R_w_ten_bits","r (s - 4) = 10 ∧ carry r (s - 4) = 1 ∧ carry r (W - (s - 4)) = 1"],
    ["retained_A_relation","simpa only [wNext] using earlierA"],
    ["same_A_upper","(s - 4) old (by omega) (by omega) rHere aHere"],
    ["same_previous_index","have previousIndex : s - 4 - 1 = s - 5 := by omega"],
    ["true_U_prior_quotient","folded_carry_transition u W (s - 5) (by omega) au.2.2.2.1"],
    ["true_U_outlet","rw [previousNext, previousEntry.2.2.2.1] at uPrior"],
    ["true_U_prior_bit","carry_bounded u W au.2.2.1 (s - 5) (by omega)"],
    ["U_previous_lower","have uPriorLower : 9 ≤ u (s - 5)"],
    ["R_previous_actual","actual_ng_cell W r (s - 5) ar endR (by omega)"],
    ["R_previous_shared_cuts","rw [previousNext, mapR (s - 5) (by omega), rHere.2.1, rHere.2.2] at rPrior"],
    ["R_lower14","have lower : 14 ≤ r (s - 5)"],
    ["A_prior_both_quotients","have previousLow := aPrevious.1 have previousBack := aPrevious.2"],
    ["A_previous_value","a (w - 1) = 3 + 9 * carry a w"],
    ["A_actual_prior","actual_prior_digit_bounds L W a r w widthA aa endA mapA positive room"],
    ["A_upper13","r (w - 1) ≤ 13"]
  ];
  for(const[id,span]of spans)put("actual_source."+id,norm(source).includes(norm(span)));
  const ordered=(id,body,left,right)=>put("ordering."+id,body.indexOf(left)>=0&&body.indexOf(right)>body.indexOf(left));
  ordered("iFour_before_before",actual.body,"have iFour","have earlierNine");
  ordered("sSix_before_cells",actual.body,"have sSix","have hCurrent");
  ordered("before_rewritten_before_G9",actual.body,"rw [beforeIndex] at earlierNine","have earlierGNine");
  ordered("same_room_before_cells",actual.body,"_positive, room","have hCurrent");
  ordered("current_H_P_before_previous",actual.body,"have pPorts","have hCell");
  ordered("U_z_before_V_z",actual.body,"have uPorts","have vCell");
  ordered("Q_cuts_before_growing",actual.body,"have qPorts","have qEmitted");
  ordered("Q_quotients_before_lower",actual.body,"have qPrevious","have hLower");
  ordered("H_lower_before_H_P",actual.body,"have hLower","have hpEarlier");
  ordered("H9_before_Q_modes",actual.body,"rw [previousFlat.1] at qEmitted","have qModes");
  ordered("actual_U_V_before_entry",actual.body,"have vEarlierCell","have previousEntry");
  ordered("actual_R_before_A_upper",actual.body,"have rHere","have upper");
  ordered("U_quotient_before_lower",actual.body,"have uPrior","have uPriorLower");
  ordered("U_lower_before_R_lower",actual.body,"have uPriorLower","have lower");
  ordered("actual_A_quotients_before_upper",upper.body,"have aPrevious","have prior");
  eq("before.original_call_count",(P.scanLean(actual.body).match(/\bbefore \(/g)||[]).length,1);
  eq("walk.no_replacement_walk",(P.scanLean(actual.body).match(/\bwalk \(/g)||[]).length,0);
  put("no_high_state_cast_at_w",!P.scanLean(actual.body).includes("HighDirectFlatUVTenAt W P q h p g u v (s - 4)"));
  put("no_flat_state_cast_at_w",!P.scanLean(actual.body).includes("FlatNineAt P h p g (s - 4)"));
  for(const bad of[/\bsorry\b/,/\badmit\b/,/\bby_contra\b/,/^axiom /m,/^import Mathlib/m,/\bnative_decide\b/,/\bunsafe\b/,/\bpartial\b/])put("syntax.forbidden."+bad.toString(),!bad.test(P.scanLean(source)));
  put("syntax.autoImplicit",source.includes("set_option autoImplicit false"));put("syntax.async",source.includes("set_option Elab.async false"));
  eq("source.imports",[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighNinePositiveRHistory"]);
  eq("source.queries",[...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),["HighNinePositiveRExcludedData","high_nine_positive_r_excluded_from_older_history"]);
  const namespace="Direct196Nongrowth.TwoEntryDirectFlatHighNinePositiveRExclusion";
  put("namespace.FlatNineAt",source.includes("open Direct196Nongrowth.TwoEntryTenContinuationTransportCore"));
  put("namespace.coupled",source.includes("open Direct196Nongrowth.TwoEntryCoupledNineBandCore"));
  for(const key of["public","full"]){const body=input[key],offset=body.lastIndexOf("open "+namespace);put("audit."+key+".own_namespace",offset>=0&&body.indexOf("example",offset)>offset);for(const[n,line]of(body.match(/^open .+$/gm)||[]).entries())put("audit."+key+".open."+n,/^open [A-Za-z0-9_.]+(?: [A-Za-z0-9_.]+)*(?: \([A-Za-z0-9_.]+(?: [A-Za-z0-9_.]+)*\))?$/.test(line));}
  for(const row of equations.linear_rearrangements)eq("symbolic."+row.id,row.left.map((x,n)=>x-row.right[n]),row.left_minus_right);
  eq("symbolic.chronology",equations.chronology.length,14);eq("symbolic.no_sweep",equations.no_scalar_sweep,true);
  eq("symbolic.no_free_bits",equations.no_independent_bits,true);eq("symbolic.no_high_cast",equations.no_high_phase_at_w,true);
  const pd=parse("parent_peer_decision"),pc=parse("parent_peer_complete"),pr=parse("parent_peer_receipt");
  for(const [field,key]of[["source","parent_source"],["public","parent_public"],["full","parent_full"],["api","parent_api"]])eq("parent_peer."+field,pc.selected[field],H.ident(input[key]));
  eq("parent_peer.receipt",ident(pr.complete),H.ident(input.parent_peer_complete));eq("parent_peer.decision",pc.decision,H.ident(input.parent_peer_decision));
  put("parent_peer.native_present",Object.prototype.hasOwnProperty.call(pd.execution,"native"));eq("parent_peer.native",pd.execution.native,false);
  put("parent_peer.uncompiled",pd.status.includes("UNCOMPILED"));eq("parent_peer.count",pc.counts.independent,2802);eq("parent_peer.failed",pc.counts.failed,0);
  for(const row of pc.records)for(const f of["bytes","sha256","git_blob"])eq("parent_peer.member."+row.path+"."+f,H.ident(row.body)[f],row.identity[f]);
  for(const[field,key]of[["decision","parent_peer_decision"],["complete","parent_peer_complete"],["receipt","parent_peer_receipt"]])eq("supply.parent_peer."+field,supply.parent_peer[field],H.ident(input[key]));
  eq("supply.parent_peer.source_unchanged",supply.parent_peer.source_unchanged,true);eq("supply.parent_peer.history_preserved",supply.parent_peer.inherited_construction_history_preserved,true);
  eq("supply.inputs",supply.raw17.exact_inputs,exactInputs);eq("supply.parent_first",supply.raw17.parent_first,true);
  for(const f of["fresh_row","fresh_exit","fresh_count","actual_wrapper","raw_FirstGReturn_PostReturn"])eq("supply."+f,supply.raw17[f],false);
  eq("supply.new_premises",supply.raw17.new_caller_premises,0);
  for(const f of["new_room_premise","new_entry_minimality","fixed_i"])eq("supply.room."+f,supply.room[f],false);
  eq("supply.Q18_import",supply.same_count.Q18_equality_import,false);eq("supply.new_count",supply.same_count.new_count,false);
  for(const r of supply.reused_contracts){const n=Number(r.api_pointer.split("/").pop()),d=api.supplied_and_used_contracts[n];eq("supply.contract."+r.qualified+".owner",r.owner,d.owner);eq("supply.contract."+r.qualified+".name",r.qualified,d.qualified);eq("supply.contract."+r.qualified+".args",r.args,d.args);}
  for(const f of["whole_high_Q9_exclusion","U11_exclusion","raw_FirstGReturn_PostReturn","new_actual_wrapper","new_entry_minimality","imported_Q18_equality","fixed_i"])eq("scope."+f,api.scope[f],false);
  eq("scope.native",api.native,false);put("scope.peer_pending",api.independent_review.startsWith("PENDING"));
  eq("topics.count",topics.count,topics.topics.length);eq("topics.expected",topics.count,42);
  put("history.native_present",Object.prototype.hasOwnProperty.call(history,"native"));eq("history.native",history.native,false);
  eq("history.proof_invocations",history.proof_invocations,0);eq("history.prior_mutations",history.prior_sources_modified,0);eq("history.source_edits",history.source_edits_after_publication,0);
  put("history.parent_peer",history.events.some(x=>x.event==="parent_peer_notification"&&x.additive===true));
  const passed=records.filter(x=>x.pass).length;
  return{schema:"p196.replayable_source_data_report.v1",status:passed===records.length?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"CHANGES_REQUESTED_SOURCE_DATA",selected_source:sourceId,total:records.length,passed,failed:records.length-passed,records,mathematical_topics:topics.count,execution:{cloud_javascript_source_data:true,lean:false,native:false,host:false,provider:false,ref:false,scalar_enumeration:false},qualification:"Whole identity/API/audit/inverse comparisons and exact actual-history source joins, plus two fixed coefficient identities. No Lean elaboration, independent mathematical verdict or native admission is asserted."};
}