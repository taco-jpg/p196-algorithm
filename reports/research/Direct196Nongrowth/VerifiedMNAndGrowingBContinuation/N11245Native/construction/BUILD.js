function build(input){
 const module=input.module,donor=input.donor.raw,outer=input.outerDonor.raw;
 function decl(src,name,kind="theorem"){
  const marker="private "+kind+" "+name,s=src.indexOf(marker);
  if(s<0)throw Error("Missing "+marker);
  const m=/\n(?:private (?:theorem|def) |theorem |def |#print |end )/.exec(src.slice(s+marker.length));
  return src.slice(s,m?s+marker.length+m.index:src.length).trimEnd()+"\n";
 }
 const names=["fringe_carry_equations","canonical_next_map","bit_one","one_step_clock",
 "growing_balance","scalar_growing_four_after_thirteen","scalar_growing_small_offset",
 "scalar_phase_order","cancel_zero_phase"];
 const literals=names.map(name=>({name,donor:input.donor.pin.git_blob,raw:decl(donor,name)}));
 for(const [name,kind]of [["OuterCell","def"],["actual_outer_cell","theorem"],["outer1","theorem"]])
  literals.push({name,donor:input.outerDonor.pin.git_blob,raw:decl(outer,name,kind)});
 const ledger=[];
 function rep(s,a,b){
  if(s.split(a).length!==2)throw Error("Replacement occurrence "+a);
  ledger.push({before:a,after:b});return s.replace(a,b);
 }
 let width=decl(donor,"output_width");
 for(const [a,b]of [["h0 : q 0 = 2","h0 : q 0 = 1"],["h1 : q 1 = 2","h1 : q 1 = 1"],["h2 : q 2 = 4","h2 : q 2 = 2"],["h3 : q 3 = 8","h3 : q 3 = 4"],["h4 : q 4 = 11","h4 : q 4 = 5"]])width=rep(width,a,b);
 const fullGrowing=decl(donor,"growing_ports");
 let body=fullGrowing.slice(fullGrowing.indexOf(" := by\n")+" := by\n".length);
 if(!body)throw Error("Missing body");
 const start=body.indexOf("  have hDiv0"),end=body.indexOf("  have hDiv1");
 const oldOuter=body.slice(start,end);
 body=rep(body,oldOuter,String.raw`  obtain ⟨hQ0,hLow1⟩ := outer1 (q 0) (carry q 1) (carry q (N-1))
    (by simpa only [h0] using actual_outer_cell q N hq hGrow)
`);
 body=rep(body,"cancel_outer_eleven","cancel_outer_ten");
 for(let i=2;i<=4;i++){
  const old=i===4?7:4,now=i===4?3:2;
  body=rep(body,"hEq"+i+"' : "+old+" + 10","hEq"+i+"' : "+now+" + 10");
  body=rep(body,(i===2?"cancel_zero_phase":"cancel_base_four")+" "+old+" (q "+i+")",
      (i===2?"cancel_zero_phase":"cancel_base_two")+" "+now+" (q "+i+")");
  body=rep(body,"    "+old+" (q "+i+") (carry q "+(i+1)+")","    "+now+" (q "+i+") (carry q "+(i+1)+")");
 }
 const gr=(q,N)=>q+" 0 = 10 ∧ "+q+" 1 = 9 * carry "+q+" 2 ∧\n"+
 "      "+q+" 2 = 2 + 9 * carry "+q+" 3 ∧ "+q+" 3 = 2 + 9 * carry "+q+" 4 ∧\n"+
 "      "+q+" 4 = 3 + 9 * carry "+q+" 5 ∧ carry "+q+" 1 = 1 ∧\n"+
 "      backCarry "+q+" "+N+" 1 = carry "+q+" 2 ∧ backCarry "+q+" "+N+" 2 = carry "+q+" 3 ∧\n"+
 "      backCarry "+q+" "+N+" 3 = carry "+q+" 4 ∧ backCarry "+q+" "+N+" 4 = carry "+q+" 5 ∧\n"+
 "      carry "+q+" 2 ≤ carry "+q+" 3 ∧ carry "+q+" 2 ≤ 1 ∧ carry "+q+" 3 ≤ 1 ∧\n"+
 "      carry "+q+" 4 ≤ 1 ∧ carry "+q+" 5 ≤ 1 ∧ backCarry "+q+" "+N+" 5 ≤ 1";
 const inlet=String.raw` (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N)`;
 const outs=String.raw`
    (h0 : nextColumns q N 0 = 1) (h1 : nextColumns q N 1 = 1)
    (h2 : nextColumns q N 2 = 2) (h3 : nextColumns q N 3 = 4)
    (h4 : nextColumns q N 4 = 5)`;
 const scalars=String.raw`
private theorem cancel_outer_ten (x c b : Nat)
    (he : 1 + 10 * (c + 1) = x + 10 + 1 + b) :
    10 * c = x + b := by
  omega

private theorem cancel_base_two (s x c h b : Nat)
    (he : (s + 2) + 10 * (c + h) = x + (2 + 9 * h) + h + b) :
    s + 10 * c = x + b := by
  omega
`;
 const physicalName="n_11245_predecessor_profiles";
 const physicalType=inlet+outs+" :\n    carry q N = 1 ∧ "+gr("q","N");
 const physicalBody=String.raw`  have hGrow : carry q N = 1 := by
    apply bit_one (carry q N) (carry_bounded q N hq.2.2.1 N (Nat.le_refl N))
    intro hZero
    have hLower := DecimalPrefixObstruction.no_overflow_outer_ge_two q N hq hZero
    rw [h0] at hLower
    omega
  exact ⟨hGrow,growing_ports q N hq hN hGrow h0 h1 h2 h3 h4⟩
`;
 const actualName="n_11245_same_predecessor";
 const actualType=String.raw`
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (p m : Nat → Nat) (P M : Nat)
    (hp : Canonical (orbit n (t - 1)) p P)
    (hm : Canonical (orbit n t) m M) (hM : 5 ≤ M)
    (hWord : columnSum m M 0 = 1 ∧ columnSum m M 1 = 1 ∧
      columnSum m M 2 = 2 ∧ columnSum m M 3 = 4 ∧ columnSum m M 4 = 5) :
    9 ≤ M ∧ 8 ≤ P ∧ carry (columnSum p P) P = 1 ∧ P + 1 = M ∧
      nextWidth (columnSum p P) P = M ∧
      (∀ i, i < M → nextColumns (columnSum p P) P i = columnSum m M i) ∧
      `+gr("(columnSum p P)","P");
 const actualBody=String.raw`  have _positiveSeed : 0 < n := hn
  obtain ⟨h0,h1,h2,h3,h4⟩ := hWord
  have hmNext : Canonical (orbit n ((t - 1) + 1)) m M := by
    rw [one_step_clock t ht]
    exact hm
  obtain ⟨hWidth,hMap⟩ := canonical_next_map n (t - 1) p m P M hp hmNext
  have hpA : Admissible P (columnSum p P) :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) p P hp
  have hmA : Admissible M (columnSum m M) :=
    NormalizationBridge.canonical_admissible (orbit n t) m M hm
  have hM9 := output_width (columnSum m M) M hmA hM h0 h1 h2 h3 h4
  have hP8 : 8 ≤ P := by
    unfold nextWidth at hWidth
    split at hWidth <;> omega
  have hP5 : 5 ≤ P := Nat.le_trans (by decide : 5 ≤ 8) hP8
  have hOut0 := (hMap 0 (Nat.lt_of_lt_of_le (by decide : 0 < 5) hM)).trans h0
  have hOut1 := (hMap 1 (Nat.lt_of_lt_of_le (by decide : 1 < 5) hM)).trans h1
  have hOut2 := (hMap 2 (Nat.lt_of_lt_of_le (by decide : 2 < 5) hM)).trans h2
  have hOut3 := (hMap 3 (Nat.lt_of_lt_of_le (by decide : 3 < 5) hM)).trans h3
  have hOut4 := (hMap 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hM)).trans h4
  have hPorts := n_11245_predecessor_profiles (columnSum p P) P hpA hP5
    hOut0 hOut1 hOut2 hOut3 hOut4
  have hLarger : P + 1 = M := by
    simpa only [nextWidth,hPorts.1,if_neg,Nat.one_ne_zero] using hWidth
  exact ⟨hM9,hP8,hPorts.1,hLarger,hWidth,hMap,hPorts.2⟩
`;
 const header="import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction\n\n"+
 "/-!\nSOURCE_ONLY_UNCOMPILED at construction.\n"+
 "SAME-predecessor classification of the supplied canonical [1,1,2,4,5] row.\n"+
 "Existing no_overflow_outer_ge_two excludes the nongrowing phase. Literal old outer-one\n"+
 "cells give the leading coefficient10. All growing binary phases and the inner reflected\n"+
 "bit remain explicit; no inverse/rank enumeration or additional caller premise is used.\n-/\n"+
 "namespace "+module+"\n"+
 "open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization\n"+
 "set_option autoImplicit false\nset_option Elab.async false\n\n";
 const source=header+literals.map(x=>x.raw).join("\n")+"\n"+scalars+"\n"+width+"\n"+
 "private theorem growing_ports"+inlet+" (hGrow : carry q N = 1)"+outs+" :\n    "+gr("q","N")+" := by\n"+body+"\n"+
 "theorem "+physicalName+physicalType+" := by\n"+physicalBody+"\n"+
 "theorem "+actualName+actualType+" := by\n"+actualBody+"\n"+
 "#print axioms "+physicalName+"\n#print axioms "+actualName+"\nend "+module+"\n";
 const audit="import "+module+"\n"+
 "open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization\n"+
 "open "+module+"\nset_option autoImplicit false\nset_option Elab.async false\n\n"+
 "example"+physicalType+" :=\n  "+physicalName+" q N hq hN h0 h1 h2 h3 h4\n\n"+
 "example"+actualType+" :=\n  "+actualName+" n t hn ht p m P M hp hm hM hWord\n\n"+
 "#print axioms "+physicalName+"\n#print axioms "+actualName+"\n";
 return {module,source,audit,literalHelpers:literals,newAffineHelpers:2,constructionLedger:ledger,
 endpoints:[{name:physicalName,arity:9,type:physicalType},{name:actualName,arity:12,type:actualType}],
 prior_proof_replays:0,inverse_calls:0,rank_calls:0};
}
