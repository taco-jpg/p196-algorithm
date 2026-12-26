function buildBaseZeroIncoming(baseTwoBuilt,offsetTenHelper,pointExpansion){
  const module="P196.Direct196Nongrowth.ElevenFiveFourMirroredBaseZeroIncoming";
  const endpoint="physical_base_zero_incoming_rows";
  const eCases="(u=9 ∧ e=1 ∧ back=0 ∧ low=0) ∨\n"+
    "    (u=9 ∧ e=10 ∧ back=1 ∧ low=1) ∨\n"+
    "    (u=12 ∧ e=4 ∧ back=0 ∧ low=0) ∨\n"+
    "    (u=13 ∧ e=5 ∧ back=0 ∧ low=0) ∨\n"+
    "    (u=14 ∧ e=6 ∧ back=0 ∧ low=0)";
  const cases="(u=9 ∧ e=1 ∧ eb=0 ∧ el=0 ∧ a=1+9*back ∧ low=back) ∨\n"+
    "    (u=9 ∧ e=10 ∧ eb=1 ∧ el=1 ∧\n"+
    "      a=9 ∧ back=1 ∧ low=0 ∧ alpha=0 ∧ inner=1) ∨\n"+
    "    (u=12 ∧ e=4 ∧ eb=0 ∧ el=0 ∧ a=4+9*back ∧ low=back) ∨\n"+
    "    (u=13 ∧ e=5 ∧ eb=0 ∧ el=0 ∧ a=5+9*back ∧ low=back) ∨\n"+
    "    (u=14 ∧ e=6 ∧ eb=0 ∧ el=0 ∧ a=6+9*back ∧ low=back)";
  const copiedNames=baseTwoBuilt.privateNames.slice();
  const copiedHelpers={...baseTwoBuilt.copiedHelpers,base_three_thirteen_boundary:offsetTenHelper};
  copiedNames.push("base_three_thirteen_boundary");
  const helperText=copiedNames.map(n=>copiedHelpers[n].trimEnd()+"\n").join("\n");
  const newHelpers="private def BaseZeroECases (e u back low : Nat) : Prop :=\n    "+eCases+"\n\n"+
    "def BaseZeroIncomingCases (a e u eb el alpha inner back low : Nat) : Prop :=\n    "+cases+"\n\n"+String.raw`private theorem base_zero_e_cases
    (e u alpha inner back low : Nat)
    (hUpper : e≤10)
    (hAlpha : alpha≤1) (hInner : inner≤1)
    (hBack : back=(e+inner)/10) (hLow : low=(e+alpha)/10)
    (hBalance : e+back+8=u+10*low)
    (hCover : u=9 ∨ u=12 ∨ u=13 ∨ u=14) :
    BaseZeroECases e u back low := by
  unfold BaseZeroECases
  by_cases hSmall : e≤8
  · have hBDiv : (e+inner)/10=0 := Nat.div_eq_of_lt (by omega)
    have hLDiv : (e+alpha)/10=0 := Nat.div_eq_of_lt (by omega)
    have hb : back=0 := hBack.trans hBDiv
    have hl : low=0 := hLow.trans hLDiv
    rcases hCover with h9 | h12 | h13 | h14
    · exact Or.inl ⟨h9,by omega,hb,hl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h12,by omega,hb,hl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h13,by omega,hb,hl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h14,by omega,hb,hl⟩)))
  · by_cases hNine : e=9
    · have hb : back≤1 := by omega
      have hl : low≤1 := by omega
      rcases hCover with h9 | h12 | h13 | h14 <;> omega
    · have he : e=10 := by omega
      have hBDiv : (e+inner)/10=1 := by omega
      have hLDiv : (e+alpha)/10=1 := by omega
      have hb : back=1 := hBack.trans hBDiv
      have hl : low=1 := hLow.trans hLDiv
      have hu : u=9 := by omega
      exact Or.inr (Or.inl ⟨hu,he,hb,hl⟩)

private theorem base_zero_e_positive (e u back low : Nat)
    (hCases : BaseZeroECases e u back low) : 1≤e := by
  rcases hCases with h1 | h10 | h4 | h5 | h6 <;> omega

private theorem base_zero_complete_cases
    (a e u eb el alpha inner back low : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hInner : inner≤1)
    (hBack : back=(a+inner)/10) (hLow : low=(a+alpha)/10)
    (hBalance : a+back+0=e+10*low)
    (hCases : BaseZeroECases e u eb el) :
    BaseZeroIncomingCases a e u eb el alpha inner back low := by
  unfold BaseZeroIncomingCases
  rcases hCases with h1 | h10 | h4 | h5 | h6
  · have he : e=1 := h1.2.1
    have hBal : a+back=1+10*low := by omega
    have hA := incoming_a_base a alpha inner back low 1
      ha hAlpha hInner (by decide) (by decide) hBack hLow hBal
    exact Or.inl ⟨h1.1,he,h1.2.2.1,h1.2.2.2,hA⟩
  · have he : e=10 := h10.2.1
    have hBal : a+back+3=13+10*low := by omega
    have hA := base_three_thirteen_boundary a alpha inner back low
      ha hAlpha hInner hBack hLow hBal
    exact Or.inr (Or.inl ⟨h10.1,he,h10.2.2.1,h10.2.2.2,hA⟩)
  · have he : e=4 := h4.2.1
    have hBal : a+back=4+10*low := by omega
    have hA := incoming_a_base a alpha inner back low 4
      ha hAlpha hInner (by decide) (by decide) hBack hLow hBal
    exact Or.inr (Or.inr (Or.inl ⟨h4.1,he,h4.2.2.1,h4.2.2.2,hA⟩))
  · have he : e=5 := h5.2.1
    have hBal : a+back=5+10*low := by omega
    have hA := incoming_a_base a alpha inner back low 5
      ha hAlpha hInner (by decide) (by decide) hBack hLow hBal
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h5.1,he,h5.2.2.1,h5.2.2.2,hA⟩)))
  · have he : e=6 := h6.2.1
    have hBal : a+back=6+10*low := by omega
    have hA := incoming_a_base a alpha inner back low 6
      ha hAlpha hInner (by decide) (by decide) hBack hLow hBal
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h6.1,he,h6.2.2.1,h6.2.2.2,hA⟩)))
`;
  const oldHead=baseTwoBuilt.declaration.slice(0,baseTwoBuilt.declaration.indexOf("\n    let p :="));
  const head=oldHead.replace("physical_base_two_incoming_rows",endpoint).replace("(hAPrevious : a k=2+9*carry a (A-k))","(hAPrevious : a k=0+9*carry a (A-k))");
  const goal=baseTwoBuilt.goal.replace("e p≤12","e p≤10").replace("a p+beta+2=e p+10*low","a p+beta+0=e p+10*low").replace("BaseTwoIncomingCases","BaseZeroIncomingCases");
  const proof=String.raw`  let p := k+1
  have hpE : p<E := by dsimp [p]; omega
  have hpL : p<L := by omega
  have hRows := ElevenFiveFourMirroredEightOneIncoming.actual_reflected_mirrored_nine_rows
    u L p hu hpL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hQ9
  have hUCover : u p=9 ∨ u p=12 ∨ u p=13 ∨ u p=14 := by
    rcases hRows with h9 | h12 | h13 | h14
    · exact Or.inl h9.1
    · exact Or.inr (Or.inl h12.1)
    · exact Or.inr (Or.inr (Or.inl h13.1))
    · exact Or.inr (Or.inr (Or.inr h14.1))
  have hAData := regular_incoming_data a e A E k 0 ha hEA hag hae
    hRoom hAPrevious hALow
  obtain ⟨hA,hAlpha,hDelta,hBeta,hABack,hANext,hABalance⟩ := hAData
  have hEData := regular_incoming_data e u E L k 8 he hLE heg heu
    hpE hEPrevious hELow
  obtain ⟨hE,hEAlpha,hEDelta,hEBackBound,hEBack,hENext,hEBalance⟩ := hEData
  have hRange := regular_e_bounds (a p) (carry a (A-k))
    (carry a (A-p)) (carry a (p+1)) (e p) 0
    hAlpha hBeta hANext hABalance
  have hEUpper : e p≤10 := hRange.2
  have hECases := base_zero_e_cases (e p) (u p) (carry e (E-k))
    (carry e (E-(p+1))) (carry e (E-p)) (carry e (p+1))
    hEUpper hEAlpha hEDelta hEBack hENext hEBalance hUCover
  have hELower := base_zero_e_positive (e p) (u p)
    (carry e (E-p)) (carry e (p+1)) hECases
  have hACases := base_zero_complete_cases (a p) (e p) (u p)
    (carry e (E-p)) (carry e (p+1)) (carry a (A-k))
    (carry a (A-(p+1))) (carry a (A-p)) (carry a (p+1))
    hA hAlpha hDelta hABack hANext hABalance hECases
  exact ⟨hRows,hAlpha,hDelta,hBeta,hEAlpha,hEDelta,hELower,hEUpper,
    hABalance,hEBalance,hACases⟩`;
  const header="import P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming\n\n"+
    "/-! Complete matched-base-zero alternatives for both preceding E8/E17 modes at the SAME current Q9. The E10 opposite A9 cuts remain explicit. -/\n"+
    "namespace "+module+"\n"+
    "open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\n"+
    "open P196.Direct196Nongrowth.ElevenFiveFourMirroredNext\n"+
    "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
  const declaration=head+"\n"+goal+" := by\n";
  const source=header+helperText+"\n"+newHelpers+"\n"+declaration+proof+"\nend "+module+"\n\n#print axioms "+module+"."+endpoint+"\n";
  const replacements={a:"(a p)",e:"(e p)",u:"(u p)",eb:"(carry e (E-p))",el:"(carry e (p+1))",alpha:"alpha",inner:"delta",back:"beta",low:"low"};
  const fullCases=cases.replace(/\b(a|e|u|eb|el|alpha|inner|back|low)\b/g,k=>replacements[k]);
  const fullGoal=goal.replace("MirroredInletFourRows u L p","("+pointExpansion.trimEnd()+")").replace("BaseZeroIncomingCases (a p) (e p) (u p) (carry e (E-p))\n      (carry e (p+1)) alpha delta beta low","("+fullCases+")");
  const call=baseTwoBuilt.call;
  const auditHeader="import "+module+"\n"+
    "open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\n"+
    "open P196.Direct196Nongrowth.ElevenFiveFourMirroredNext\n"+
    "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
  const example=head.replace("theorem "+endpoint,"example")+"\n"+fullGoal+" := by\n"+
    "  simpa only [MirroredInletFourRows, "+module+".BaseZeroIncomingCases] using\n"+
    "    ("+module+"."+endpoint+" "+call+")\n";
  const audit=auditHeader+example+"\n#print axioms "+module+"."+endpoint+"\n";
  return {module,endpoint,source,audit,head,declaration,proof,goal,fullGoal,call,eCases,cases,fullCases,copiedNames,copiedHelpers,newHelpers,auditHeader,example};
}
