function buildBaseTwoIncoming(baseBuilt,copiedHelpers,incomingABase,pointExpansion){
 const module="P196.Direct196Nongrowth.ElevenFiveFourMirroredBaseTwoIncoming",endpoint="physical_base_two_incoming_rows";
 const privateNames=["back_equation","growth_identity","shifted_balance","incoming_column_balance","regular_incoming_data"];
 function extract(name){const start=baseBuilt.source.indexOf("private theorem "+name+" ");if(start<0)throw Error("Missing private helper "+name);const suffix=baseBuilt.source.slice(start+1),m=suffix.search(/\n(?:private theorem|theorem|def) /);return m<0?baseBuilt.source.slice(start):baseBuilt.source.slice(start,start+1+m);}
 const helpers=privateNames.map(n=>copiedHelpers[n]).join("\n")+"\n"+extract("regular_e_bounds")+"\n"+incomingABase+"\n";
 const eCases=`(u=9 ∧ e=1 ∧ back=0 ∧ low=0) ∨
    (u=9 ∧ e=10 ∧ back=1 ∧ low=1) ∨
    (u=12 ∧ e=4 ∧ back=0 ∧ low=0) ∨
    (u=13 ∧ e=5 ∧ back=0 ∧ low=0) ∨
    (u=14 ∧ e=6 ∧ back=0 ∧ low=0)`;
 const cases=`(u=9 ∧ e=1 ∧ eb=0 ∧ el=0 ∧
      a=9 ∧ back=0 ∧ low=1 ∧ alpha=1 ∧ inner=0) ∨
    (u=9 ∧ e=10 ∧ eb=1 ∧ el=1 ∧ a=8+9*back ∧ low=back) ∨
    (u=12 ∧ e=4 ∧ eb=0 ∧ el=0 ∧ a=2+9*back ∧ low=back) ∨
    (u=13 ∧ e=5 ∧ eb=0 ∧ el=0 ∧ a=3+9*back ∧ low=back) ∨
    (u=14 ∧ e=6 ∧ eb=0 ∧ el=0 ∧ a=4+9*back ∧ low=back)`;
 const newHelpers=`private def BaseTwoECases (e u back low : Nat) : Prop :=
    ${eCases}

def BaseTwoIncomingCases (a e u eb el alpha inner back low : Nat) : Prop :=
    ${cases}

private theorem base_two_e_cases
    (e u alpha inner back low : Nat)
    (hLower : 1≤e) (hUpper : e≤12)
    (hAlpha : alpha≤1) (hInner : inner≤1)
    (hBack : back=(e+inner)/10) (hLow : low=(e+alpha)/10)
    (hBalance : e+back+8=u+10*low)
    (hCover : u=9 ∨ u=12 ∨ u=13 ∨ u=14) :
    BaseTwoECases e u back low := by
  unfold BaseTwoECases
  by_cases hSmall : e≤8
  · have hb : back=0 := by omega
    have hl : low=0 := by omega
    rcases hCover with h9 | h12 | h13 | h14
    · exact Or.inl ⟨h9,by omega,hb,hl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h12,by omega,hb,hl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h13,by omega,hb,hl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h14,by omega,hb,hl⟩)))
  · by_cases hNine : e=9
    · have hb : back≤1 := by omega
      have hl : low≤1 := by omega
      rcases hCover with h9 | h12 | h13 | h14 <;> omega
    · have hb : back=1 := by omega
      have hl : low=1 := by omega
      rcases hCover with h9 | h12 | h13 | h14
      · exact Or.inr (Or.inl ⟨h9,by omega,hb,hl⟩)
      · omega
      · omega
      · omega

private theorem base_two_one_boundary
    (a alpha inner back low : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hInner : inner≤1)
    (hBack : back=(a+inner)/10) (hLow : low=(a+alpha)/10)
    (hBalance : a+back+2=1+10*low) :
    a=9 ∧ back=0 ∧ low=1 ∧ alpha=1 ∧ inner=0 := by
  by_cases hSmall : a≤8
  · have hb : back=0 := by omega
    have hl : low=0 := by omega
    omega
  · by_cases hNine : a=9
    · exact ⟨hNine,by omega,by omega,by omega,by omega⟩
    · have hb : back=1 := by omega
      have hl : low=1 := by omega
      omega

private theorem base_two_complete_cases
    (a e u eb el alpha inner back low : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hInner : inner≤1)
    (hBack : back=(a+inner)/10) (hLow : low=(a+alpha)/10)
    (hBalance : a+back+2=e+10*low)
    (hCases : BaseTwoECases e u eb el) :
    BaseTwoIncomingCases a e u eb el alpha inner back low := by
  unfold BaseTwoIncomingCases
  rcases hCases with h1 | h10 | h4 | h5 | h6
  · have he : e=1 := h1.2.1
    have hBal : a+back+2=1+10*low := by omega
    have hA := base_two_one_boundary a alpha inner back low
      ha hAlpha hInner hBack hLow hBal
    exact Or.inl ⟨h1.1,he,h1.2.2.1,h1.2.2.2,hA⟩
  · have he : e=10 := h10.2.1
    have hBal : a+back=8+10*low := by omega
    have hA := incoming_a_base a alpha inner back low 8
      ha hAlpha hInner (by decide) (by decide) hBack hLow hBal
    exact Or.inr (Or.inl ⟨h10.1,he,h10.2.2.1,h10.2.2.2,hA⟩)
  · have he : e=4 := h4.2.1
    have hBal : a+back=2+10*low := by omega
    have hA := incoming_a_base a alpha inner back low 2
      ha hAlpha hInner (by decide) (by decide) hBack hLow hBal
    exact Or.inr (Or.inr (Or.inl ⟨h4.1,he,h4.2.2.1,h4.2.2.2,hA⟩))
  · have he : e=5 := h5.2.1
    have hBal : a+back=3+10*low := by omega
    have hA := incoming_a_base a alpha inner back low 3
      ha hAlpha hInner (by decide) (by decide) hBack hLow hBal
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h5.1,he,h5.2.2.1,h5.2.2.2,hA⟩)))
  · have he : e=6 := h6.2.1
    have hBal : a+back=4+10*low := by omega
    have hA := incoming_a_base a alpha inner back low 4
      ha hAlpha hInner (by decide) (by decide) hBack hLow hBal
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h6.1,he,h6.2.2.1,h6.2.2.2,hA⟩)))
`;
 const oldHead=baseBuilt.declaration.slice(0,baseBuilt.declaration.indexOf("\n    let p :="));
 let head=oldHead.replace("physical_bounded_base_incoming_rows",endpoint).replace("(A E L k base : Nat)","(A E L k : Nat)").replace("(hRoom : k+1<A) (hBase : 4≤base ∧ base≤9)","(hRoom : k+1<A)").replace("(hAPrevious : a k=base+9*carry a (A-k))","(hAPrevious : a k=2+9*carry a (A-k))");
 if(head===oldHead||head.includes("hBase")||head.includes(" base "))throw Error("Incomplete fixed-base header");
 const goal=`    let p := k+1
    let alpha := carry a (A-k)
    let delta := carry a (A-(p+1))
    let beta := carry a (A-p)
    let low := carry a (p+1)
    MirroredInletFourRows u L p ∧
    alpha≤1 ∧ delta≤1 ∧ beta≤1 ∧
    carry e (E-k)≤1 ∧ carry e (E-(p+1))≤1 ∧
    1≤e p ∧ e p≤12 ∧
    a p+beta+2=e p+10*low ∧
    e p+carry e (E-p)+8=u p+10*carry e (p+1) ∧
    BaseTwoIncomingCases (a p) (e p) (u p) (carry e (E-p))
      (carry e (p+1)) alpha delta beta low`;
 const proof=`  let p := k+1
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
  have hAData := regular_incoming_data a e A E k 2 ha hEA hag hae
    hRoom hAPrevious hALow
  obtain ⟨hA,hAlpha,hDelta,hBeta,hABack,hANext,hABalance⟩ := hAData
  have hEData := regular_incoming_data e u E L k 8 he hLE heg heu
    hpE hEPrevious hELow
  obtain ⟨hE,hEAlpha,hEDelta,hEBackBound,hEBack,hENext,hEBalance⟩ := hEData
  have hRange := regular_e_bounds (a p) (carry a (A-k))
    (carry a (A-p)) (carry a (p+1)) (e p) 2
    hAlpha hBeta hANext hABalance
  have hELower : 1≤e p := by
    have hLower := hRange.1
    omega
  have hEUpper : e p≤12 := hRange.2
  have hECases := base_two_e_cases (e p) (u p) (carry e (E-k))
    (carry e (E-(p+1))) (carry e (E-p)) (carry e (p+1))
    hELower hEUpper hEAlpha hEDelta hEBack hENext hEBalance hUCover
  have hACases := base_two_complete_cases (a p) (e p) (u p)
    (carry e (E-p)) (carry e (p+1)) (carry a (A-k))
    (carry a (A-(p+1))) (carry a (A-p)) (carry a (p+1))
    hA hAlpha hDelta hABack hANext hABalance hECases
  exact ⟨hRows,hAlpha,hDelta,hBeta,hEAlpha,hEDelta,hELower,hEUpper,
    hABalance,hEBalance,hACases⟩
`;
 const header=`import P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming

/-! Complete terminal base-two alternatives with SAME current Q9 and one-column room. Both U9 branches and the opposite A9 cuts are retained. -/
namespace ${module}
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenFiveFourMirroredNext
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

`;
 const declaration=head+"\n"+goal+" := by\n";
 const source=header+helpers+"\n"+newHelpers+"\n"+declaration+proof+"\nend "+module+"\n\n#print axioms "+module+"."+endpoint+"\n";
 const replacements={a:"(a p)",e:"(e p)",u:"(u p)",eb:"(carry e (E-p))",el:"(carry e (p+1))",alpha:"alpha",inner:"delta",back:"beta",low:"low"};
 const fullCases=cases.replace(/\b(a|e|u|eb|el|alpha|inner|back|low)\b/g,k=>replacements[k]);
 const fullGoal=goal.replace("MirroredInletFourRows u L p","("+pointExpansion+")").replace("BaseTwoIncomingCases (a p) (e p) (u p) (carry e (E-p))\n      (carry e (p+1)) alpha delta beta low","("+fullCases+")");
 const call="a e u A E L k ha he hu hEA hLE hag heg hae heu hRoom hAPrevious hALow hEPrevious hELow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hQ9";
 const audit=`import ${module}
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenFiveFourMirroredNext
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

${head.replace("theorem "+endpoint,"example")}
${fullGoal} := by
  simpa only [MirroredInletFourRows, ${module}.BaseTwoIncomingCases] using
    (${module}.${endpoint} ${call})

#print axioms ${module}.${endpoint}
`;
 return{module,endpoint,source,audit,declaration,proof,goal,fullGoal,call,privateNames:[...privateNames,"regular_e_bounds","incoming_a_base"],eCases,cases,fullCases,copiedHelpers:{...copiedHelpers,regular_e_bounds:extract("regular_e_bounds"),incoming_a_base:incomingABase},scope:{public_arguments:31,full_endpoints:1,source_only:true,new_scalar_searches:0,native_executions:0}};
}
