function buildBaseThreeIncoming(baseTwoBuilt,pointExpansion){
 const module="P196.Direct196Nongrowth.ElevenFiveFourMirroredBaseThreeIncoming",endpoint="physical_base_three_incoming_rows";
 const eCases=`(u=9 ∧ e=10 ∧ back=1 ∧ low=1) ∨
    (u=12 ∧ e=4 ∧ back=0 ∧ low=0) ∨
    (u=12 ∧ e=13 ∧ back=1 ∧ low=1) ∨
    (u=13 ∧ e=5 ∧ back=0 ∧ low=0) ∨
    (u=14 ∧ e=6 ∧ back=0 ∧ low=0)`;
 const cases=`(u=9 ∧ e=10 ∧ eb=1 ∧ el=1 ∧ a=7+9*back ∧ low=back) ∨
    (u=12 ∧ e=4 ∧ eb=0 ∧ el=0 ∧ a=1+9*back ∧ low=back) ∨
    (u=12 ∧ e=13 ∧ eb=1 ∧ el=1 ∧
      a=9 ∧ back=1 ∧ low=0 ∧ alpha=0 ∧ inner=1) ∨
    (u=13 ∧ e=5 ∧ eb=0 ∧ el=0 ∧ a=2+9*back ∧ low=back) ∨
    (u=14 ∧ e=6 ∧ eb=0 ∧ el=0 ∧ a=3+9*back ∧ low=back)`;
 const helperText=baseTwoBuilt.privateNames.map(n=>baseTwoBuilt.copiedHelpers[n]).join("\n")+"\n";
 const newHelpers=`private def BaseThreeECases (e u back low : Nat) : Prop :=
    ${eCases}

def BaseThreeIncomingCases (a e u eb el alpha inner back low : Nat) : Prop :=
    ${cases}

private theorem base_three_e_cases
    (e u alpha inner back low : Nat)
    (hLower : 2≤e) (hUpper : e≤13)
    (hAlpha : alpha≤1) (hInner : inner≤1)
    (hBack : back=(e+inner)/10) (hLow : low=(e+alpha)/10)
    (hBalance : e+back+8=u+10*low)
    (hCover : u=9 ∨ u=12 ∨ u=13 ∨ u=14) :
    BaseThreeECases e u back low := by
  unfold BaseThreeECases
  by_cases hSmall : e≤8
  · have hb : back=0 := by omega
    have hl : low=0 := by omega
    rcases hCover with h9 | h12 | h13 | h14
    · omega
    · exact Or.inr (Or.inl ⟨h12,by omega,hb,hl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h13,by omega,hb,hl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h14,by omega,hb,hl⟩)))
  · by_cases hNine : e=9
    · have hb : back≤1 := by omega
      have hl : low≤1 := by omega
      rcases hCover with h9 | h12 | h13 | h14 <;> omega
    · have hb : back=1 := by omega
      have hl : low=1 := by omega
      rcases hCover with h9 | h12 | h13 | h14
      · exact Or.inl ⟨h9,by omega,hb,hl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h12,by omega,hb,hl⟩))
      · omega
      · omega

private theorem base_three_thirteen_boundary
    (a alpha inner back low : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hInner : inner≤1)
    (hBack : back=(a+inner)/10) (hLow : low=(a+alpha)/10)
    (hBalance : a+back+3=13+10*low) :
    a=9 ∧ back=1 ∧ low=0 ∧ alpha=0 ∧ inner=1 := by
  by_cases hSmall : a≤8
  · have hb : back=0 := by omega
    have hl : low=0 := by omega
    omega
  · by_cases hNine : a=9
    · exact ⟨hNine,by omega,by omega,by omega,by omega⟩
    · have hb : back=1 := by omega
      have hl : low=1 := by omega
      omega

private theorem base_three_complete_cases
    (a e u eb el alpha inner back low : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hInner : inner≤1)
    (hBack : back=(a+inner)/10) (hLow : low=(a+alpha)/10)
    (hBalance : a+back+3=e+10*low)
    (hCases : BaseThreeECases e u eb el) :
    BaseThreeIncomingCases a e u eb el alpha inner back low := by
  unfold BaseThreeIncomingCases
  rcases hCases with h10 | h4 | h13 | h5 | h6
  · have he : e=10 := h10.2.1
    have hBal : a+back=7+10*low := by omega
    have hA := incoming_a_base a alpha inner back low 7
      ha hAlpha hInner (by decide) (by decide) hBack hLow hBal
    exact Or.inl ⟨h10.1,he,h10.2.2.1,h10.2.2.2,hA⟩
  · have he : e=4 := h4.2.1
    have hBal : a+back=1+10*low := by omega
    have hA := incoming_a_base a alpha inner back low 1
      ha hAlpha hInner (by decide) (by decide) hBack hLow hBal
    exact Or.inr (Or.inl ⟨h4.1,he,h4.2.2.1,h4.2.2.2,hA⟩)
  · have he : e=13 := h13.2.1
    have hBal : a+back+3=13+10*low := by omega
    have hA := base_three_thirteen_boundary a alpha inner back low
      ha hAlpha hInner hBack hLow hBal
    exact Or.inr (Or.inr (Or.inl ⟨h13.1,he,h13.2.2.1,h13.2.2.2,hA⟩))
  · have he : e=5 := h5.2.1
    have hBal : a+back=2+10*low := by omega
    have hA := incoming_a_base a alpha inner back low 2
      ha hAlpha hInner (by decide) (by decide) hBack hLow hBal
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h5.1,he,h5.2.2.1,h5.2.2.2,hA⟩)))
  · have he : e=6 := h6.2.1
    have hBal : a+back=3+10*low := by omega
    have hA := incoming_a_base a alpha inner back low 3
      ha hAlpha hInner (by decide) (by decide) hBack hLow hBal
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h6.1,he,h6.2.2.1,h6.2.2.2,hA⟩)))
`;
 const oldHead=baseTwoBuilt.declaration.slice(0,baseTwoBuilt.declaration.indexOf("\n    let p :="));
 const head=oldHead.replace("physical_base_two_incoming_rows",endpoint).replace("(hAPrevious : a k=2+9*carry a (A-k))","(hAPrevious : a k=3+9*carry a (A-k))");
 const goal=baseTwoBuilt.goal.replace("1≤e p ∧ e p≤12","2≤e p ∧ e p≤13").replace("a p+beta+2=e p+10*low","a p+beta+3=e p+10*low").replace("BaseTwoIncomingCases","BaseThreeIncomingCases");
 const proof=baseTwoBuilt.proof.replace("regular_incoming_data a e A E k 2","regular_incoming_data a e A E k 3").replace("(carry a (A-p)) (carry a (p+1)) (e p) 2","(carry a (A-p)) (carry a (p+1)) (e p) 3").replace("have hELower : 1≤e p","have hELower : 2≤e p").replace("have hEUpper : e p≤12","have hEUpper : e p≤13").replaceAll("base_two_e_cases","base_three_e_cases").replaceAll("base_two_complete_cases","base_three_complete_cases");
 const header=`import P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming

/-! Complete base-three alternatives for both preceding E8/E17 modes, with the SAME current Q9 and one-column room. The E13 opposite A9 cuts remain explicit. -/
namespace ${module}
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenFiveFourMirroredNext
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

`;
 const declaration=head+"\n"+goal+" := by\n";
 const source=header+helperText+"\n"+newHelpers+"\n"+declaration+proof+"\nend "+module+"\n\n#print axioms "+module+"."+endpoint+"\n";
 const replacements={a:"(a p)",e:"(e p)",u:"(u p)",eb:"(carry e (E-p))",el:"(carry e (p+1))",alpha:"alpha",inner:"delta",back:"beta",low:"low"};
 const fullCases=cases.replace(/\b(a|e|u|eb|el|alpha|inner|back|low)\b/g,k=>replacements[k]);
 const fullGoal=goal.replace("MirroredInletFourRows u L p","("+pointExpansion+")").replace("BaseThreeIncomingCases (a p) (e p) (u p) (carry e (E-p))\n      (carry e (p+1)) alpha delta beta low","("+fullCases+")");
 const call=baseTwoBuilt.call;
 const audit=`import ${module}
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenFiveFourMirroredNext
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

${head.replace("theorem "+endpoint,"example")}
${fullGoal} := by
  simpa only [MirroredInletFourRows, ${module}.BaseThreeIncomingCases] using
    (${module}.${endpoint} ${call})

#print axioms ${module}.${endpoint}
`;
 return{module,endpoint,source,audit,declaration,proof,goal,fullGoal,call,eCases,cases,fullCases,privateNames:baseTwoBuilt.privateNames,copiedHelpers:baseTwoBuilt.copiedHelpers,scope:{public_arguments:31,full_endpoints:1,source_only:true,new_scalar_searches:0,native_executions:0}};
}
