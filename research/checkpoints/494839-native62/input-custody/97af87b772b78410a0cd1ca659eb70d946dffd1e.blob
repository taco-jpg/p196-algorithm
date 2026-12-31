import Std

/-! Scalar head constraints for the SAME head7 source-port1 chain.
The excess13/source-following1 case is an explicit excluded premise,
to be discharged by the original literal terminal state.
No original-orbit conclusion is asserted by this scalar module.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics.B537SevenPositiveHeadScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem phase12_thirteen_upper
    (a s u b : Nat) (ha : a≤13) (hs : s≤1) (hu : u≤1)
    (hSource : (a+s)/10=1) (hExcess : ¬(a=13 ∧ s=1))
    (hMap : b=((a%10+(a+s)%10)+1)%10+
      (6+((a%10+(a+s)%10)+u)/10)) : b≤13 := by
  by_cases hThirteen : a=13
  · have hsZero : s=0 := by omega
    have huZero : (6+u)/10=0 := by omega
    have hb : b=13 := by
      simpa only [hThirteen,hsZero,Nat.reduceAdd,Nat.reduceMod,
        huZero,Nat.reduceDiv] using hMap
    omega
  · omega

private theorem phase14_thirteen_upper
    (b s u c : Nat) (hb : b≤13) (hs : s≤1) (hu : u≤1)
    (hSource : (b+s)/10=1)
    (hMap : c=((b%10+(b+s)%10)+1)%10+
      (4+((b%10+(b+s)%10)+u)/10)) : c≤12 := by
  omega

private theorem phase16_twelve_upper
    (c s u d : Nat) (hc : c≤12) (hs : s≤1) (hu : u≤1)
    (hSource : (c+s)/10=1)
    (hMap : d=((c%10+(c+s)%10)+1)%10+
      ((c%10+(c+s)%10)+u)/10) : d≤6 := by
  omega

private theorem phase18_six_positive_range
    (d s u e r : Nat) (hd : d≤6)
    (hs : s≤1) (hu : u≤1) (hr : r≤1)
    (hSource : (d+s)/10=0) (hTarget : (e+r)/10=1)
    (hMap : e=((d%10+(d+s)%10)+1)%10+
      (2+((d%10+(d+s)%10)+u)/10)) : 3≤d ∧ d≤4 := by
  have hCases : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 := by omega
  have hsCases : s=0 ∨ s=1 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases hsCases with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hMap hSource
  all_goals constructor <;> omega

private theorem phase16_three_four_preimage
    (c s u d : Nat) (hc : c≤12) (hs : s≤1) (hu : u≤1)
    (hSource : (c+s)/10=1) (hdLo : 3≤d) (hdHi : d≤4)
    (hMap : d=((c%10+(c+s)%10)+1)%10+
      ((c%10+(c+s)%10)+u)/10) : c=11 ∧ d=3+s := by
  have hCases : c=9 ∨ c=10 ∨ c=11 ∨ c=12 := by omega
  have hsCases : s=0 ∨ s=1 := by omega
  rcases hCases with rfl | rfl | rfl | rfl
  all_goals rcases hsCases with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hMap hSource
  all_goals constructor <;> omega

private theorem phase14_eleven_preimage
    (b s u : Nat) (hb : b≤13) (hs : s≤1) (hu : u≤1)
    (hSource : (b+s)/10=1)
    (hMap : 11=((b%10+(b+s)%10)+1)%10+
      (4+((b%10+(b+s)%10)+u)/10)) : b=13 ∧ s=0 := by
  have hCases : b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 := by omega
  have hsCases : s=0 ∨ s=1 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl
  all_goals rcases hsCases with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hMap hSource
  all_goals constructor <;> omega

private theorem phase12_thirteen_preimage
    (a s u : Nat) (ha : a≤13) (hs : s≤1) (hu : u≤1)
    (hSource : (a+s)/10=1)
    (hMap : 13=((a%10+(a+s)%10)+1)%10+
      (6+((a%10+(a+s)%10)+u)/10)) : a=13 ∧ s=0 := by
  have hCases : a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 := by omega
  have hsCases : s=0 ∨ s=1 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl
  all_goals rcases hsCases with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hMap hSource
  all_goals constructor <;> omega

theorem seven_positive_heads_before_phase18_image
    (a b c d e sa sb sc sd se ua ub uc ud : Nat)
    (ha : a≤13)
    (hsa : sa≤1) (hsb : sb≤1) (hsc : sc≤1) (hsd : sd≤1) (hse : se≤1)
    (hua : ua≤1) (hub : ub≤1) (huc : uc≤1) (hud : ud≤1)
    (hASource : (a+sa)/10=1)
    (hBSource : (b+sb)/10=1)
    (hCSource : (c+sc)/10=1)
    (hDSource : (d+sd)/10=0)
    (hESource : (e+se)/10=1)
    (hExcess : ¬(a=13 ∧ sa=1))
    (h12 : b=((a%10+(a+sa)%10)+1)%10+
      (6+((a%10+(a+sa)%10)+ua)/10))
    (h14 : c=((b%10+(b+sb)%10)+1)%10+
      (4+((b%10+(b+sb)%10)+ub)/10))
    (h16 : d=((c%10+(c+sc)%10)+1)%10+
      ((c%10+(c+sc)%10)+uc)/10)
    (h18 : e=((d%10+(d+sd)%10)+1)%10+
      (2+((d%10+(d+sd)%10)+ud)/10)) :
    a=13 ∧ sa=0 ∧ b=13 ∧ sb=0 ∧ c=11 ∧ d=3+sc ∧ 3≤d ∧ d≤4 := by
  have hb := phase12_thirteen_upper a sa ua b ha hsa hua hASource hExcess h12
  have hc := phase14_thirteen_upper b sb ub c hb hsb hub hBSource h14
  have hd := phase16_twelve_upper c sc uc d hc hsc huc hCSource h16
  have hRange := phase18_six_positive_range d sd ud e se
    hd hsd hud hse hDSource hESource h18
  obtain ⟨hcEleven,hDValue⟩ := phase16_three_four_preimage
    c sc uc d hc hsc huc hCSource hRange.1 hRange.2 h16
  have hElevenMap : 11=((b%10+(b+sb)%10)+1)%10+
      (4+((b%10+(b+sb)%10)+ub)/10) := by
    simpa only [hcEleven] using h14
  obtain ⟨hbThirteen,hsbZero⟩ :=
    phase14_eleven_preimage b sb ub hb hsb hub hBSource hElevenMap
  have hThirteenMap : 13=((a%10+(a+sa)%10)+1)%10+
      (6+((a%10+(a+sa)%10)+ua)/10) := by
    simpa only [hbThirteen] using h12
  obtain ⟨haThirteen,hsaZero⟩ :=
    phase12_thirteen_preimage a sa ua ha hsa hua hASource hThirteenMap
  exact ⟨haThirteen,hsaZero,hbThirteen,hsbZero,hcEleven,hDValue,hRange.1,hRange.2⟩

#print axioms phase12_thirteen_upper
#print axioms phase14_thirteen_upper
#print axioms phase16_twelve_upper
#print axioms phase18_six_positive_range
#print axioms phase16_three_four_preimage
#print axioms phase14_eleven_preimage
#print axioms phase12_thirteen_preimage
#print axioms seven_positive_heads_before_phase18_image
end UniformCapLeftTailDynamics.B537SevenPositiveHeadScalar
