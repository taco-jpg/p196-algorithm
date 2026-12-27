import P196.UniformCapGluing.RightPhaseSixtyPrefix20ThirdCut
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original moving75 forces head16. The original stationary edges then select
heads at phases69,70,71,74 and a correlated phase69 second-coefficient bound.
Six complete support declarations are reused verbatim with zero new credit.
No phase rotation, fixed width, actual196 entry or cap witness is asserted.
-/
namespace N76RightPhaseSixtyNineHeadSelection
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightHighPairProjection N76RightLowJointProjection
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem high_arithmetic (u a b y z : Nat)
    (h : LocalEdge true false u a b y z) :
    ∃ k : Nat, k≤1 ∧
      y=(a+u/10)%10+(u+(a+(b+k)/10)/10)%10 ∧
      z=(b+(a+u/10)/10)%10+(a+(b+k)/10)%10 := by
  rcases h with ⟨e,k,_he,hk,_hm,hs⟩
  change some ((a+u/10)%10+(u+(a+(b+k)/10)/10)%10,
    (b+(a+u/10)/10)%10+(a+(b+k)/10)%10)=some (y,z) at hs
  have hp := Option.some.inj hs
  exact ⟨k,hk,(congrArg Prod.fst hp).symm,(congrArg Prod.snd hp).symm⟩

private theorem low_arithmetic_with_collar (u a b y z : Nat)
    (h : LocalEdge false false u a b y z) :
    ∃ k : Nat, k≤1 ∧
      y=(a+u/10)%10+(a+(b+k)/10)%10 ∧
      z=(b+(a+u/10)/10)%10+(b+k)%10 ∧
      (u+(a+(b+k)/10)/10)%10=(u+u/10)%10 := by
  rcases h with ⟨e,k,_he,hk,_hm,hs⟩
  by_cases hc : (u+(a+(b+k)/10)/10)%10=(u+u/10)%10
  · have hp :
        (a+u/10)%10+(a+(b+k)/10)%10=y ∧
        (b+(a+u/10)/10)%10+(b+k)%10=z := by
      simpa [localStep,hc] using hs
    exact ⟨k,hk,hp.1.symm,hp.2.symm,hc⟩
  · simp [localStep,hc] at hs

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

private theorem moving45_head (a b y z : Nat)
    (au : a≤18) (bu : b≤18)
    (h : LocalEdge false true 16 a b y z) : a=16 := by
  rcases h with ⟨e,k,he,hk,_hm,hs⟩
  have inner : (e+k)/10≤1 := by omega
  have middle : (b+(e+k)/10)/10≤1 := by omega
  have outer : (a+(b+(e+k)/10)/10)/10≤1 := by omega
  have collar : (16+(a+(b+(e+k)/10)/10)/10)%10=7 := by
    by_cases hc : (16+(a+(b+(e+k)/10)/10)/10)%10=7
    · exact hc
    · simp [localStep,hc] at hs
  have first : (a+1)%10+(a+(b+(e+k)/10)/10)%10=14 := by
    by_cases hf : (a+1)%10+(a+(b+(e+k)/10)/10)%10=14
    · exact hf
    · simp [localStep,collar,hf] at hs
  omega

/-- Every original phase69/70/71 strip satisfies the displayed head selection. -/
theorem prefix_orbit_phase69_70_71_head_selection
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B) :
    (((A (69 : Fin 228) : Nat)=12 ∨ (A 69 : Nat)=13) ∧ (B 69 : Nat)≤9 ∨
      ((A (69 : Fin 228) : Nat)=16 ∨ (A 69 : Nat)=17) ∧ 9≤(B 69 : Nat)) ∧
    ((A (70 : Fin 228) : Nat)=5 ∨ (A 70 : Nat)=7 ∨
      (A 70 : Nat)=14 ∨ (A 70 : Nat)=16) ∧
    ((A (71 : Fin 228) : Nat)=10 ∨ (A 71 : Nat)=12) ∧
    ((A (74 : Fin 228) : Nat)=8 ∨ (A 74 : Nat)=17) := by
  have a75 : (A (75 : Fin 228) : Nat)=16 := by
    have e75 := h (75 : Fin 228)
    change LocalEdge false true 16 (A 75) (B 75) (A 76) (B 76) at e75
    exact moving45_head _ _ _ _ (Nat.le_of_lt_succ (A 75).isLt)
      (Nat.le_of_lt_succ (B 75).isLt) e75
  have a74 : (A (74 : Fin 228) : Nat)=8 ∨ (A 74 : Nat)=17 := by
    have e74 := h (74 : Fin 228)
    change LocalEdge true false 8 (A 74) (B 74) (A 75) (B 75) at e74
    obtain ⟨k74,hk74,first74,_second74⟩ := high_arithmetic 8 _ _ _ _ e74
    have a74bound : (A (74 : Fin 228) : Nat)≤18 := Nat.le_of_lt_succ (A 74).isLt
    have b74bound : (B (74 : Fin 228) : Nat)≤18 := Nat.le_of_lt_succ (B 74).isLt
    have q74 : ((B 74 : Nat)+k74)/10=0 ∨ ((B 74 : Nat)+k74)/10=1 := by omega
    have casesA74 : (A (74 : Fin 228) : Nat)=0 ∨ (A (74 : Fin 228) : Nat)=1 ∨ (A (74 : Fin 228) : Nat)=2 ∨ (A (74 : Fin 228) : Nat)=3 ∨
        (A (74 : Fin 228) : Nat)=4 ∨ (A (74 : Fin 228) : Nat)=5 ∨ (A (74 : Fin 228) : Nat)=6 ∨ (A (74 : Fin 228) : Nat)=7 ∨
        (A (74 : Fin 228) : Nat)=8 ∨ (A (74 : Fin 228) : Nat)=9 ∨ (A (74 : Fin 228) : Nat)=10 ∨ (A (74 : Fin 228) : Nat)=11 ∨
        (A (74 : Fin 228) : Nat)=12 ∨ (A (74 : Fin 228) : Nat)=13 ∨ (A (74 : Fin 228) : Nat)=14 ∨ (A (74 : Fin 228) : Nat)=15 ∨
        (A (74 : Fin 228) : Nat)=16 ∨ (A (74 : Fin 228) : Nat)=17 ∨ (A (74 : Fin 228) : Nat)=18 := by omega
    rcases casesA74 with a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a <;>
      rcases q74 with q|q <;>
        simp only [a,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first74 <;> omega
  have a73 : (A (73 : Fin 228) : Nat)=4 ∨ (A 73 : Nat)=8 := by
    have e73 := h (73 : Fin 228)
    change LocalEdge false false 4 (A 73) (B 73) (A 74) (B 74) at e73
    obtain ⟨k73,hk73,first73,_second73,collar73⟩ :=
      low_arithmetic_with_collar 4 _ _ _ _ e73
    have a73bound : (A (73 : Fin 228) : Nat)≤18 := Nat.le_of_lt_succ (A 73).isLt
    have b73bound : (B (73 : Fin 228) : Nat)≤18 := Nat.le_of_lt_succ (B 73).isLt
    have q73 : ((B 73 : Nat)+k73)/10=0 ∨ ((B 73 : Nat)+k73)/10=1 := by omega
    rcases q73 with q|q <;>
      simp only [q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first73 collar73 <;> omega
  have a72 : (A (72 : Fin 228) : Nat)=2 ∨ (A 72 : Nat)=6 ∨
      (A 72 : Nat)=11 ∨ (A 72 : Nat)=15 := by
    have e72 := h (72 : Fin 228)
    change LocalEdge true false 2 (A 72) (B 72) (A 73) (B 73) at e72
    obtain ⟨k72,hk72,first72,_second72⟩ := high_arithmetic 2 _ _ _ _ e72
    have a72bound : (A (72 : Fin 228) : Nat)≤18 := Nat.le_of_lt_succ (A 72).isLt
    have b72bound : (B (72 : Fin 228) : Nat)≤18 := Nat.le_of_lt_succ (B 72).isLt
    have q72 : ((B 72 : Nat)+k72)/10=0 ∨ ((B 72 : Nat)+k72)/10=1 := by omega
    have casesA72 : (A (72 : Fin 228) : Nat)=0 ∨ (A (72 : Fin 228) : Nat)=1 ∨ (A (72 : Fin 228) : Nat)=2 ∨ (A (72 : Fin 228) : Nat)=3 ∨
        (A (72 : Fin 228) : Nat)=4 ∨ (A (72 : Fin 228) : Nat)=5 ∨ (A (72 : Fin 228) : Nat)=6 ∨ (A (72 : Fin 228) : Nat)=7 ∨
        (A (72 : Fin 228) : Nat)=8 ∨ (A (72 : Fin 228) : Nat)=9 ∨ (A (72 : Fin 228) : Nat)=10 ∨ (A (72 : Fin 228) : Nat)=11 ∨
        (A (72 : Fin 228) : Nat)=12 ∨ (A (72 : Fin 228) : Nat)=13 ∨ (A (72 : Fin 228) : Nat)=14 ∨ (A (72 : Fin 228) : Nat)=15 ∨
        (A (72 : Fin 228) : Nat)=16 ∨ (A (72 : Fin 228) : Nat)=17 ∨ (A (72 : Fin 228) : Nat)=18 := by omega
    rcases casesA72 with a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a <;>
      rcases q72 with q|q <;>
        simp only [a,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first72 <;> omega
  have a71options : (A (71 : Fin 228) : Nat)=10 ∨ (A 71 : Nat)=12 ∨
      (A 71 : Nat)=15 ∨ (A 71 : Nat)=17 := by
    have e71 := h (71 : Fin 228)
    change LocalEdge false false 10 (A 71) (B 71) (A 72) (B 72) at e71
    obtain ⟨k71,hk71,first71,_second71,collar71⟩ :=
      low_arithmetic_with_collar 10 _ _ _ _ e71
    have a71bound : (A (71 : Fin 228) : Nat)≤18 := Nat.le_of_lt_succ (A 71).isLt
    have b71bound : (B (71 : Fin 228) : Nat)≤18 := Nat.le_of_lt_succ (B 71).isLt
    have q71 : ((B 71 : Nat)+k71)/10=0 ∨ ((B 71 : Nat)+k71)/10=1 := by omega
    rcases q71 with q|q <;>
      simp only [q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first71 collar71 <;> omega
  have a70a71 :
      ((A (70 : Fin 228) : Nat)=5 ∨ (A 70 : Nat)=7 ∨
        (A 70 : Nat)=14 ∨ (A 70 : Nat)=16) ∧
      ((A (71 : Fin 228) : Nat)=10 ∨ (A 71 : Nat)=12) := by
    have e70 := h (70 : Fin 228)
    change LocalEdge true false 14 (A 70) (B 70) (A 71) (B 71) at e70
    obtain ⟨k70,hk70,first70,_second70⟩ := high_arithmetic 14 _ _ _ _ e70
    have a70bound : (A (70 : Fin 228) : Nat)≤18 := Nat.le_of_lt_succ (A 70).isLt
    have b70bound : (B (70 : Fin 228) : Nat)≤18 := Nat.le_of_lt_succ (B 70).isLt
    have q70 : ((B 70 : Nat)+k70)/10=0 ∨ ((B 70 : Nat)+k70)/10=1 := by omega
    have casesA70 : (A (70 : Fin 228) : Nat)=0 ∨ (A (70 : Fin 228) : Nat)=1 ∨ (A (70 : Fin 228) : Nat)=2 ∨ (A (70 : Fin 228) : Nat)=3 ∨
        (A (70 : Fin 228) : Nat)=4 ∨ (A (70 : Fin 228) : Nat)=5 ∨ (A (70 : Fin 228) : Nat)=6 ∨ (A (70 : Fin 228) : Nat)=7 ∨
        (A (70 : Fin 228) : Nat)=8 ∨ (A (70 : Fin 228) : Nat)=9 ∨ (A (70 : Fin 228) : Nat)=10 ∨ (A (70 : Fin 228) : Nat)=11 ∨
        (A (70 : Fin 228) : Nat)=12 ∨ (A (70 : Fin 228) : Nat)=13 ∨ (A (70 : Fin 228) : Nat)=14 ∨ (A (70 : Fin 228) : Nat)=15 ∨
        (A (70 : Fin 228) : Nat)=16 ∨ (A (70 : Fin 228) : Nat)=17 ∨ (A (70 : Fin 228) : Nat)=18 := by omega
    rcases casesA70 with a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a <;>
      rcases q70 with q|q <;>
        simp only [a,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first70 <;> omega
  have a69b69 :
      ((A (69 : Fin 228) : Nat)=12 ∨ (A 69 : Nat)=13) ∧ (B 69 : Nat)≤9 ∨
      ((A (69 : Fin 228) : Nat)=16 ∨ (A 69 : Nat)=17) ∧ 9≤(B 69 : Nat) := by
    have e69 := h (69 : Fin 228)
    change LocalEdge false false 16 (A 69) (B 69) (A 70) (B 70) at e69
    obtain ⟨k69,hk69,first69,_second69,collar69⟩ :=
      low_arithmetic_with_collar 16 _ _ _ _ e69
    have a69bound : (A (69 : Fin 228) : Nat)≤18 := Nat.le_of_lt_succ (A 69).isLt
    have b69bound : (B (69 : Fin 228) : Nat)≤18 := Nat.le_of_lt_succ (B 69).isLt
    have q69 : ((B 69 : Nat)+k69)/10=0 ∨ ((B 69 : Nat)+k69)/10=1 := by omega
    rcases q69 with q|q <;>
      simp only [q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first69 collar69 <;> omega
  exact ⟨a69b69,a70a71.1,a70a71.2,a74⟩

/-- The head selection applies to the original actual caps of independent widths. -/
theorem right228_phase69_70_71_head_selection
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length) :
    ((coeff (R 69) 0=12 ∨ coeff (R 69) 0=13) ∧ coeff (R 69) 1≤9 ∨
      (coeff (R 69) 0=16 ∨ coeff (R 69) 0=17) ∧ 9≤coeff (R 69) 1) ∧
    (coeff (R 70) 0=5 ∨ coeff (R 70) 0=7 ∨
      coeff (R 70) 0=14 ∨ coeff (R 70) 0=16) ∧
    (coeff (R 71) 0=10 ∨ coeff (R 71) 0=12) ∧
    (coeff (R 74) 0=8 ∨ coeff (R 74) 0=17) := by
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have selected := prefix_orbit_phase69_70_71_head_selection
    (capA 0 R ret) (capB 0 R ret) orbit
  change (((R 69).headD 0=12 ∨ (R 69).headD 0=13) ∧ (R 69).tail.headD 0≤9 ∨
      ((R 69).headD 0=16 ∨ (R 69).headD 0=17) ∧ 9≤(R 69).tail.headD 0) ∧
    ((R 70).headD 0=5 ∨ (R 70).headD 0=7 ∨
      (R 70).headD 0=14 ∨ (R 70).headD 0=16) ∧
    ((R 71).headD 0=10 ∨ (R 71).headD 0=12) ∧
    ((R 74).headD 0=8 ∨ (R 74).headD 0=17) at selected
  simpa only [coeff_zero,coeff_one] using selected

end N76RightPhaseSixtyNineHeadSelection

#print axioms N76RightPhaseSixtyNineHeadSelection.prefix_orbit_phase69_70_71_head_selection
#print axioms N76RightPhaseSixtyNineHeadSelection.right228_phase69_70_71_head_selection

