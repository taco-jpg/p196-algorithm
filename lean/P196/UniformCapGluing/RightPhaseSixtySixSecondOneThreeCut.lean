import P196.UniformCapGluing.RightPhaseSixtyPrefix20ThirdCut
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original phase66 pairs [2,1] and [2,3] force an incompatible stationary71
collar. The moving68 edge and the low69 collar both retain their actual
LocalEdge constraints. This is a necessary obstruction for a returning
original Right228 R 0 cap, not an existence or nonexistence result for196.
The phase67[4,3] subroute and six exact support declarations reuse the
prior HighThirdCut source with zero repeated mathematical credit.
-/
namespace N76RightPhaseSixtySixSecondOneThreeCut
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

private theorem phase71_small_head_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a71 : (A (71 : Fin 228) : Nat)≤8) : False := by
  have e71 := h (71 : Fin 228)
  change LocalEdge false false 10 (A 71) (B 71) (A 72) (B 72) at e71
  obtain ⟨k71,hk71,_first71,_second71,collar71⟩ :=
    low_arithmetic_with_collar 10 _ _ _ _ e71
  have b71bound : (B (71 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 71).isLt
  have middle71 : ((B 71 : Nat)+k71)/10≤1 := by omega
  have outer71 : ((A 71 : Nat)+((B 71 : Nat)+k71)/10)/10=0 := by omega
  simp only [outer71,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at collar71
  omega

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

/-- Original phase66 pairs [2,1] and [2,3] violate the stationary71 collar. -/
theorem prefix_orbit_phase66_prefix21_23_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a66 : (A (66 : Fin 228) : Nat)=2)
    (b66 : (B (66 : Fin 228) : Nat)=1 ∨ (B 66 : Nat)=3) : False := by
  have e66 := h (66 : Fin 228)
  change LocalEdge true false 2 (A 66) (B 66) (A 67) (B 67) at e66
  obtain ⟨k66,hk66,first66,second66⟩ := high_arithmetic 2 _ _ _ _ e66
  have q66 : ((B 66 : Nat)+k66)/10=0 := by
    rcases b66 with b|b <;> omega
  have a67 : (A (67 : Fin 228) : Nat)=4 := by
    simpa only [a66,q66,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using first66
  have b67 : (B (67 : Fin 228) : Nat)=3 ∨ (B 67 : Nat)=5 := by
    simp only [a66,q66,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at second66
    rcases b66 with b|b <;>
      simp only [b,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at second66 <;>
      omega
  clear e66 first66 second66
  have e67 := h (67 : Fin 228)
  change LocalEdge false false 4 (A 67) (B 67) (A 68) (B 68) at e67
  obtain ⟨k67,hk67,first67,second67,_collar67⟩ :=
    low_arithmetic_with_collar 4 _ _ _ _ e67
  have q67 : ((B 67 : Nat)+k67)/10=0 := by
    rcases b67 with b|b <;> omega
  have a68 : (A (68 : Fin 228) : Nat)=8 := by
    simpa only [a67,q67,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using first67
  have b68 : (B (68 : Fin 228) : Nat)=6 ∨ (B 68 : Nat)=7 ∨
      (B 68 : Nat)=10 ∨ (B 68 : Nat)=11 := by
    have casesK : k67=0 ∨ k67=1 := by omega
    rcases b67 with b|b <;> rcases casesK with k|k <;>
      simp only [a67,b,k,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at second67 <;>
      omega
  clear e67 first67 second67 _collar67
  have e68 := h (68 : Fin 228)
  change LocalEdge true true 8 (A 68) (B 68) (A 69) (B 69) at e68
  rcases e68 with ⟨e,k,he,hk,_hm,hs⟩
  have a69 : (A (69 : Fin 228) : Nat)=14 ∨ (A 69 : Nat)=15 ∨
      (A 69 : Nat)=9 ∨ (A 69 : Nat)=10 := by
    have middle : (e+k)/10=0 ∨ (e+k)/10=1 := by omega
    rcases b68 with b|b|b|b <;> rcases middle with q|q <;>
      simp [localStep,a68,b,q] at hs <;> omega
  clear hs
  have e69 := h (69 : Fin 228)
  change LocalEdge false false 16 (A 69) (B 69) (A 70) (B 70) at e69
  obtain ⟨k69,hk69,first69,_second69,collar69⟩ :=
    low_arithmetic_with_collar 16 _ _ _ _ e69
  have b69bound : (B (69 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 69).isLt
  have q69 : ((B 69 : Nat)+k69)/10=0 ∨ ((B 69 : Nat)+k69)/10=1 := by omega
  have a70 : (A (70 : Fin 228) : Nat)=0 ∨ (A 70 : Nat)=1 ∨
      (A 70 : Nat)=2 ∨ (A 70 : Nat)=9 ∨ (A 70 : Nat)=10 ∨
      (A 70 : Nat)=11 ∨ (A 70 : Nat)=12 := by
    rcases a69 with a|a|a|a <;> rcases q69 with q|q <;>
      simp only [a,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first69 collar69 <;>
      omega
  clear e69 first69 _second69 collar69
  have e70 := h (70 : Fin 228)
  change LocalEdge true false 14 (A 70) (B 70) (A 71) (B 71) at e70
  obtain ⟨k70,hk70,first70,_second70⟩ := high_arithmetic 14 _ _ _ _ e70
  have b70bound : (B (70 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 70).isLt
  have q70 : ((B 70 : Nat)+k70)/10=0 ∨ ((B 70 : Nat)+k70)/10=1 := by omega
  have a71 : (A (71 : Fin 228) : Nat)≤8 := by
    rcases a70 with a|a|a|a|a|a|a <;> rcases q70 with q|q <;>
      simp only [a,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first70 <;>
      omega
  exact phase71_small_head_impossible A B h a71

/-- The original actual66 cap cannot have first pair [2,1] or [2,3]. -/
theorem right228_phase66_prefix21_23_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a66 : coeff (R 66) 0=2)
    (b66 : coeff (R 66) 1=1 ∨ coeff (R 66) 1=3) : False := by
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have firstCap66 : (capA 0 R ret (66 : Fin 228) : Nat)=2 := by
    change (R 66).headD 0=2
    simpa only [coeff_zero] using a66
  have secondCap66 : (capB 0 R ret (66 : Fin 228) : Nat)=1 ∨
      (capB 0 R ret (66 : Fin 228) : Nat)=3 := by
    change (R 66).tail.headD 0=1 ∨ (R 66).tail.headD 0=3
    simpa only [coeff_one] using b66
  exact prefix_orbit_phase66_prefix21_23_impossible
    (capA 0 R ret) (capB 0 R ret) orbit firstCap66 secondCap66

end N76RightPhaseSixtySixSecondOneThreeCut

#print axioms N76RightPhaseSixtySixSecondOneThreeCut.prefix_orbit_phase66_prefix21_23_impossible
#print axioms N76RightPhaseSixtySixSecondOneThreeCut.right228_phase66_prefix21_23_impossible
