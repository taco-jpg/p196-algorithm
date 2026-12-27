import P196.UniformCapGluing.RightPhaseSixtyPrefix20ThirdCut
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original phase69 head11 forces phase71 head8 or9. The small case violates
its stationary collar; head9 forces phase72 head0 and moving75 head12 or13,
which cannot satisfy the discarded-column equality. The original phase66
pair[2,4] consequently forces phase68 pair[8,13] and phase69 head12.
Six exact support declarations are reused with zero repeated credit.
All conclusions concern the original Right228 R 0 clock, with independent
arbitrary cap widths. They do not construct a cap or decide196.
-/
namespace N76RightPhaseSixtyNineHeadElevenCut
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


private theorem phase71_head9_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a71 : (A (71 : Fin 228) : Nat)=9) : False := by
  have e71 := h (71 : Fin 228)
  change LocalEdge false false 10 (A 71) (B 71) (A 72) (B 72) at e71
  obtain ⟨k71,hk71,first71,_second71,collar71⟩ :=
    low_arithmetic_with_collar 10 _ _ _ _ e71
  have b71bound : (B (71 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 71).isLt
  have q71 : ((B 71 : Nat)+k71)/10=1 := by
    have casesQ : ((B 71 : Nat)+k71)/10=0 ∨
        ((B 71 : Nat)+k71)/10=1 := by omega
    rcases casesQ with q|q
    · simp only [a71,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at collar71
      omega
    · exact q
  have a72 : (A (72 : Fin 228) : Nat)=0 := by
    simpa only [a71,q71,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using first71
  clear e71 first71 _second71 collar71
  have e72 := h (72 : Fin 228)
  change LocalEdge true false 2 (A 72) (B 72) (A 73) (B 73) at e72
  obtain ⟨k72,hk72,first72,_second72⟩ := high_arithmetic 2 _ _ _ _ e72
  have b72bound : (B (72 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 72).isLt
  have q72 : ((B 72 : Nat)+k72)/10=0 ∨
      ((B 72 : Nat)+k72)/10=1 := by omega
  have a73 : (A (73 : Fin 228) : Nat)=2 := by
    rcases q72 with q|q <;>
      simp only [a72,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first72 <;>
      omega
  clear e72 first72 _second72
  have e73 := h (73 : Fin 228)
  change LocalEdge false false 4 (A 73) (B 73) (A 74) (B 74) at e73
  obtain ⟨k73,hk73,first73,_second73,_collar73⟩ :=
    low_arithmetic_with_collar 4 _ _ _ _ e73
  have b73bound : (B (73 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 73).isLt
  have q73 : ((B 73 : Nat)+k73)/10=0 ∨
      ((B 73 : Nat)+k73)/10=1 := by omega
  have a74 : (A (74 : Fin 228) : Nat)=4 ∨ (A 74 : Nat)=5 := by
    rcases q73 with q|q <;>
      simp only [a73,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first73 <;>
      omega
  clear e73 first73 _second73 _collar73
  have e74 := h (74 : Fin 228)
  change LocalEdge true false 8 (A 74) (B 74) (A 75) (B 75) at e74
  obtain ⟨k74,hk74,first74,_second74⟩ := high_arithmetic 8 _ _ _ _ e74
  have b74bound : (B (74 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 74).isLt
  have q74 : ((B 74 : Nat)+k74)/10=0 ∨
      ((B 74 : Nat)+k74)/10=1 := by omega
  have a75 : (A (75 : Fin 228) : Nat)=12 ∨ (A 75 : Nat)=13 := by
    rcases a74 with a|a <;> rcases q74 with q|q <;>
      simp only [a,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first74 <;>
      omega
  clear e74 first74 _second74
  have e75 := h (75 : Fin 228)
  change LocalEdge false true 16 (A 75) (B 75) (A 76) (B 76) at e75
  rcases e75 with ⟨e75,k75,he75,hk75,_hm75,step75⟩
  have b75bound : (B (75 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 75).isLt
  have inner75 : ((B 75 : Nat)+(e75+k75)/10)/10=0 ∨
      ((B 75 : Nat)+(e75+k75)/10)/10=1 := by omega
  rcases a75 with a|a <;> rcases inner75 with q|q <;>
    simp [localStep,a,q] at step75

/-- Original phase69 head11 is incompatible with the original moving75 edge. -/
theorem prefix_orbit_phase69_head11_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a69 : (A (69 : Fin 228) : Nat)=11) : False := by
  have e69 := h (69 : Fin 228)
  change LocalEdge false false 16 (A 69) (B 69) (A 70) (B 70) at e69
  obtain ⟨k69,hk69,first69,_second69,_collar69⟩ :=
    low_arithmetic_with_collar 16 _ _ _ _ e69
  have b69bound : (B (69 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 69).isLt
  have q69 : ((B 69 : Nat)+k69)/10=0 ∨
      ((B 69 : Nat)+k69)/10=1 := by omega
  have a70 : (A (70 : Fin 228) : Nat)=3 ∨ (A 70 : Nat)=4 := by
    rcases q69 with q|q <;>
      simp only [a69,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first69 <;>
      omega
  clear e69 first69 _second69 _collar69
  have e70 := h (70 : Fin 228)
  change LocalEdge true false 14 (A 70) (B 70) (A 71) (B 71) at e70
  obtain ⟨k70,hk70,first70,_second70⟩ := high_arithmetic 14 _ _ _ _ e70
  have b70bound : (B (70 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 70).isLt
  have q70 : ((B 70 : Nat)+k70)/10=0 ∨
      ((B 70 : Nat)+k70)/10=1 := by omega
  have a71 : (A (71 : Fin 228) : Nat)=8 ∨ (A 71 : Nat)=9 := by
    rcases a70 with a|a <;> rcases q70 with q|q <;>
      simp only [a,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first70 <;>
      omega
  rcases a71 with a|a
  · exact phase71_small_head_impossible A B h (by omega)
  · exact phase71_head9_impossible A B h a

/-- The original actual69 cap cannot have first coefficient11. -/
theorem right228_phase69_head11_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a69 : coeff (R 69) 0=11) : False := by
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have firstCap69 : (capA 0 R ret (69 : Fin 228) : Nat)=11 := by
    change (R 69).headD 0=11
    simpa only [coeff_zero] using a69
  exact prefix_orbit_phase69_head11_impossible
    (capA 0 R ret) (capB 0 R ret) orbit firstCap69

/-- Original phase66 pair[2,4] forces phase68 pair[8,13] and phase69 head12. -/
theorem prefix_orbit_phase66_prefix24_late_pair
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a66 : (A (66 : Fin 228) : Nat)=2)
    (b66 : (B (66 : Fin 228) : Nat)=4) :
    (A (68 : Fin 228) : Nat)=8 ∧ (B (68 : Fin 228) : Nat)=13 ∧
      (A (69 : Fin 228) : Nat)=12 := by
  have e66 := h (66 : Fin 228)
  change LocalEdge true false 2 (A 66) (B 66) (A 67) (B 67) at e66
  obtain ⟨k66,hk66,first66,second66⟩ := high_arithmetic 2 _ _ _ _ e66
  have q66 : ((B 66 : Nat)+k66)/10=0 := by omega
  have a67 : (A (67 : Fin 228) : Nat)=4 := by
    simpa only [a66,q66,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using first66
  have b67 : (B (67 : Fin 228) : Nat)=6 := by
    simp only [a66,q66,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at second66
    simpa only [b66,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using second66
  clear e66 first66 second66
  have e67 := h (67 : Fin 228)
  change LocalEdge false false 4 (A 67) (B 67) (A 68) (B 68) at e67
  obtain ⟨k67,hk67,first67,second67,_collar67⟩ :=
    low_arithmetic_with_collar 4 _ _ _ _ e67
  have q67 : ((B 67 : Nat)+k67)/10=0 := by omega
  have a68 : (A (68 : Fin 228) : Nat)=8 := by
    simpa only [a67,q67,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using first67
  have b68 : (B (68 : Fin 228) : Nat)=12 ∨ (B 68 : Nat)=13 := by
    have casesK : k67=0 ∨ k67=1 := by omega
    rcases casesK with k|k <;>
      simp only [a67,b67,k,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at second67 <;>
      omega
  clear e67 first67 second67 _collar67
  have e68 := h (68 : Fin 228)
  change LocalEdge true true 8 (A 68) (B 68) (A 69) (B 69) at e68
  rcases e68 with ⟨e68,k68,he68,hk68,_hm68,step68⟩
  have inner68 : (e68+k68)/10=0 ∨ (e68+k68)/10=1 := by omega
  have b68exact : (B (68 : Fin 228) : Nat)=13 := by
    rcases b68 with b|b
    · have a69 : (A (69 : Fin 228) : Nat)=11 := by
        rcases inner68 with q|q <;> simp [localStep,a68,b,q] at step68 <;> omega
      exact False.elim (prefix_orbit_phase69_head11_impossible A B h a69)
    · exact b
  have a69 : (A (69 : Fin 228) : Nat)=12 := by
    rcases inner68 with q|q <;>
      simp [localStep,a68,b68exact,q] at step68 <;> omega
  exact ⟨a68,b68exact,a69⟩

/-- The original actual66 pair[2,4] has the same original68/69 restriction. -/
theorem right228_phase66_prefix24_late_pair
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a66 : coeff (R 66) 0=2)
    (b66 : coeff (R 66) 1=4) :
    coeff (R 68) 0=8 ∧ coeff (R 68) 1=13 ∧ coeff (R 69) 0=12 := by
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have firstCap66 : (capA 0 R ret (66 : Fin 228) : Nat)=2 := by
    change (R 66).headD 0=2
    simpa only [coeff_zero] using a66
  have secondCap66 : (capB 0 R ret (66 : Fin 228) : Nat)=4 := by
    change (R 66).tail.headD 0=4
    simpa only [coeff_one] using b66
  obtain ⟨a68,b68,a69⟩ := prefix_orbit_phase66_prefix24_late_pair
    (capA 0 R ret) (capB 0 R ret) orbit firstCap66 secondCap66
  change (R 68).headD 0=8 at a68
  change (R 68).tail.headD 0=13 at b68
  change (R 69).headD 0=12 at a69
  exact ⟨by simpa only [coeff_zero] using a68,
    by simpa only [coeff_one] using b68,
    by simpa only [coeff_zero] using a69⟩

end N76RightPhaseSixtyNineHeadElevenCut

#print axioms N76RightPhaseSixtyNineHeadElevenCut.prefix_orbit_phase69_head11_impossible
#print axioms N76RightPhaseSixtyNineHeadElevenCut.right228_phase69_head11_impossible
#print axioms N76RightPhaseSixtyNineHeadElevenCut.prefix_orbit_phase66_prefix24_late_pair
#print axioms N76RightPhaseSixtyNineHeadElevenCut.right228_phase66_prefix24_late_pair
