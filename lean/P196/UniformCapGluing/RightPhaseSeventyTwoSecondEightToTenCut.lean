import P196.UniformCapPrefixGraph.Orbit
import P196.UniformCapGluing.RightInteriorCoherence
import P196.UniformCapGluing.RightPeriodSplit

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original72 head2 with second8..10 is excluded by the original75--77 guards.
This also removes original71[10,14] and sharpens original69[16,18] to an
exact70--72 pair trace. The original76 scalar remains14 and77 remains10.
The five exact support copies carry zero repeated mathematical credit.
No global rank certificate, cap witness or actual196 entry is assumed.
-/
namespace N76RightPhaseSeventyTwoSecondEightToTenCut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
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


private theorem moving75_head17_impossible
    (b y z : Nat) (hb : b≤18)
    (h : LocalEdge false true 16 17 b y z) : False := by
  rcases h with ⟨e,k,he,hk,_hm,hs⟩
  have inner : (e+k)/10≤1 := by omega
  have middle : (b+(e+k)/10)/10≤1 := by omega
  have outer : (17+(b+(e+k)/10)/10)/10=1 := by omega
  have first : 8+(17+(b+(e+k)/10)/10)%10=14 := by
    by_cases hf : 8+(17+(b+(e+k)/10)/10)%10=14
    · exact hf
    · simp [localStep,outer,hf] at hs
  omega

private theorem moving75_second14_15_target_bound
    (b y z : Nat) (hb : b=14 ∨ b=15)
    (h : LocalEdge false true 16 16 b y z) : 9≤y ∧ y≤12 := by
  rcases h with ⟨e,k,he,hk,_hm,hs⟩
  have inner : (e+k)/10≤1 := by omega
  have middle : (b+(e+k)/10)/10=1 := by
    rcases hb with hb|hb <;> omega
  have left : (b+1)/10=1 := by
    rcases hb with hb|hb <;> omega
  have target :
      ((b+1)%10+(b+(e+k)/10)%10,(e+1)%10+(e+k)%10)=(y,z) := by
    apply Option.some.inj
    simpa [localStep,middle,left] using hs
  have first := congrArg Prod.fst target
  change (b+1)%10+(b+(e+k)/10)%10=y at first
  rcases hb with hb|hb <;> constructor <;> omega

private theorem phase76_head9_to12_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a76lo : 9≤(A (76 : Fin 228) : Nat))
    (a76hi : (A (76 : Fin 228) : Nat)≤12) : False := by
  have e76 := h (76 : Fin 228)
  change LocalEdge true false 14 (A 76) (B 76) (A 77) (B 77) at e76
  obtain ⟨k76,hk76,first76,_second76⟩ := high_arithmetic 14 _ _ _ _ e76
  have b76bound : (B (76 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 76).isLt
  have q76bound : ((B 76 : Nat)+k76)/10≤1 := by omega
  simp only [Nat.reduceDiv] at first76
  have a77bound : (A (77 : Fin 228) : Nat)≤8 := by
    have acases : (A (76 : Fin 228) : Nat)=9 ∨
        (A 76 : Nat)=10 ∨ (A 76 : Nat)=11 ∨ (A 76 : Nat)=12 := by omega
    have qcases : ((B 76 : Nat)+k76)/10=0 ∨
        ((B 76 : Nat)+k76)/10=1 := by omega
    rcases acases with ha|ha|ha|ha <;> rcases qcases with hq|hq <;>
      rw [hq,ha] at first76 <;>
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first76 <;> omega
  have e77 := h (77 : Fin 228)
  change LocalEdge false false 10 (A 77) (B 77) (A 78) (B 78) at e77
  obtain ⟨k77,hk77,_first77,_second77,collar77⟩ :=
    low_arithmetic_with_collar 10 _ _ _ _ e77
  have b77bound : (B (77 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 77).isLt
  have q77bound : ((B 77 : Nat)+k77)/10≤1 := by omega
  have outer77 : ((A 77 : Nat)+((B 77 : Nat)+k77)/10)/10=0 := by omega
  simp only [outer77,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at collar77 <;> omega

theorem prefix_orbit_phase72_head2_second8_to10_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a72 : (A (72 : Fin 228) : Nat)=2)
    (b72lo : 8≤(B (72 : Fin 228) : Nat))
    (b72hi : (B (72 : Fin 228) : Nat)≤10) : False := by
  have e72 := h (72 : Fin 228)
  change LocalEdge true false 2 (A 72) (B 72) (A 73) (B 73) at e72
  obtain ⟨k72,hk72,first72,second72⟩ := high_arithmetic 2 _ _ _ _ e72
  have q72bound : ((B 72 : Nat)+k72)/10≤1 := by omega
  have outer72 : (2+((B 72 : Nat)+k72)/10)/10=0 := by omega
  have a73 : (A (73 : Fin 228) : Nat)=4 := by
    simpa only [a72,outer72,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
      using first72
  simp only [a72,Nat.reduceDiv,Nat.reduceAdd,Nat.add_zero,Nat.reduceMod]
    at second72
  have b73cases : (B (73 : Fin 228) : Nat)=3 ∨
      (B 73 : Nat)=10 ∨ (B 73 : Nat)=11 ∨ (B 73 : Nat)=12 := by
    have bcases : (B (72 : Fin 228) : Nat)=8 ∨
        (B 72 : Nat)=9 ∨ (B 72 : Nat)=10 := by omega
    have qcases : ((B 72 : Nat)+k72)/10=0 ∨
        ((B 72 : Nat)+k72)/10=1 := by omega
    rcases bcases with hb|hb|hb <;> rcases qcases with hq|hq <;>
      rw [hq,hb] at second72 <;>
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at second72 <;> omega
  have e73 := h (73 : Fin 228)
  change LocalEdge false false 4 (A 73) (B 73) (A 74) (B 74) at e73
  obtain ⟨k73,hk73,first73,second73,_collar73⟩ :=
    low_arithmetic_with_collar 4 _ _ _ _ e73
  simp only [a73,Nat.reduceDiv,Nat.reduceAdd,Nat.add_zero,Nat.reduceMod]
    at first73 second73
  have alternatives74 :
      ((A (74 : Fin 228) : Nat)=8 ∧
        ((B 74 : Nat)=6 ∨ (B 74 : Nat)=7)) ∨
      ((A (74 : Fin 228) : Nat)=9 ∧ (B 74 : Nat)≤5) := by
    rcases b73cases with v|v|v|v
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩
  have e74 := h (74 : Fin 228)
  change LocalEdge true false 8 (A 74) (B 74) (A 75) (B 75) at e74
  obtain ⟨k74,hk74,first74,second74⟩ := high_arithmetic 8 _ _ _ _ e74
  have e75 := h (75 : Fin 228)
  change LocalEdge false true 16 (A 75) (B 75) (A 76) (B 76) at e75
  rcases alternatives74 with ⟨a74,b74⟩|⟨a74,b74⟩
  · have q74zero : ((B 74 : Nat)+k74)/10=0 := by
      rcases b74 with v|v <;> omega
    have a75 : (A (75 : Fin 228) : Nat)=16 := by
      simpa only [a74,q74zero,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
        using first74
    have b75cases : (B (75 : Fin 228) : Nat)=14 ∨ (B 75 : Nat)=15 := by
      simp only [a74,q74zero,Nat.reduceDiv,Nat.reduceAdd,Nat.add_zero,
        Nat.reduceMod] at second74
      rcases b74 with v|v
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    rw [a75] at e75
    have bound := moving75_second14_15_target_bound _ _ _ b75cases e75
    exact phase76_head9_to12_impossible A B h bound.1 bound.2
  · have q74zero : ((B 74 : Nat)+k74)/10=0 := by omega
    have a75 : (A (75 : Fin 228) : Nat)=17 := by
      simpa only [a74,q74zero,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
        using first74
    rw [a75] at e75
    exact moving75_head17_impossible _ _ _ (Nat.le_of_lt_succ (B 75).isLt) e75

theorem prefix_orbit_phase71_prefix1014_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a71 : (A (71 : Fin 228) : Nat)=10)
    (b71 : (B (71 : Fin 228) : Nat)=14) : False := by
  have e71 := h (71 : Fin 228)
  change LocalEdge false false 10 (A 71) (B 71) (A 72) (B 72) at e71
  obtain ⟨k71,hk71,first71,second71,_collar71⟩ :=
    low_arithmetic_with_collar 10 _ _ _ _ e71
  have q71 : (14+k71)/10=1 := by omega
  have a72 : (A (72 : Fin 228) : Nat)=2 := by
    simpa only [a71,b71,q71,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
      using first71
  simp only [a71,b71,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at second71
  exact prefix_orbit_phase72_head2_second8_to10_impossible A B h a72
    (by omega) (by omega)

theorem prefix_orbit_phase69_prefix1618_forces_pair_trace
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a69 : (A (69 : Fin 228) : Nat)=16)
    (b69 : (B (69 : Fin 228) : Nat)=18) :
    (A (70 : Fin 228) : Nat)=14 ∧ (B (70 : Fin 228) : Nat)=17 ∧
    (A (71 : Fin 228) : Nat)=10 ∧ (B (71 : Fin 228) : Nat)=13 ∧
    (A (72 : Fin 228) : Nat)=2 ∧ (B (72 : Fin 228) : Nat)=7 := by
  have e69 := h (69 : Fin 228)
  change LocalEdge false false 16 (A 69) (B 69) (A 70) (B 70) at e69
  obtain ⟨k69,hk69,first69,second69,_collar69⟩ :=
    low_arithmetic_with_collar 16 _ _ _ _ e69
  have q69 : (18+k69)/10=1 := by omega
  have a70 : (A (70 : Fin 228) : Nat)=14 := by
    simpa only [a69,b69,q69,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
      using first69
  simp only [a69,b69,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at second69
  have b70cases : (B (70 : Fin 228) : Nat)=17 ∨ (B 70 : Nat)=18 := by omega
  have e70 := h (70 : Fin 228)
  change LocalEdge true false 14 (A 70) (B 70) (A 71) (B 71) at e70
  obtain ⟨k70,hk70,first70,second70⟩ := high_arithmetic 14 _ _ _ _ e70
  have q70 : ((B 70 : Nat)+k70)/10=1 := by
    rcases b70cases with v|v <;> omega
  have a71 : (A (71 : Fin 228) : Nat)=10 := by
    simpa only [a70,q70,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
      using first70
  simp only [a70,q70,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at second70
  have b70 : (B (70 : Fin 228) : Nat)=17 := by
    rcases b70cases with v|v
    · exact v
    · have bad : (B (71 : Fin 228) : Nat)=14 := by omega
      exact False.elim (prefix_orbit_phase71_prefix1014_impossible A B h a71 bad)
  have b71 : (B (71 : Fin 228) : Nat)=13 := by omega
  have e71 := h (71 : Fin 228)
  change LocalEdge false false 10 (A 71) (B 71) (A 72) (B 72) at e71
  obtain ⟨k71,hk71,first71,second71,_collar71⟩ :=
    low_arithmetic_with_collar 10 _ _ _ _ e71
  have q71 : (13+k71)/10=1 := by omega
  have a72 : (A (72 : Fin 228) : Nat)=2 := by
    simpa only [a71,b71,q71,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
      using first71
  simp only [a71,b71,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at second71
  have b72cases : (B (72 : Fin 228) : Nat)=7 ∨ (B 72 : Nat)=8 := by omega
  have b72 : (B (72 : Fin 228) : Nat)=7 := by
    rcases b72cases with v|v
    · exact v
    · exact False.elim (prefix_orbit_phase72_head2_second8_to10_impossible
        A B h a72 (by omega) (by omega))
  exact ⟨a70,b70,a71,b71,a72,b72⟩

theorem right228_phase69_prefix1618_forces_pair_trace
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a69 : coeff (R 69) 0=16) (b69 : coeff (R 69) 1=18) :
    coeff (R 70) 0=14 ∧ coeff (R 70) 1=17 ∧
    coeff (R 71) 0=10 ∧ coeff (R 71) 1=13 ∧
    coeff (R 72) 0=2 ∧ coeff (R 72) 1=7 := by
  have hr := returning_right R h
  have hp := returning_right_prefix_orbit (0 : Fin 2) R hr hw
  have ha : (capA 0 R hr (69 : Fin 228) : Nat)=16 := by
    simpa only [capA,coeff_zero] using a69
  have hb : (capB 0 R hr (69 : Fin 228) : Nat)=18 := by
    simpa only [capB,coeff_one] using b69
  have out := prefix_orbit_phase69_prefix1618_forces_pair_trace
    (capA 0 R hr) (capB 0 R hr) hp ha hb
  simpa only [capA,capB,coeff_zero,coeff_one] using out

end N76RightPhaseSeventyTwoSecondEightToTenCut
#print axioms N76RightPhaseSeventyTwoSecondEightToTenCut.prefix_orbit_phase72_head2_second8_to10_impossible
#print axioms N76RightPhaseSeventyTwoSecondEightToTenCut.prefix_orbit_phase71_prefix1014_impossible
#print axioms N76RightPhaseSeventyTwoSecondEightToTenCut.prefix_orbit_phase69_prefix1618_forces_pair_trace
#print axioms N76RightPhaseSeventyTwoSecondEightToTenCut.right228_phase69_prefix1618_forces_pair_trace
