import P196.UniformCapPrefixGraph.Orbit
import P196.UniformCapGluing.RightInteriorCoherence
import P196.UniformCapGluing.RightPeriodSplit

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Local original-clock support for the new actual69 third-entry exclusions.
The existing exact76 head9..12 lemma is reused without new mathematical credit;
the head8 case follows original76--83 and fails the original83 moving collar.
The original72[2,1] adapter is used by the actual69[16,16,14/15] exclusion.
No rank certificate, new graph, fixed cap width or actual196 entry is assumed.
-/
namespace N76RightPhaseSeventySixHeadEightToTwelveCut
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

private theorem phase76_head8_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a76 : (A (76 : Fin 228) : Nat)=8) : False := by
  have e76 := h (76 : Fin 228)
  change LocalEdge true false 14 (A 76) (B 76) (A 77) (B 77) at e76
  obtain ⟨k76,hk76,first76,_second76⟩ := high_arithmetic 14 _ _ _ _ e76
  have b76b : (B (76 : Fin 228) : Nat)≤18 := Nat.le_of_lt_succ (B 76).isLt
  have q76b : ((B 76 : Nat)+k76)/10≤1 := by omega
  have outer76 : (8+((B 76 : Nat)+k76)/10)/10=0 := by omega
  have a77 : (A (77 : Fin 228) : Nat)=13 := by
    simpa only [a76,outer76,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using first76
  clear e76 first76 _second76
  have e77 := h (77 : Fin 228)
  change LocalEdge false false 10 (A 77) (B 77) (A 78) (B 78) at e77
  obtain ⟨k77,hk77,first77,_second77,_collar77⟩ :=
    low_arithmetic_with_collar 10 _ _ _ _ e77
  have b77b : (B (77 : Fin 228) : Nat)≤18 := Nat.le_of_lt_succ (B 77).isLt
  have q77b : ((B 77 : Nat)+k77)/10≤1 := by omega
  have a78 : (A (78 : Fin 228) : Nat)=7 ∨ (A 78 : Nat)=8 := by
    have qcases : ((B 77 : Nat)+k77)/10=0 ∨
        ((B 77 : Nat)+k77)/10=1 := by omega
    rcases qcases with hq|hq <;> rw [hq,a77] at first77 <;>
      simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first77 <;> omega
  clear e77 first77 _second77 _collar77
  have e78 := h (78 : Fin 228)
  change LocalEdge true false 2 (A 78) (B 78) (A 79) (B 79) at e78
  obtain ⟨k78,hk78,first78,_second78⟩ := high_arithmetic 2 _ _ _ _ e78
  have b78b : (B (78 : Fin 228) : Nat)≤18 := Nat.le_of_lt_succ (B 78).isLt
  have q78b : ((B 78 : Nat)+k78)/10≤1 := by omega
  have outer78 : ((A 78 : Nat)+((B 78 : Nat)+k78)/10)/10=0 := by omega
  have a79 : (A (79 : Fin 228) : Nat)=9 ∨ (A 79 : Nat)=10 := by
    rw [outer78] at first78
    rcases a78 with ha|ha <;> rw [ha] at first78 <;>
      simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first78 <;> omega
  clear e78 first78 _second78
  have e79 := h (79 : Fin 228)
  change LocalEdge false false 4 (A 79) (B 79) (A 80) (B 80) at e79
  obtain ⟨k79,hk79,first79,_second79,collar79⟩ :=
    low_arithmetic_with_collar 4 _ _ _ _ e79
  have b79b : (B (79 : Fin 228) : Nat)≤18 := Nat.le_of_lt_succ (B 79).isLt
  have q79b : ((B 79 : Nat)+k79)/10≤1 := by omega
  have outer79b : ((A 79 : Nat)+((B 79 : Nat)+k79)/10)/10≤1 := by omega
  simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at collar79
  have outer79 : ((A 79 : Nat)+((B 79 : Nat)+k79)/10)/10=0 := by omega
  have a79nine : (A (79 : Fin 228) : Nat)=9 := by omega
  have q79zero : ((B 79 : Nat)+k79)/10=0 := by omega
  have a80 : (A (80 : Fin 228) : Nat)=18 := by
    simpa only [a79nine,q79zero,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using first79
  clear e79 first79 _second79 collar79
  have e80 := h (80 : Fin 228)
  change LocalEdge true false 8 (A 80) (B 80) (A 81) (B 81) at e80
  obtain ⟨k80,hk80,first80,_second80⟩ := high_arithmetic 8 _ _ _ _ e80
  have b80b : (B (80 : Fin 228) : Nat)≤18 := Nat.le_of_lt_succ (B 80).isLt
  have q80b : ((B 80 : Nat)+k80)/10≤1 := by omega
  have outer80 : (18+((B 80 : Nat)+k80)/10)/10=1 := by omega
  have a81 : (A (81 : Fin 228) : Nat)=17 := by
    simpa only [a80,outer80,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using first80
  clear e80 first80 _second80
  have e81 := h (81 : Fin 228)
  change LocalEdge false false 16 (A 81) (B 81) (A 82) (B 82) at e81
  obtain ⟨k81,hk81,first81,_second81,_collar81⟩ :=
    low_arithmetic_with_collar 16 _ _ _ _ e81
  have b81b : (B (81 : Fin 228) : Nat)≤18 := Nat.le_of_lt_succ (B 81).isLt
  have q81b : ((B 81 : Nat)+k81)/10≤1 := by omega
  have a82 : (A (82 : Fin 228) : Nat)=15 ∨ (A 82 : Nat)=16 := by
    have qcases : ((B 81 : Nat)+k81)/10=0 ∨
        ((B 81 : Nat)+k81)/10=1 := by omega
    rcases qcases with hq|hq <;> rw [hq,a81] at first81 <;>
      simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first81 <;> omega
  clear e81 first81 _second81 _collar81
  have e82 := h (82 : Fin 228)
  change LocalEdge true false 14 (A 82) (B 82) (A 83) (B 83) at e82
  obtain ⟨k82,hk82,first82,_second82⟩ := high_arithmetic 14 _ _ _ _ e82
  have b82b : (B (82 : Fin 228) : Nat)≤18 := Nat.le_of_lt_succ (B 82).isLt
  have q82b : ((B 82 : Nat)+k82)/10≤1 := by omega
  have outer82 : ((A 82 : Nat)+((B 82 : Nat)+k82)/10)/10=1 := by omega
  have a83 : (A (83 : Fin 228) : Nat)=11 ∨ (A 83 : Nat)=12 := by
    rw [outer82] at first82
    rcases a82 with ha|ha <;> rw [ha] at first82 <;>
      simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first82 <;> omega
  clear e82 first82 _second82
  have e83 := h (83 : Fin 228)
  change LocalEdge false true 10 (A 83) (B 83) (A 84) (B 84) at e83
  rcases e83 with ⟨e,k,he,hk,_hm,hs⟩
  have b83b : (B (83 : Fin 228) : Nat)≤18 := Nat.le_of_lt_succ (B 83).isLt
  have inner83 : (e+k)/10≤1 := by omega
  have middle83 : ((B 83 : Nat)+(e+k)/10)/10≤1 := by omega
  have outer83 : ((A 83 : Nat)+((B 83 : Nat)+(e+k)/10)/10)/10=1 := by omega
  have first83 :
      ((A 83 : Nat)+1)%10+
        ((A 83 : Nat)+((B 83 : Nat)+(e+k)/10)/10)%10=2 := by
    by_cases hf : ((A 83 : Nat)+1)%10+
        ((A 83 : Nat)+((B 83 : Nat)+(e+k)/10)/10)%10=2
    · exact hf
    · simp [localStep,outer83,hf] at hs
  rcases a83 with ha|ha <;> rw [ha] at first83 <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first83 <;> omega

theorem prefix_orbit_phase76_head8_to12_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a76lo : 8≤(A (76 : Fin 228) : Nat))
    (a76hi : (A (76 : Fin 228) : Nat)≤12) : False := by
  by_cases eight : (A (76 : Fin 228) : Nat)=8
  · exact phase76_head8_impossible A B h eight
  · exact phase76_head9_to12_impossible A B h (by omega) a76hi

theorem right228_phase76_head8_to12_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ t : Fin 228,3≤(R t).length)
    (a76lo : 8≤coeff (R 76) 0) (a76hi : coeff (R 76) 0≤12) : False := by
  have hr := returning_right R h
  have hp := returning_right_prefix_orbit (0 : Fin 2) R hr hw
  exact prefix_orbit_phase76_head8_to12_impossible (capA 0 R hr) (capB 0 R hr) hp
    (by simpa only [capA,coeff_zero] using a76lo)
    (by simpa only [capA,coeff_zero] using a76hi)

theorem prefix_orbit_phase72_prefix21_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a72 : (A (72 : Fin 228) : Nat)=2)
    (b72 : (B (72 : Fin 228) : Nat)=1) : False := by
  have e72 := h (72 : Fin 228)
  change LocalEdge true false 2 (A 72) (B 72) (A 73) (B 73) at e72
  obtain ⟨k72,hk72,first72,second72⟩ := high_arithmetic 2 _ _ _ _ e72
  have q72 : (1+k72)/10=0 := by omega
  have a73 : (A (73 : Fin 228) : Nat)=4 := by
    simpa only [a72,b72,q72,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using first72
  have b73 : (B (73 : Fin 228) : Nat)=3 := by
    simpa only [a72,b72,q72,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using second72
  clear e72 first72 second72
  have e73 := h (73 : Fin 228)
  change LocalEdge false false 4 (A 73) (B 73) (A 74) (B 74) at e73
  obtain ⟨k73,hk73,first73,second73,_collar73⟩ :=
    low_arithmetic_with_collar 4 _ _ _ _ e73
  have q73 : (3+k73)/10=0 := by omega
  have a74 : (A (74 : Fin 228) : Nat)=8 := by
    simpa only [a73,b73,q73,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using first73
  have b74cases : (B (74 : Fin 228) : Nat)=6 ∨ (B 74 : Nat)=7 := by
    simp only [a73,b73,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at second73
    omega
  clear e73 first73 second73 _collar73
  have e74 := h (74 : Fin 228)
  change LocalEdge true false 8 (A 74) (B 74) (A 75) (B 75) at e74
  obtain ⟨k74,hk74,first74,second74⟩ := high_arithmetic 8 _ _ _ _ e74
  have q74 : ((B 74 : Nat)+k74)/10=0 := by omega
  have a75 : (A (75 : Fin 228) : Nat)=16 := by
    simpa only [a74,q74,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using first74
  have b75cases : (B (75 : Fin 228) : Nat)=14 ∨ (B 75 : Nat)=15 := by
    simp only [a74,q74,Nat.reduceDiv,Nat.reduceAdd,Nat.add_zero,Nat.reduceMod]
      at second74
    rcases b74cases with hb|hb <;> rw [hb] at second74 <;>
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at second74 <;> omega
  clear e74 first74 second74
  have e75 := h (75 : Fin 228)
  change LocalEdge false true 16 (A 75) (B 75) (A 76) (B 76) at e75
  rw [a75] at e75
  have bounds := moving75_second14_15_target_bound _ _ _ b75cases e75
  exact phase76_head9_to12_impossible A B h bounds.1 bounds.2

theorem right228_phase72_prefix21_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ t : Fin 228,3≤(R t).length)
    (a72 : coeff (R 72) 0=2) (b72 : coeff (R 72) 1=1) : False := by
  have hr := returning_right R h
  have hp := returning_right_prefix_orbit (0 : Fin 2) R hr hw
  exact prefix_orbit_phase72_prefix21_impossible (capA 0 R hr) (capB 0 R hr) hp
    (by simpa only [capA,coeff_zero] using a72)
    (by simpa only [capB,coeff_one] using b72)

end N76RightPhaseSeventySixHeadEightToTwelveCut
#print axioms N76RightPhaseSeventySixHeadEightToTwelveCut.prefix_orbit_phase76_head8_to12_impossible
#print axioms N76RightPhaseSeventySixHeadEightToTwelveCut.right228_phase76_head8_to12_impossible
#print axioms N76RightPhaseSeventySixHeadEightToTwelveCut.prefix_orbit_phase72_prefix21_impossible
#print axioms N76RightPhaseSeventySixHeadEightToTwelveCut.right228_phase72_prefix21_impossible
