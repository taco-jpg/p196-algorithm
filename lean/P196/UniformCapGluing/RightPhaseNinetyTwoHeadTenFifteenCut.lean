import P196.UniformCapPrefixGraph.Orbit
import P196.UniformCapGluing.RightInteriorCoherence
import P196.UniformCapGluing.RightPeriodSplit

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
A compact interface for the already classified original92 heads10/15.
Original92 high8 sends these heads to original93 heads9/14; the actual
original93--95 collars then contradict the low95 boundary.
This does not exclude every original93 head at most14: heads12/13
remain outside the claim. Existing classification and routine supports
receive zero repeated mathematical credit. No clocks are reset.
-/
namespace N76RightPhaseNinetyTwoHeadTenFifteenCut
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

private theorem low_ten_small_head_impossible
    (a b y z : Nat) (ha : a≤8) (hb : b≤18)
    (h : LocalEdge false false 10 a b y z) : False := by
  obtain ⟨k,hk,_first,_second,collar⟩ :=
    low_arithmetic_with_collar 10 a b y z h
  have qbound : (b+k)/10≤1 := by omega
  have outer : (a+(b+k)/10)/10=0 := by omega
  rw [outer] at collar
  change (0 : Nat)=1 at collar
  omega

private theorem phase93_nine_fourteen_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a93 : (A (93 : Fin 228) : Nat)=9 ∨ (A 93 : Nat)=14) : False := by
  have e93 := h (93 : Fin 228)
  change LocalEdge false false 16 (A 93) (B 93) (A 94) (B 94) at e93
  obtain ⟨k93,hk93,first93,_second93,collar93⟩ :=
    low_arithmetic_with_collar 16 _ _ _ _ e93
  have b93bound : (B (93 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 93).isLt
  have q93bound : ((B 93 : Nat)+k93)/10≤1 := by omega
  have q93cases : ((B 93 : Nat)+k93)/10=0 ∨
      ((B 93 : Nat)+k93)/10=1 := by omega
  have a94 : (A (94 : Fin 228) : Nat)=0 ∨
      (A 94 : Nat)=9 ∨ (A 94 : Nat)=10 := by
    rcases a93 with ha|ha <;> rcases q93cases with hq|hq <;>
      rw [ha,hq] at first93 collar93 <;>
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first93 collar93 <;>
      omega
  clear e93 first93 _second93 collar93
  have e94 := h (94 : Fin 228)
  change LocalEdge true false 14 (A 94) (B 94) (A 95) (B 95) at e94
  obtain ⟨k94,hk94,first94,_second94⟩ := high_arithmetic 14 _ _ _ _ e94
  have b94bound : (B (94 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 94).isLt
  have q94bound : ((B 94 : Nat)+k94)/10≤1 := by omega
  have q94cases : ((B 94 : Nat)+k94)/10=0 ∨
      ((B 94 : Nat)+k94)/10=1 := by omega
  have a95bound : (A (95 : Fin 228) : Nat)≤6 := by
    rcases a94 with ha|ha|ha <;> rcases q94cases with hq|hq <;>
      rw [ha,hq] at first94 <;>
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first94 <;>
      omega
  clear e94 first94 _second94
  have e95 := h (95 : Fin 228)
  change LocalEdge false false 10 (A 95) (B 95) (A 96) (B 96) at e95
  exact low_ten_small_head_impossible _ _ _ _ (by omega)
    (Nat.le_of_lt_succ (B 95).isLt) e95

theorem prefix_orbit_phase92_head_ten_fifteen_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a92 : (A (92 : Fin 228) : Nat)=10 ∨ (A 92 : Nat)=15) : False := by
  have e92 := h (92 : Fin 228)
  change LocalEdge true false 8 (A 92) (B 92) (A 93) (B 93) at e92
  obtain ⟨k92,hk92,first92,_second92⟩ := high_arithmetic 8 _ _ _ _ e92
  have b92bound : (B (92 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 92).isLt
  have q92bound : ((B 92 : Nat)+k92)/10≤1 := by omega
  have inner92 : ((A 92 : Nat)+((B 92 : Nat)+k92)/10)/10=1 := by
    rcases a92 with ha|ha <;> rw [ha] <;> omega
  rw [inner92] at first92
  have a93 : (A (93 : Fin 228) : Nat)=9 ∨ (A 93 : Nat)=14 := by
    rcases a92 with ha|ha <;> rw [ha] at first92 <;>
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first92 <;> omega
  exact phase93_nine_fourteen_impossible A B h a93

theorem right228_phase92_head_ten_fifteen_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a92 : coeff (R 92) 0=10 ∨ coeff (R 92) 0=15) : False := by
  have hr := returning_right R h
  have hp := returning_right_prefix_orbit (0 : Fin 2) R hr hw
  exact prefix_orbit_phase92_head_ten_fifteen_impossible
    (capA 0 R hr) (capB 0 R hr) hp
    (by simpa only [capA,coeff_zero] using a92)

private theorem moving91_head_three_impossible
    (b y z : Nat) (hb : b≤18)
    (h : LocalEdge false true 4 3 b y z) : False := by
  rcases h with ⟨e,k,he,hk,_hm,hs⟩
  have inner : (e+k)/10≤1 := by omega
  have middle : (b+(e+k)/10)/10≤1 := by omega
  have outer : (3+(b+(e+k)/10)/10)/10=0 := by omega
  have collar : (4+(3+(b+(e+k)/10)/10)/10)%10=4 := by
    rw [outer]
  have first : 3+(3+(b+(e+k)/10)/10)%10=8 := by
    by_cases hf : 3+(3+(b+(e+k)/10)/10)%10=8
    · exact hf
    · simp [localStep,collar,hf] at hs
  have remainder : (3+(b+(e+k)/10)/10)%10=3+(b+(e+k)/10)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [remainder] at first
  omega

/-- Additional interfaces for the corrected physical84 trace. These expose
existing original90/91 and original92/93 obstructions, with zero repeated
classification credit. The original head10/15 declarations stay exact. -/
theorem prefix_orbit_phase90_one_or_phase92_six_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (heads : (A (90 : Fin 228) : Nat)=1 ∨ (A (92 : Fin 228) : Nat)=6) : False := by
  rcases heads with a90|a92
  · have e90 := h (90 : Fin 228)
    change LocalEdge true false 2 (A 90) (B 90) (A 91) (B 91) at e90
    obtain ⟨k90,hk90,first90,_second90⟩ := high_arithmetic 2 _ _ _ _ e90
    have b90bound : (B (90 : Fin 228) : Nat)≤18 :=
      Nat.le_of_lt_succ (B 90).isLt
    have q90bound : ((B 90 : Nat)+k90)/10≤1 := by omega
    have inner90 : ((A 90 : Nat)+((B 90 : Nat)+k90)/10)/10=0 := by
      rw [a90]
      omega
    have a91 : (A (91 : Fin 228) : Nat)=3 := by
      rw [inner90,a90] at first90
      simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using first90
    have e91 := h (91 : Fin 228)
    change LocalEdge false true 4 (A 91) (B 91) (A 92) (B 92) at e91
    rw [a91] at e91
    exact moving91_head_three_impossible _ _ _
      (Nat.le_of_lt_succ (B 91).isLt) e91
  · have e92 := h (92 : Fin 228)
    change LocalEdge true false 8 (A 92) (B 92) (A 93) (B 93) at e92
    obtain ⟨k92,hk92,first92,_second92⟩ := high_arithmetic 8 _ _ _ _ e92
    have b92bound : (B (92 : Fin 228) : Nat)≤18 :=
      Nat.le_of_lt_succ (B 92).isLt
    have q92bound : ((B 92 : Nat)+k92)/10≤1 := by omega
    have inner92 : ((A 92 : Nat)+((B 92 : Nat)+k92)/10)/10=0 := by
      rw [a92]
      omega
    have a93 : (A (93 : Fin 228) : Nat)=14 := by
      rw [inner92,a92] at first92
      simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using first92
    exact phase93_nine_fourteen_impossible A B h (Or.inr a93)

theorem right228_phase90_one_or_phase92_six_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (heads : coeff (R 90) 0=1 ∨ coeff (R 92) 0=6) : False := by
  have hr := returning_right R h
  have hp := returning_right_prefix_orbit (0 : Fin 2) R hr hw
  exact prefix_orbit_phase90_one_or_phase92_six_impossible
    (capA 0 R hr) (capB 0 R hr) hp
    (by simpa only [capA,coeff_zero] using heads)

#print axioms prefix_orbit_phase90_one_or_phase92_six_impossible
#print axioms right228_phase90_one_or_phase92_six_impossible

#print axioms prefix_orbit_phase92_head_ten_fifteen_impossible
#print axioms right228_phase92_head_ten_fifteen_impossible
end N76RightPhaseNinetyTwoHeadTenFifteenCut
