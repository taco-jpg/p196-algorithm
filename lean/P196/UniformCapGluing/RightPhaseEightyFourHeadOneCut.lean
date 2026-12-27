import P196.UniformCapPrefixGraph.Orbit
import P196.UniformCapGluing.RightInteriorCoherence
import P196.UniformCapGluing.RightPeriodSplit

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
A compact original84 head-one interface for the already retained two-cell
rank classification. It keeps every original84--89 clock and uses only the
first-head bounds. No new classification credit is claimed.
The previous original84 pair17/18 sources remain unchanged.
-/
namespace N76RightPhaseEightyFourHeadOneCut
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

theorem prefix_orbit_phase84_head_one_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a84 : (A (84 : Fin 228) : Nat)=1) : False := by
  have e84 := h (84 : Fin 228)
  change LocalEdge true false 2 (A 84) (B 84) (A 85) (B 85) at e84
  obtain ⟨k84,hk84,first84,_second84⟩ := high_arithmetic 2 _ _ _ _ e84
  have b84bound : (B (84 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 84).isLt
  have q84bound : ((B 84 : Nat)+k84)/10≤1 := by omega
  have inner84 : (1+((B 84 : Nat)+k84)/10)/10=0 := by omega
  rw [a84] at first84
  simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first84
  rw [inner84] at first84
  have a85 : (A (85 : Fin 228) : Nat)=3 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using first84
  clear e84 first84 _second84

  have e85 := h (85 : Fin 228)
  change LocalEdge false false 4 (A 85) (B 85) (A 86) (B 86) at e85
  obtain ⟨k85,hk85,first85,_second85,_collar85⟩ :=
    low_arithmetic_with_collar 4 _ _ _ _ e85
  have b85bound : (B (85 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 85).isLt
  have q85bound : ((B 85 : Nat)+k85)/10≤1 := by omega
  rw [a85] at first85
  simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first85
  have rem85 : (3+((B 85 : Nat)+k85)/10)%10=
      3+((B 85 : Nat)+k85)/10 := Nat.mod_eq_of_lt (by omega)
  rw [rem85] at first85
  have a86lo : 6≤(A (86 : Fin 228) : Nat) := by omega
  have a86hi : (A (86 : Fin 228) : Nat)≤7 := by omega
  clear e85 first85 _second85 _collar85

  have e86 := h (86 : Fin 228)
  change LocalEdge true false 8 (A 86) (B 86) (A 87) (B 87) at e86
  obtain ⟨k86,hk86,first86,_second86⟩ := high_arithmetic 8 _ _ _ _ e86
  have b86bound : (B (86 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 86).isLt
  have q86bound : ((B 86 : Nat)+k86)/10≤1 := by omega
  have inner86 : ((A 86 : Nat)+((B 86 : Nat)+k86)/10)/10=0 := by omega
  rw [inner86] at first86
  simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at first86
  have rem86 : (A (86 : Fin 228) : Nat)%10=(A (86 : Fin 228) : Nat) :=
    Nat.mod_eq_of_lt (by omega)
  rw [rem86] at first86
  have cases87 : (A (87 : Fin 228) : Nat)=14 ∨ (A (87 : Fin 228) : Nat)=15 := by omega
  clear e86 first86 _second86

  have e87 := h (87 : Fin 228)
  change LocalEdge false false 16 (A 87) (B 87) (A 88) (B 88) at e87
  obtain ⟨k87,hk87,first87,_second87,_collar87⟩ :=
    low_arithmetic_with_collar 16 _ _ _ _ e87
  have b87bound : (B (87 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 87).isLt
  let q87 := ((B 87 : Nat)+k87)/10
  have q87bound : q87≤1 := by
    change ((B 87 : Nat)+k87)/10≤1
    omega
  change (A (88 : Fin 228) : Nat)=((A 87 : Nat)+1)%10+((A 87 : Nat)+q87)%10 at first87
  have q87cases : q87=0 ∨ q87=1 := by omega
  have a88bounds : 9≤(A (88 : Fin 228) : Nat) ∧ (A (88 : Fin 228) : Nat)≤12 := by
    rcases cases87 with ha|ha <;> rcases q87cases with hq|hq <;>
      rw [ha,hq] at first87 <;>
      simp only [Nat.reduceAdd,Nat.reduceMod] at first87 <;> omega
  clear e87 first87 _second87 _collar87

  have e88 := h (88 : Fin 228)
  change LocalEdge true false 14 (A 88) (B 88) (A 89) (B 89) at e88
  obtain ⟨k88,hk88,first88,_second88⟩ := high_arithmetic 14 _ _ _ _ e88
  have b88bound : (B (88 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 88).isLt
  let q88 := ((B 88 : Nat)+k88)/10
  have q88bound : q88≤1 := by
    change ((B 88 : Nat)+k88)/10≤1
    omega
  change (A (89 : Fin 228) : Nat)=
    ((A 88 : Nat)+1)%10+(14+((A 88 : Nat)+q88)/10)%10 at first88
  have q88cases : q88=0 ∨ q88=1 := by omega
  have cases88 : (A (88 : Fin 228) : Nat)=9 ∨ (A 88 : Nat)=10 ∨
      (A 88 : Nat)=11 ∨ (A 88 : Nat)=12 := by omega
  have a89hi : (A (89 : Fin 228) : Nat)≤8 := by
    rcases cases88 with ha|ha|ha|ha <;> rcases q88cases with hq|hq <;>
      rw [ha,hq] at first88 <;>
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first88 <;> omega
  clear e88 first88 _second88

  have e89 := h (89 : Fin 228)
  change LocalEdge false false 10 (A 89) (B 89) (A 90) (B 90) at e89
  obtain ⟨k89,hk89,_first89,_second89,collar89⟩ :=
    low_arithmetic_with_collar 10 _ _ _ _ e89
  have b89bound : (B (89 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 89).isLt
  have q89bound : ((B 89 : Nat)+k89)/10≤1 := by omega
  have inner89 : ((A 89 : Nat)+((B 89 : Nat)+k89)/10)/10=0 := by omega
  rw [inner89] at collar89
  have bad : (0 : Nat)=1 := by
    simpa only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using collar89
  omega

theorem right228_phase84_head_one_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ t : Fin 228,3≤(R t).length)
    (a84 : coeff (R 84) 0=1) : False := by
  have hr := returning_right R h
  have hp := returning_right_prefix_orbit (0 : Fin 2) R hr hw
  exact prefix_orbit_phase84_head_one_impossible
    (capA 0 R hr) (capB 0 R hr) hp
    (by simpa only [capA,coeff_zero] using a84)

#print axioms prefix_orbit_phase84_head_one_impossible
#print axioms right228_phase84_head_one_impossible
end N76RightPhaseEightyFourHeadOneCut
