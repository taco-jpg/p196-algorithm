import P196.UniformCapPrefixGraph.Orbit
import P196.UniformCapGluing.RightInteriorCoherence
import P196.UniformCapGluing.RightPeriodSplit

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
A compact interface for the already retained original84 pair[2,1]
classification. The proof keeps the original84--91 clocks, including
the moving91 discarded first output. Zero new classification credit.
-/
namespace N76RightPhaseEightyFourPrefix21Cut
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

theorem prefix_orbit_phase84_prefix21_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a84 : (A (84 : Fin 228) : Nat)=2)
    (b84 : (B (84 : Fin 228) : Nat)=1) : False := by
  have e84 := h (84 : Fin 228)
  change LocalEdge true false 2 (A 84) (B 84) (A 85) (B 85) at e84
  obtain ⟨k84,hk84,first84,second84⟩ := high_arithmetic 2 _ _ _ _ e84
  have pair85 : (A (85 : Fin 228) : Nat)=4 ∧ (B (85 : Fin 228) : Nat)=3 := by
    have ks : k84=0 ∨ k84=1 := by omega
    rcases ks with hk|hk <;> rw [a84,b84,hk] at first84 second84 <;>
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first84 second84 <;> omega
  rcases pair85 with ⟨a85,b85⟩
  clear e84 first84 second84

  have e85 := h (85 : Fin 228)
  change LocalEdge false false 4 (A 85) (B 85) (A 86) (B 86) at e85
  obtain ⟨k85,hk85,first85,second85,_collar85⟩ :=
    low_arithmetic_with_collar 4 _ _ _ _ e85
  have pair86 : (A (86 : Fin 228) : Nat)=8 ∧
      ((B (86 : Fin 228) : Nat)=6 ∨ (B (86 : Fin 228) : Nat)=7) := by
    have ks : k85=0 ∨ k85=1 := by omega
    rcases ks with hk|hk <;> rw [a85,b85,hk] at first85 second85 <;>
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first85 second85 <;> omega
  rcases pair86 with ⟨a86,b86⟩
  clear e85 first85 second85 _collar85

  have e86 := h (86 : Fin 228)
  change LocalEdge true false 8 (A 86) (B 86) (A 87) (B 87) at e86
  obtain ⟨k86,hk86,first86,second86⟩ := high_arithmetic 8 _ _ _ _ e86
  have pair87 : (A (87 : Fin 228) : Nat)=16 ∧
      ((B (87 : Fin 228) : Nat)=14 ∨ (B (87 : Fin 228) : Nat)=15) := by
    have ks : k86=0 ∨ k86=1 := by omega
    rcases b86 with hb|hb <;> rcases ks with hk|hk <;>
      rw [a86,hb,hk] at first86 second86 <;>
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first86 second86 <;> omega
  rcases pair87 with ⟨a87,b87⟩
  clear e86 first86 second86

  have e87 := h (87 : Fin 228)
  change LocalEdge false false 16 (A 87) (B 87) (A 88) (B 88) at e87
  obtain ⟨k87,hk87,first87,second87,_collar87⟩ :=
    low_arithmetic_with_collar 16 _ _ _ _ e87
  have pair88 : (A (88 : Fin 228) : Nat)=14 ∧
      9≤(B (88 : Fin 228) : Nat) ∧ (B (88 : Fin 228) : Nat)≤12 := by
    have ks : k87=0 ∨ k87=1 := by omega
    rcases b87 with hb|hb <;> rcases ks with hk|hk <;>
      rw [a87,hb,hk] at first87 second87 <;>
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first87 second87 <;> omega
  rcases pair88 with ⟨a88,b88lo,b88hi⟩
  clear e87 first87 second87 _collar87

  have e88 := h (88 : Fin 228)
  change LocalEdge true false 14 (A 88) (B 88) (A 89) (B 89) at e88
  obtain ⟨k88,hk88,first88,second88⟩ := high_arithmetic 14 _ _ _ _ e88
  have pair89 : (A (89 : Fin 228) : Nat)=10 ∧ (B (89 : Fin 228) : Nat)≤8 := by
    have bs : (B (88 : Fin 228) : Nat)=9 ∨ (B 88 : Nat)=10 ∨
        (B 88 : Nat)=11 ∨ (B 88 : Nat)=12 := by omega
    have ks : k88=0 ∨ k88=1 := by omega
    rcases bs with hb|hb|hb|hb <;> rcases ks with hk|hk <;>
      rw [a88,hb,hk] at first88 second88 <;>
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first88 second88 <;> omega
  rcases pair89 with ⟨a89,b89hi⟩
  clear e88 first88 second88

  have e89 := h (89 : Fin 228)
  change LocalEdge false false 10 (A 89) (B 89) (A 90) (B 90) at e89
  obtain ⟨k89,hk89,first89,_second89,_collar89⟩ :=
    low_arithmetic_with_collar 10 _ _ _ _ e89
  have q89zero : ((B 89 : Nat)+k89)/10=0 := by omega
  have a90 : (A (90 : Fin 228) : Nat)=1 := by
    rw [a89,q89zero] at first89
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using first89
  clear e89 first89 _second89 _collar89

  have e90 := h (90 : Fin 228)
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
  clear e90 first90 _second90

  have e91 := h (91 : Fin 228)
  change LocalEdge false true 4 (A 91) (B 91) (A 92) (B 92) at e91
  rw [a91] at e91
  exact moving91_head_three_impossible _ _ _
    (Nat.le_of_lt_succ (B 91).isLt) e91

theorem right228_phase84_prefix21_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ t : Fin 228,3≤(R t).length)
    (a84 : coeff (R 84) 0=2) (b84 : coeff (R 84) 1=1) : False := by
  have hr := returning_right R h
  have hp := returning_right_prefix_orbit (0 : Fin 2) R hr hw
  exact prefix_orbit_phase84_prefix21_impossible
    (capA 0 R hr) (capB 0 R hr) hp
    (by simpa only [capA,coeff_zero] using a84)
    (by simpa only [capB,coeff_one] using b84)

#print axioms prefix_orbit_phase84_prefix21_impossible
#print axioms right228_phase84_prefix21_impossible
end N76RightPhaseEightyFourPrefix21Cut
