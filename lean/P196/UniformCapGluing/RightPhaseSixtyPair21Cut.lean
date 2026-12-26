import P196.UniformCapGluing.RightPhaseFiftyFourHeadSelection

/-!
Source-only structural extraction after two original module timeouts.
The existing phase60 pair[2,1] contradiction is unchanged, with its own
small arithmetic supports. This is not a new mathematical claim, and
no declaration is identified as the cause of either prior timeout.
-/
namespace N76RightPhaseFiftySevenPrefix1616ThirdCut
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

private theorem isolated_quotient_bound
    (b k : Nat) (hb : b≤18) (hk : k≤1) : (b+k)/10≤1 := by omega

private theorem isolated_quotient_cases
    (b k : Nat) (hb : b≤18) (hk : k≤1) :
    (b+k)/10=0 ∨ (b+k)/10=1 := by omega

private theorem isolated_one_middle
    (q : Nat) (hq : q≤1) : (1+q)/10=0 := by omega

private theorem isolated_head62
    (a b k y : Nat) (ha : a=3) (hb : b≤18) (hk : k≤1)
    (hy : y=(a+4/10)%10+(a+(b+k)/10)%10) :
    y=6 ∨ y=7 := by
  have q := isolated_quotient_cases b k hb hk
  rcases q with q|q <;>
    simp only [ha,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
      Nat.add_zero] at hy <;> omega

private theorem isolated_head63
    (a b k y : Nat) (ha : a=6 ∨ a=7) (hb : b≤18) (hk : k≤1)
    (hy : y=(a+8/10)%10+(8+(a+(b+k)/10)/10)%10) :
    y=14 ∨ y=15 := by
  have q := isolated_quotient_cases b k hb hk
  rcases ha with a|a <;> rcases q with q|q <;>
    simp only [a,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
      Nat.add_zero] at hy <;> omega

private theorem isolated_head64
    (a b k y : Nat) (ha : a=14 ∨ a=15) (hb : b≤18) (hk : k≤1)
    (hy : y=(a+16/10)%10+(a+(b+k)/10)%10) :
    y=9 ∨ y=10 ∨ y=11 ∨ y=12 := by
  have q := isolated_quotient_cases b k hb hk
  rcases ha with a|a <;> rcases q with q|q <;>
    simp only [a,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hy <;> omega

private theorem isolated_head65
    (a b k y : Nat) (ha : a=9 ∨ a=10 ∨ a=11 ∨ a=12)
    (hb : b≤18) (hk : k≤1)
    (hy : y=(a+14/10)%10+(14+(a+(b+k)/10)/10)%10) :
    y≤8 := by
  have q := isolated_quotient_cases b k hb hk
  rcases ha with a|a|a|a <;> rcases q with q|q <;>
    simp only [a,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hy <;> omega

private theorem isolated_collar65
    (a b k : Nat) (ha : a≤8) (hb : b≤18) (hk : k≤1)
    (hc : (10+(a+(b+k)/10)/10)%10=(10+10/10)%10) : False := by
  have qb := isolated_quotient_bound b k hb hk
  have outer : (a+(b+k)/10)/10=0 := by omega
  simp only [outer,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hc
  omega

private theorem phase61_head_three_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a61 : (A (61 : Fin 228) : Nat)=3) : False := by
  have boundB (t : Fin 228) : (B t : Nat)≤18 :=
    Nat.le_of_lt_succ (B t).isLt
  have e61 := h (61 : Fin 228)
  change LocalEdge false false 4 (A 61) (B 61) (A 62) (B 62) at e61
  obtain ⟨k61,hk61,first61,_second61,_collar61⟩ :=
    low_arithmetic_with_collar 4 _ _ _ _ e61
  have a62 := isolated_head62 (A 61) (B 61) k61 (A 62)
    a61 (boundB 61) hk61 first61
  clear e61 first61 _second61 _collar61

  have e62 := h (62 : Fin 228)
  change LocalEdge true false 8 (A 62) (B 62) (A 63) (B 63) at e62
  obtain ⟨k62,hk62,first62,_second62⟩ := high_arithmetic 8 _ _ _ _ e62
  have a63 := isolated_head63 (A 62) (B 62) k62 (A 63)
    a62 (boundB 62) hk62 first62
  clear e62 first62 _second62 a62

  have e63 := h (63 : Fin 228)
  change LocalEdge false false 16 (A 63) (B 63) (A 64) (B 64) at e63
  obtain ⟨k63,hk63,first63,_second63,_collar63⟩ :=
    low_arithmetic_with_collar 16 _ _ _ _ e63
  have a64 := isolated_head64 (A 63) (B 63) k63 (A 64)
    a63 (boundB 63) hk63 first63
  clear e63 first63 _second63 _collar63 a63

  have e64 := h (64 : Fin 228)
  change LocalEdge true false 14 (A 64) (B 64) (A 65) (B 65) at e64
  obtain ⟨k64,hk64,first64,_second64⟩ := high_arithmetic 14 _ _ _ _ e64
  have a65 := isolated_head65 (A 64) (B 64) k64 (A 65)
    a64 (boundB 64) hk64 first64
  clear e64 first64 _second64 a64

  have e65 := h (65 : Fin 228)
  change LocalEdge false false 10 (A 65) (B 65) (A 66) (B 66) at e65
  obtain ⟨k65,hk65,_first65,_second65,collar65⟩ :=
    low_arithmetic_with_collar 10 _ _ _ _ e65
  exact isolated_collar65 (A 65) (B 65) k65 a65 (boundB 65) hk65 collar65

theorem prefix_orbit_phase60_ne_2_1
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a60 : (A (60 : Fin 228) : Nat)=2)
    (b60 : (B (60 : Fin 228) : Nat)=1) : False := by
  have e60 := h (60 : Fin 228)
  change LocalEdge true true 2 (A 60) (B 60) (A 61) (B 61) at e60
  rcases e60 with ⟨e,k,he,hk,_hm,hs⟩
  have q60bound : (e+k)/10≤1 := isolated_quotient_bound e k he hk
  have middle60 : (1+(e+k)/10)/10=0 := isolated_one_middle ((e+k)/10) q60bound
  have pair61 : 3=(A 61 : Nat) ∧
      e%10+(1+(e+k)/10)%10=(B 61 : Nat) := by
    simpa [localStep,a60,b60,middle60] using hs
  exact phase61_head_three_impossible A B h pair61.1.symm

#print axioms prefix_orbit_phase60_ne_2_1
end N76RightPhaseFiftySevenPrefix1616ThirdCut
