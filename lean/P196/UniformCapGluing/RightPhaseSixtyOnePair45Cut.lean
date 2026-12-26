import P196.UniformCapPrefixGraph.Orbit

/-!
Original phase61 pair[4,5] is incompatible with the moving68 collar.
The two local arithmetic supports are exact private copies of accepted
RightPhaseSixtyPrefix20ThirdCut and receive zero repeated mathematical credit.
This source is uncompiled until the canonical native gate accepts it.
-/
namespace N76RightPhaseSixtyOnePair45Cut
open N76UniformCapPrefixGraph N76UniformCapAccounting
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

private theorem first_two_steps
    (a62 b62 a63 b63 k61 k62 : Nat)
    (hk61 : k61≤1) (hk62 : k62≤1)
    (first61 : a62=(4+0)%10+(4+(5+k61)/10)%10)
    (second61 : b62=(5+(4+0)/10)%10+(5+k61)%10)
    (first62 : a63=(a62+0)%10+(8+(a62+(b62+k62)/10)/10)%10)
    (second62 : b63=(b62+(a62+0)/10)%10+(a62+(b62+k62)/10)%10) :
    a63=16 ∧ (b63=9 ∨ b63=10) := by
  have c61 : k61=0 ∨ k61=1 := by omega
  have c62 : k62=0 ∨ k62=1 := by omega
  rcases c61 with rfl|rfl <;> rcases c62 with rfl|rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,Nat.zero_add] at first61 second61
    subst a62
    subst b62
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,Nat.zero_add] at first62 second62
    constructor <;> omega

private theorem third_step_cases
    (b63 a64 b64 k63 : Nat) (hk63 : k63≤1)
    (hb63 : b63=9 ∨ b63=10)
    (first63 : a64=(16+1)%10+(16+(b63+k63)/10)%10)
    (second63 : b64=(b63+(16+1)/10)%10+(b63+k63)%10) :
    (a64=13 ∧ b64=9) ∨ (a64=14 ∧ b64≤2) := by
  have ck : k63=0 ∨ k63=1 := by omega
  rcases hb63 with rfl|rfl <;> rcases ck with rfl|rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,Nat.zero_add] at first63 second63
    omega

/-- The original61[4,5] prefix cannot extend through the moving68 collar. -/
theorem prefix_orbit_phase61_pair45_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a61 : (A (61 : Fin 228) : Nat)=4)
    (b61 : (B (61 : Fin 228) : Nat)=5) : False := by
  have boundB (t : Fin 228) : (B t : Nat)≤18 :=
    Nat.le_of_lt_succ (B t).isLt
  have e61 := h (61 : Fin 228)
  change LocalEdge false false 4 (A 61) (B 61) (A 62) (B 62) at e61
  obtain ⟨k61,hk61,first61,second61,_collar61⟩ :=
    low_arithmetic_with_collar 4 _ _ _ _ e61
  have e62 := h (62 : Fin 228)
  change LocalEdge true false 8 (A 62) (B 62) (A 63) (B 63) at e62
  obtain ⟨k62,hk62,first62,second62⟩ := high_arithmetic 8 _ _ _ _ e62
  simp only [a61,b61,Nat.reduceDiv] at first61 second61
  simp only [Nat.reduceDiv] at first62 second62
  obtain ⟨a63,b63⟩ := first_two_steps (A 62) (B 62) (A 63) (B 63)
    k61 k62 hk61 hk62 first61 second61 first62 second62
  clear e61 e62 first61 second61 first62 second62 _collar61

  have e63 := h (63 : Fin 228)
  change LocalEdge false false 16 (A 63) (B 63) (A 64) (B 64) at e63
  obtain ⟨k63,hk63,first63,second63,_collar63⟩ :=
    low_arithmetic_with_collar 16 _ _ _ _ e63
  simp only [a63,Nat.reduceDiv] at first63 second63
  have cases64 := third_step_cases (B 63) (A 64) (B 64)
    k63 hk63 b63 first63 second63
  clear e63 first63 second63 _collar63 a63 b63
  have e64 := h (64 : Fin 228)
  change LocalEdge true false 14 (A 64) (B 64) (A 65) (B 65) at e64
  obtain ⟨k64,hk64,first64,second64⟩ := high_arithmetic 14 _ _ _ _ e64
  have e65 := h (65 : Fin 228)
  change LocalEdge false false 10 (A 65) (B 65) (A 66) (B 66) at e65
  obtain ⟨k65,hk65,first65,second65,collar65⟩ :=
    low_arithmetic_with_collar 10 _ _ _ _ e65
  rcases cases64 with ⟨a64,b64⟩|⟨a64,b64⟩
  · have q64 : (9+k64)/10=0 ∨ (9+k64)/10=1 := by omega
    have pair65 : (A 65 : Nat)=9 ∧ (B 65 : Nat)≤4 := by
      rcases q64 with q|q <;>
        simp only [a64,b64,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
          at first64 second64 <;> constructor <;> omega
    have q65 : ((B 65 : Nat)+k65)/10=0 := by omega
    have bad : (0 : Nat)=1 := by
      simpa only [pair65.1,q65,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
        using collar65
    omega
  · have q64 : ((B 64 : Nat)+k64)/10=0 := by omega
    have a65 : (A 65 : Nat)=10 := by
      simpa only [a64,q64,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
        using first64
    have b65 : 5≤(B 65 : Nat) ∧ (B 65 : Nat)≤7 := by
      have m : ((B 64 : Nat)+1)%10=(B 64 : Nat)+1 :=
        Nat.mod_eq_of_lt (by omega)
      simp only [a64,q64,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,m]
        at second64
      omega
    clear e64 first64 second64 a64 b64 q64
    have q65 : ((B 65 : Nat)+k65)/10=0 := by omega
    have a66 : (A 66 : Nat)=1 := by
      simpa only [a65,q65,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
        using first65
    have b66 : 11≤(B 66 : Nat) ∧ (B 66 : Nat)≤16 := by
      have m1 : ((B 65 : Nat)+1)%10=(B 65 : Nat)+1 :=
        Nat.mod_eq_of_lt (by omega)
      have m2 : ((B 65 : Nat)+k65)%10=(B 65 : Nat)+k65 :=
        Nat.mod_eq_of_lt (by omega)
      simp only [a65,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,m1,m2]
        at second65
      omega
    clear e65 first65 second65 collar65 a65 b65 q65

    have e66 := h (66 : Fin 228)
    change LocalEdge true false 2 (A 66) (B 66) (A 67) (B 67) at e66
    obtain ⟨k66,hk66,first66,second66⟩ := high_arithmetic 2 _ _ _ _ e66
    have q66 : ((B 66 : Nat)+k66)/10=1 := by omega
    have a67 : (A 67 : Nat)=3 := by
      simpa only [a66,q66,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
        Nat.add_zero] using first66
    have b67 : 3≤(B 67 : Nat) ∧ (B 67 : Nat)≤8 := by
      simp only [a66,q66,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
        Nat.add_zero] at second66
      omega
    clear e66 first66 second66 a66 b66 q66

    have e67 := h (67 : Fin 228)
    change LocalEdge false false 4 (A 67) (B 67) (A 68) (B 68) at e67
    obtain ⟨k67,hk67,first67,_second67,_collar67⟩ :=
      low_arithmetic_with_collar 4 _ _ _ _ e67
    have q67 : ((B 67 : Nat)+k67)/10=0 := by omega
    have a68 : (A 68 : Nat)=6 := by
      simpa only [a67,q67,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
        Nat.add_zero] using first67
    clear e67 first67 _second67 _collar67 a67 b67 q67

    have e68 := h (68 : Fin 228)
    change LocalEdge true true 8 (A 68) (B 68) (A 69) (B 69) at e68
    rcases e68 with ⟨e,k,he,hk,_hm,hs⟩
    have inner : (e+k)/10≤1 := by omega
    have q68 : ((B 68 : Nat)+(e+k)/10)/10=0 ∨
        ((B 68 : Nat)+(e+k)/10)/10=1 := by
      have bb := boundB 68
      omega
    rcases q68 with q|q <;> simp [localStep,a68,q] at hs

end N76RightPhaseSixtyOnePair45Cut

#print axioms N76RightPhaseSixtyOnePair45Cut.prefix_orbit_phase61_pair45_impossible
