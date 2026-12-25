import P196.UniformCapGluing.RightPhaseTwentyThreeToThirty

/-!
SOURCE ONLY, UNCOMPILED.
The actual phase23 pair(12,9) is excluded by the original prefix edges.
The existing phase23..30 theorem forces head24=6 and head29=10;
the same orbit instead propagates pair24(6,0) to head29<=8.
Original variable widths>=3 are retained. No independent physical
carry assignment, common width, cap witness or actual196 entry is used.
-/
namespace N76RightPhaseTwentyThreePair129
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightPhaseTwentyThreeToThirty
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem carry_cases (k : Nat) (hk : k≤1) : k=0 ∨ k=1 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
      have hz : k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hk)
      subst k
      exact Or.inr rfl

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

private theorem low_arithmetic (u a b y z : Nat)
    (h : LocalEdge false false u a b y z) :
    ∃ k : Nat, k≤1 ∧
      y=(a+u/10)%10+(a+(b+k)/10)%10 ∧
      z=(b+(a+u/10)/10)%10+(b+k)%10 := by
  rcases h with ⟨e,k,_he,hk,_hm,hs⟩
  by_cases hc : (u+(a+(b+k)/10)/10)%10=(u+u/10)%10
  · have hp :
        (a+u/10)%10+(a+(b+k)/10)%10=y ∧
        (b+(a+u/10)/10)%10+(b+k)%10=z := by
      simpa [localStep,hc] using hs
    exact ⟨k,hk,hp.1.symm,hp.2.symm⟩
  · simp [localStep,hc] at hs

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

private theorem low23_pair129 (z : Nat)
    (h : LocalEdge false false 10 12 9 6 z) : z=0 := by
  obtain ⟨k,hk,hy,hz⟩ := low_arithmetic 10 12 9 6 z h
  rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy hz
    omega

private theorem high24_pair60 (y z : Nat)
    (h : LocalEdge true false 2 6 0 y z) : y=8 ∧ z=6 := by
  obtain ⟨k,hk,hy,hz⟩ := high_arithmetic 2 6 0 y z h
  rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy hz
    omega

private theorem low25_head8_second6 (y z : Nat)
    (h : LocalEdge false false 4 8 6 y z) : y=16 := by
  obtain ⟨k,hk,hy,hz⟩ := low_arithmetic 4 8 6 y z h
  rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy hz
    omega

private theorem high26_head16 (b y z : Nat) (hb : b≤18)
    (h : LocalEdge true false 8 16 b y z) : y=15 := by
  obtain ⟨k,hk,hy,_hz⟩ := high_arithmetic 8 16 b y z h
  have hc : (b+k)/10≤1 := by omega
  have ha : (16+(b+k)/10)/10=1 := by omega
  simp only [ha,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy
  omega

private theorem low27_head15 (b y z : Nat) (hb : b≤18)
    (h : LocalEdge false false 16 15 b y z) : y=11 ∨ y=12 := by
  obtain ⟨k,hk,hy,_hz⟩ := low_arithmetic 16 15 b y z h
  have hc : (b+k)/10≤1 := by omega
  rcases carry_cases ((b+k)/10) hc with zero|one
  · rw [zero] at hy
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy
    omega
  · rw [one] at hy
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy
    omega

private theorem high28_small_head (a b y z : Nat)
    (ha : a=11 ∨ a=12) (hb : b≤18)
    (h : LocalEdge true false 14 a b y z) : y≤8 := by
  obtain ⟨k,hk,hy,_hz⟩ := high_arithmetic 14 a b y z h
  have hc : (b+k)/10≤1 := by omega
  have hcarry : (a+(b+k)/10)/10=1 := by omega
  rw [hcarry] at hy
  rcases ha with rfl|rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy
    omega

/-- The original prefix orbit cannot contain phase23 pair(12,9).
Its forced forward head path contradicts the phase29 head10 collar. -/
theorem prefix_orbit_phase23_ne_12_9
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a23 : (A (23 : Fin 228) : Nat)=12)
    (b23 : (B (23 : Fin 228) : Nat)=9) : False := by
  have abound : (A (23 : Fin 228) : Nat)≤14 := by omega
  obtain ⟨_heads23,eq24,_eq25,a29,_a30,_b23⟩ :=
    prefix_orbit_phase23_small_to_phase30 A B h abound
  have a24 : (A (24 : Fin 228) : Nat)=6 := by omega
  have bound (t : Fin 228) : (B t : Nat)≤18 :=
    Nat.le_of_lt_succ (B t).isLt
  have h23 := h (23 : Fin 228)
  change LocalEdge false false 10 (A 23) (B 23) (A 24) (B 24) at h23
  rw [a23,b23,a24] at h23
  have b24 := low23_pair129 _ h23
  have h24 := h (24 : Fin 228)
  change LocalEdge true false 2 (A 24) (B 24) (A 25) (B 25) at h24
  rw [a24,b24] at h24
  have step24 := high24_pair60 _ _ h24
  have h25 := h (25 : Fin 228)
  change LocalEdge false false 4 (A 25) (B 25) (A 26) (B 26) at h25
  rw [step24.1,step24.2] at h25
  have a26 := low25_head8_second6 _ _ h25
  have h26 := h (26 : Fin 228)
  change LocalEdge true false 8 (A 26) (B 26) (A 27) (B 27) at h26
  rw [a26] at h26
  have a27 := high26_head16 _ _ _ (bound 26) h26
  have h27 := h (27 : Fin 228)
  change LocalEdge false false 16 (A 27) (B 27) (A 28) (B 28) at h27
  rw [a27] at h27
  have a28 := low27_head15 _ _ _ (bound 27) h27
  have h28 := h (28 : Fin 228)
  change LocalEdge true false 14 (A 28) (B 28) (A 29) (B 29) at h28
  have upper29 := high28_small_head _ _ _ _ a28 (bound 28) h28
  omega

/-- The pair exclusion for original Right228 rows at rotation0. -/
theorem right228_phase23_ne_12_9
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a23 : coeff (R 23) 0=12) (b23 : coeff (R 23) 1=9) : False := by
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have first : (capA 0 R ret (23 : Fin 228) : Nat)=12 := by
    change (R 23).headD 0=12
    simpa only [coeff_zero] using a23
  have second : (capB 0 R ret (23 : Fin 228) : Nat)=9 := by
    change (R 23).tail.headD 0=9
    simpa only [coeff_one] using b23
  exact prefix_orbit_phase23_ne_12_9
    (capA 0 R ret) (capB 0 R ret) orbit first second

end N76RightPhaseTwentyThreePair129
#print axioms N76RightPhaseTwentyThreePair129.prefix_orbit_phase23_ne_12_9
#print axioms N76RightPhaseTwentyThreePair129.right228_phase23_ne_12_9
