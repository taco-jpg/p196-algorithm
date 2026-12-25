import P196.UniformCapPrefixGraph.Orbit
import P196.UniformCapGluing.RightInteriorCoherence
import P196.UniformCapGluing.RightPeriodSplit

/-!
Source-only propagation of the complementary phase16 head5 branch.
Original prefix edges and the actual high-moving22 collar force
heads16..22 = [5,10,2,4,8,16,14], with second-coefficient restrictions.
This complements the distinct head6-to-head5 trajectory. No q14,
rank certificate, fixed common width or cap witness is assumed.
Native compilation and official kernel replay remain pending.
-/
namespace N76RightPhaseSixteenFiveToTwentyTwo
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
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

private theorem moving22_heads (a b y z : Nat)
    (ha : a≤18) (hb : b≤18)
    (h : LocalEdge true true 14 a b y z) : a=5 ∨ a=14 := by
  rcases h with ⟨e,k,he,hk,_hm,hs⟩
  have hc : (e+k)/10≤1 := by omega
  have hd : (b+(e+k)/10)/10≤1 := by omega
  have hf :
      (a+14/10)%10+(14+(a+(b+(e+k)/10)/10)/10)%10 =
        (14+14/10)%10+(14+14/10)%10 := by
    by_cases hfirst :
        (a+14/10)%10+(14+(a+(b+(e+k)/10)/10)/10)%10 =
          (14+14/10)%10+(14+14/10)%10
    · exact hfirst
    · simp [localStep,hfirst] at hs
  have hh : (a+(b+(e+k)/10)/10)/10≤1 := by omega
  rcases carry_cases ((a+(b+(e+k)/10)/10)/10) hh with h0|h1
  · rw [h0] at hf
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hf
    omega
  · rw [h1] at hf
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hf
    omega

private theorem high16_head (b y z : Nat) (hb : b≤18)
    (h : LocalEdge true false 14 5 b y z) : y=10 := by
  obtain ⟨k,hk,hy,_hz⟩ := high_arithmetic 14 5 b y z h
  have hc : (b+k)/10≤1 := by omega
  have ha : (5+(b+k)/10)/10=0 := by omega
  simpa only [ha,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hy

private theorem low17_head (b y z : Nat) (hb : b≤18)
    (h : LocalEdge false false 10 10 b y z) :
    1≤y ∧ y≤2 ∧ (y=2 → 9≤b) := by
  obtain ⟨k,hk,hy,_hz⟩ := low_arithmetic 10 10 b y z h
  have hc : (b+k)/10≤1 := by omega
  rcases carry_cases ((b+k)/10) hc with h0|h1
  · rw [h0] at hy
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy
    omega
  · rw [h1] at hy
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy
    omega

private theorem high18_head (a b y z : Nat)
    (al : 1≤a) (au : a≤2) (hb : b≤18)
    (h : LocalEdge true false 2 a b y z) : y=a+2 := by
  obtain ⟨k,hk,hy,_hz⟩ := high_arithmetic 2 a b y z h
  have hc : (b+k)/10≤1 := by omega
  have ha : (a+(b+k)/10)/10=0 := by omega
  simp only [ha,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    Nat.add_zero] at hy
  omega

private theorem low19_head (a b y z : Nat)
    (al : 3≤a) (au : a≤4) (hb : b≤18)
    (h : LocalEdge false false 4 a b y z) :
    2*a≤y ∧ y≤2*a+1 ∧ (y=8 → a=4 ∧ b≤9) := by
  obtain ⟨k,hk,hy,_hz⟩ := low_arithmetic 4 a b y z h
  have hc : (b+k)/10≤1 := by omega
  rcases carry_cases ((b+k)/10) hc with h0|h1
  · rw [h0] at hy
    simp only [Nat.reduceDiv,Nat.add_zero] at hy
    omega
  · rw [h1] at hy
    simp only [Nat.reduceDiv] at hy
    omega

private theorem high20_head (a b y z : Nat)
    (al : 6≤a) (au : a≤9) (hb : b≤18)
    (h : LocalEdge true false 8 a b y z) :
    14≤y ∧ y≤18 ∧ (y=16 → a=8) := by
  obtain ⟨k,hk,hy,_hz⟩ := high_arithmetic 8 a b y z h
  have hc : (b+k)/10≤1 := by omega
  have ha : (a+(b+k)/10)/10≤1 := by omega
  rcases carry_cases ((a+(b+k)/10)/10) ha with h0|h1
  · rw [h0] at hy
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hy
    omega
  · rw [h1] at hy
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hy
    omega

private theorem low21_forced (a b y z : Nat)
    (al : 14≤a) (au : a≤18) (hb : b≤18)
    (hy : y=5 ∨ y=14) (h : LocalEdge false false 16 a b y z) :
    a=16 ∧ y=14 ∧ 9≤b := by
  obtain ⟨k,hk,he,_hz⟩ := low_arithmetic 16 a b y z h
  have hc : (b+k)/10≤1 := by omega
  rcases carry_cases ((b+k)/10) hc with h0|h1
  · rw [h0] at he
    simp only [Nat.reduceDiv,Nat.add_zero] at he
    omega
  · rw [h1] at he
    simp only [Nat.reduceDiv] at he
    omega

/-- The original moving22 collar selects the exact head path from
head16=5 and forces three second-coefficient restrictions. -/
theorem prefix_orbit_phase16_five_to_phase22_fourteen
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a16 : (A (16 : Fin 228) : Nat)=5) :
    (A (17 : Fin 228) : Nat)=10 ∧
    (A (18 : Fin 228) : Nat)=2 ∧
    (A (19 : Fin 228) : Nat)=4 ∧
    (A (20 : Fin 228) : Nat)=8 ∧
    (A (21 : Fin 228) : Nat)=16 ∧
    (A (22 : Fin 228) : Nat)=14 ∧
    9≤(B (17 : Fin 228) : Nat) ∧
    (B (19 : Fin 228) : Nat)≤9 ∧
    9≤(B (21 : Fin 228) : Nat) := by
  have bbound (t : Fin 228) : (B t : Nat)≤18 := Nat.le_of_lt_succ (B t).isLt
  have h16 := h (16 : Fin 228)
  change LocalEdge true false 14 (A 16) (B 16) (A 17) (B 17) at h16
  rw [a16] at h16
  have a17 := high16_head _ _ _ (bbound 16) h16
  have h17 := h (17 : Fin 228)
  change LocalEdge false false 10 (A 17) (B 17) (A 18) (B 18) at h17
  rw [a17] at h17
  have s17 := low17_head _ _ _ (bbound 17) h17
  have h18 := h (18 : Fin 228)
  change LocalEdge true false 2 (A 18) (B 18) (A 19) (B 19) at h18
  have s18 := high18_head _ _ _ _ s17.1 s17.2.1 (bbound 18) h18
  have a19lo : 3≤(A (19 : Fin 228) : Nat) := by omega
  have a19hi : (A (19 : Fin 228) : Nat)≤4 := by omega
  have h19 := h (19 : Fin 228)
  change LocalEdge false false 4 (A 19) (B 19) (A 20) (B 20) at h19
  have s19 := low19_head _ _ _ _ a19lo a19hi (bbound 19) h19
  have a20lo : 6≤(A (20 : Fin 228) : Nat) := by omega
  have a20hi : (A (20 : Fin 228) : Nat)≤9 := by omega
  have h20 := h (20 : Fin 228)
  change LocalEdge true false 8 (A 20) (B 20) (A 21) (B 21) at h20
  have s20 := high20_head _ _ _ _ a20lo a20hi (bbound 20) h20
  have h22 := h (22 : Fin 228)
  change LocalEdge true true 14 (A 22) (B 22) (A 23) (B 23) at h22
  have s22 := moving22_heads _ _ _ _
    (Nat.le_of_lt_succ (A 22).isLt) (bbound 22) h22
  have h21 := h (21 : Fin 228)
  change LocalEdge false false 16 (A 21) (B 21) (A 22) (B 22) at h21
  have s21 := low21_forced _ _ _ _ s20.1 s20.2.1 (bbound 21) s22 h21
  have a20 : (A (20 : Fin 228) : Nat)=8 := s20.2.2 s21.1
  have s19forced := s19.2.2 a20
  have a18 : (A (18 : Fin 228) : Nat)=2 := by omega
  exact ⟨a17,a18,s19forced.1,a20,s21.1,s21.2.1,
    s17.2.2 a18,s19forced.2,s21.2.2⟩

/-- Physical version retaining every original228 edge and arbitrary
actual widths>=3. It is a conditional trace, not a cap witness. -/
theorem right228_phase16_five_to_phase22_fourteen
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a16 : coeff (R 16) 0=5) :
    coeff (R 17) 0=10 ∧ coeff (R 18) 0=2 ∧
    coeff (R 19) 0=4 ∧ coeff (R 20) 0=8 ∧
    coeff (R 21) 0=16 ∧ coeff (R 22) 0=14 ∧
    9≤coeff (R 17) 1 ∧ coeff (R 19) 1≤9 ∧ 9≤coeff (R 21) 1 := by
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have start : (capA 0 R ret (16 : Fin 228) : Nat)=5 := by
    change (R 16).headD 0=5
    simpa only [coeff_zero] using a16
  have trace := prefix_orbit_phase16_five_to_phase22_fourteen
    (capA 0 R ret) (capB 0 R ret) orbit start
  change (R 17).headD 0=10 ∧ (R 18).headD 0=2 ∧
    (R 19).headD 0=4 ∧ (R 20).headD 0=8 ∧
    (R 21).headD 0=16 ∧ (R 22).headD 0=14 ∧
    9≤(R 17).tail.headD 0 ∧ (R 19).tail.headD 0≤9 ∧
    9≤(R 21).tail.headD 0 at trace
  simpa only [coeff_zero,coeff_one] using trace

end N76RightPhaseSixteenFiveToTwentyTwo
#print axioms N76RightPhaseSixteenFiveToTwentyTwo.prefix_orbit_phase16_five_to_phase22_fourteen
#print axioms N76RightPhaseSixteenFiveToTwentyTwo.right228_phase16_five_to_phase22_fourteen
