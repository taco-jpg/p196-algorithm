import P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay

/-! SOURCE_ONLY_UNCOMPILED. Carry-sensitive constraints for the saved
five-word local cycle. The accepted matched-nine obstruction is applied,
not reproved. No actual196 occurrence or exclusion of a single seventeen-
edge traversal is asserted. The last theorem rules out the closing edge
followed by the first growing edge with the SAME middle coefficient row. -/
namespace P196.Direct196Nongrowth.FiveEarlierCycleCarryPhase
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

private theorem back_step (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    backCarry q L i = (q i + backCarry q L (i + 1)) / 10 := by
  have he := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have hind : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, hind] using he

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hZero : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hZero
  have hind : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, hind] using he

private theorem nine_step (b : Nat) (hb : b ≤ 1) :
    (9+b)/10=b := by omega
private theorem four_step (b : Nat) (hb : b ≤ 1) :
    (4+b)/10=0 := by omega
private theorem first_back (b : Nat)
    (h : 7+10*(0+1)=2+14+1+b) : b=0 := by omega
private theorem second_back (b : Nat)
    (h : 12+10*(0+0)=9+2+0+b) : b=1 := by omega
private theorem third_back (b : Nat)
    (h : 9+10*(0+1)=9+9+0+b) : b=1 := by omega
private theorem bit_zero (b : Nat) (hb : b ≤ 1) (hne : b ≠ 1) :
    b=0 := by omega
private theorem closing_bits (b c : Nat) (hb : b ≤ 1) (hc : c ≤ 1)
    (h : 0+10*(1+b)=2*9+1+c) : b=1 ∧ c=1 := by omega
private theorem seam_false (b : Nat)
    (h : 0+10*(1+0)=2*9+1+b) : False := by omega

theorem pair_prefix_carry_profile
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5≤N)
    (h0 : q 0=5) (h1 : q 1=7) (h2 : q 2=12) (h3 : q 3=9) :
    carry q 3=1 ∧ carry q 4=1 ∧
    (q 4=4 → carry q 5=0 ∧ backCarry q N 3=0 ∧ backCarry q N 4=0) ∧
    (q 4=9 → carry q 5=1 ∧ backCarry q N 3=backCarry q N 4 ∧
      backCarry q N 4=backCarry q N 5) := by
  have h3N : 3<N := Nat.lt_of_lt_of_le (by decide : 3<5) hN
  have h4N : 4<N := Nat.lt_of_lt_of_le (by decide : 4<5) hN
  have hc3 : carry q 3=1 := by simp [carry,h0,h1,h2]
  have hc4 : carry q 4=1 := by simp [carry,h3,hc3]
  have hb34 : backCarry q N 3=backCarry q N 4 := by
    have hs := back_step q N 3 hq h3N
    rw [h3] at hs
    exact hs.trans (nine_step _ (back_bit q N 4 hq))
  refine ⟨hc3,hc4,?_,?_⟩
  · intro h4
    have hc5 : carry q 5=0 := by simp [carry,h4,hc4]
    have hb4 : backCarry q N 4=0 := by
      have hs := back_step q N 4 hq h4N
      rw [h4] at hs
      exact hs.trans (four_step _ (back_bit q N 5 hq))
    exact ⟨hc5,hb34.trans hb4,hb4⟩
  · intro h4
    have hc5 : carry q 5=1 := by simp [carry,h4,hc4]
    have hb45 : backCarry q N 4=backCarry q N 5 := by
      have hs := back_step q N 4 hq h4N
      rw [h4] at hs
      exact hs.trans (nine_step _ (back_bit q N 5 hq))
    exact ⟨hc5,hb34,hb45⟩

theorem closing_zero_forces_reflected_ones
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5≤N)
    (h0 : q 0=5) (h1 : q 1=7) (h2 : q 2=12) (h3 : q 3=9)
    (h4 : q 4=9) (hOut : nextColumns q N 3=0) :
    carry q 5=1 ∧ backCarry q N 3=1 ∧
      backCarry q N 4=1 ∧ backCarry q N 5=1 := by
  have hp := pair_prefix_carry_profile q N hq hN h0 h1 h2 h3
  have h3N : 3<N := Nat.lt_of_lt_of_le (by decide : 3<5) hN
  have hZero : carry q N=0 :=
    NormalizationBridge.outer_small_no_overflow q N hq (by rw [h0]; decide)
  have he := nongrowing_balance q N 3 hq h3N hZero
  rw [hOut,h3,hp.1,hp.2.1] at he
  obtain ⟨hb3,hb4⟩ := closing_bits
    (backCarry q N 3) (backCarry q N 4)
    (back_bit q N 3 hq) (back_bit q N 4 hq) he
  obtain ⟨hc5,_hb34,hb45⟩ := hp.2.2.2 h4
  exact ⟨hc5,hb3,hb4,hb45.symm.trans hb4⟩

theorem growing_fourteen_child_back_zero
    (m k : Nat → Nat) (N : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k) (hN : 4≤N)
    (hM0 : m 0=14) (hM1 : m 1=2) (hM2 : m 2=9) (hM3 : m 3=9)
    (hK1 : k 1=7) (hK2 : k 2=12) (hK3 : k 3=9)
    (hMap : ∀ r, r<N → nextColumns m N r=k r) :
    carry m N=1 ∧ carry m 3=0 ∧ backCarry m N 3=1 ∧
      backCarry k (N+1) 3=0 := by
  have h1N : 1<N := Nat.lt_of_lt_of_le (by decide : 1<4) hN
  have h2N : 2<N := Nat.lt_of_lt_of_le (by decide : 2<4) hN
  have h3N : 3<N := Nat.lt_of_lt_of_le (by decide : 3<4) hN
  have hg : carry m N=1 :=
    OverflowNormalizationNine.outer_large_overflow m N hm (by rw [hM0]; decide)
  have hl1 : carry m 1=1 := by simp [carry,hM0]
  have hl2 : carry m 2=0 := by simp [carry,hM1,hl1]
  have hl3 : carry m 3=0 := by simp [carry,hM2,hl2]
  have hl4 : carry m 4=0 := by simp [carry,hM3,hl3]
  have hb0 : backCarry m N 0=1 := by
    simpa only [backCarry,Nat.sub_zero] using hg
  have he1 := growing_balance m N 1 hm (by decide) h1N hg
  change nextColumns m N 1+10*(carry m 2+backCarry m N 0)=
    m 1+m 0+carry m 1+backCarry m N 1 at he1
  rw [hMap 1 h1N,hK1,hM1,hM0,hl2,hl1,hb0] at he1
  have hb1 := first_back (backCarry m N 1) he1
  have he2 := growing_balance m N 2 hm (by decide) h2N hg
  change nextColumns m N 2+10*(carry m 3+backCarry m N 1)=
    m 2+m 1+carry m 2+backCarry m N 2 at he2
  rw [hMap 2 h2N,hK2,hM2,hM1,hl3,hl2,hb1] at he2
  have hb2 := second_back (backCarry m N 2) he2
  have he3 := growing_balance m N 3 hm (by decide) h3N hg
  change nextColumns m N 3+10*(carry m 4+backCarry m N 2)=
    m 3+m 2+carry m 3+backCarry m N 3 at he3
  rw [hMap 3 h3N,hK3,hM3,hM2,hl4,hl3,hb2] at he3
  have hb3 := third_back (backCarry m N 3) he3
  have hkNot : backCarry k (N+1) 3 ≠ 1 := by
    intro hkOne
    exact GrowingMatchedNineFiniteRay.growing_matched_nine_ray_impossible
      m k N 3 hm hk hg hMap h3N hM3 hK3 hl3 hb3 hkOne
  have hkZero := bit_zero (backCarry k (N+1) 3)
    (back_bit k (N+1) 3 hk) hkNot
  exact ⟨hg,hl3,hb3,hkZero⟩

theorem repeated_cycle_seam_impossible
    (m k : Nat → Nat) (N : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k) (hN : 4≤N)
    (hM0 : m 0=14) (hM1 : m 1=2) (hM2 : m 2=9) (hM3 : m 3=9)
    (hK0 : k 0=5) (hK1 : k 1=7) (hK2 : k 2=12) (hK3 : k 3=9)
    (hMap : ∀ r, r<N → nextColumns m N r=k r)
    (hOut : nextColumns k (N+1) 3=0) : False := by
  have hp := growing_fourteen_child_back_zero
    m k N hm hk hN hM0 hM1 hM2 hM3 hK1 hK2 hK3 hMap
  have h3N : 3<N := Nat.lt_of_lt_of_le (by decide : 3<4) hN
  have h3K : 3<N+1 := Nat.lt_trans h3N (Nat.lt_succ_self N)
  have hkZero : carry k (N+1)=0 :=
    NormalizationBridge.outer_small_no_overflow k (N+1) hk (by rw [hK0]; decide)
  have hl3 : carry k 3=1 := by simp [carry,hK0,hK1,hK2]
  have hl4 : carry k 4=1 := by simp [carry,hK3,hl3]
  have he := nongrowing_balance k (N+1) 3 hk h3K hkZero
  rw [hOut,hl4,hp.2.2.2,hK3,hl3] at he
  exact seam_false (backCarry k (N+1) 4) he

#print axioms pair_prefix_carry_profile
#print axioms closing_zero_forces_reflected_ones
#print axioms growing_fourteen_child_back_zero
#print axioms repeated_cycle_seam_impossible
end P196.Direct196Nongrowth.FiveEarlierCycleCarryPhase
