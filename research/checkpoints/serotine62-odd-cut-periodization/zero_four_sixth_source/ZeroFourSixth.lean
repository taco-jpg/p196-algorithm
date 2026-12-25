import P196.Actual196NongrowthAdjacency.ZeroFourFifth

/-! Source only; no compilation or replay is claimed.
The sixth-column continuation eliminates the third frozen fifth case
using only the same actual predecessor, widths, carries, and future.
The separate short-width obstruction is not part of this module.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroFourSixth

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem sixth_indices (L : Nat) (hL : 6 ≤ L) :
    0 < L ∧ 1 < L ∧ 2 < L ∧ 3 < L ∧ 4 < L ∧ 5 < L ∧
    L-1-1 = L-2 ∧ L-1-2 = L-3 ∧ L-1-3 = L-4 ∧
    L-1-4 = L-5 ∧ L-1-5 = L-6 := by
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega⟩

private theorem digit_with_bit (d c : Nat) (hd : d ≤ 8) (hc : c ≤ 1) :
    (d+c)/10 = 0 ∧ (d+c)%10 = d+c := by
  constructor <;> omega

private theorem fourteen_bit (c : Nat) (hc : c ≤ 1) :
    (14+c)/10 = 1 ∧ (14+c)%10 = 4+c := by
  constructor <;> omega

private theorem double_fourteen (c : Nat) (hc : c ≤ 1) :
    4+(14+c)%10 = 8+c := by omega

private theorem eighteen_bit (c : Nat) (hc : c ≤ 1) :
    (18+c)/10 = 1 ∧ (18+c)%10 = 8+c := by
  constructor <;> omega

private theorem eight_bit_bounds (a e : Nat) (he : e ≤ 1) (ha : a = 8+e) :
    8 ≤ a ∧ a ≤ 9 := by
  constructor <;> omega


private theorem blocked_sixth_pair (a c b d k l : Nat)
    (haLow : 8 ≤ a) (haHigh : a ≤ 9)
    (hc : c ≤ 1) (hd : d ≤ 1) (hkBound : k ≤ 1) (hlBound : l ≤ 1)
    (hk : k = (a+c)/10)
    (hb : b = (a+1)%10+(a+c)%10)
    (hl : l = (b+d)/10) :
    (8+k+l)/10 = 0 := by
  by_cases hk1 : k = 1
  · have ha9 : a = 9 := by omega
    have hc1 : c = 1 := by omega
    have hb0 : b = 0 := by omega
    have hl0 : l = 0 := by omega
    omega
  · have hk0 : k = 0 := by omega
    omega

private theorem growing_eighteen_nine_prefix
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 6 ≤ L)
    (q0 : q 0 = 11) (q1 : q 1 = 0) (q2 : q 2 = 4)
    (q3 : q 3 = 14) (q4 : q 4 = 18) (q5 : q 5 = 9)
    (hg : carry q L = 1) :
    nextColumns q L 0 = 2 ∧ nextColumns q L 1 = 2 ∧
    nextColumns q L 2 = 4 ∧ nextColumns q L 3 = 9 ∧
    nextColumns q L 4 = 14 ∧ 8 ≤ nextColumns q L 5 ∧
    nextColumns q L 5 ≤ 9 := by
  obtain ⟨hi0, hi1, hi2, hi3, hi4, hi5, hr1, hr2, hr3, hr4, _⟩ :=
    sixth_indices L hL
  have he := carry_bounded q L hq.2.2.1 (L-5) (Nat.sub_le L 5)
  have high4eq := (folded_carry_transition q L 4 hi4 hq.2.2.2.1).2
  rw [hr4, q4] at high4eq
  have high4 : carry q (L-4) = 1 := high4eq.trans (eighteen_bit _ he).1
  have high3 := (folded_carry_transition q L 3 hi3 hq.2.2.2.1).2
  rw [hr3, q3, high4] at high3
  change carry q (L-3) = 1 at high3
  have high2 := (folded_carry_transition q L 2 hi2 hq.2.2.2.1).2
  rw [hr2, q2, high3] at high2
  change carry q (L-2) = 0 at high2
  have high1 := (folded_carry_transition q L 1 hi1 hq.2.2.2.1).2
  rw [hr1, q1, high2] at high1
  change carry q (L-1) = 0 at high1

  have low0 : carry q 0 = 0 := rfl
  have low1 : carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [q0]
  have low2 : carry q 2 = 0 := by
    change (q 1+carry q 1)/10 = 0
    rw [q1, low1]
  have low3 : carry q 3 = 0 := by
    change (q 2+carry q 2)/10 = 0
    rw [q2, low2]
  have low4 : carry q 4 = 1 := by
    change (q 3+carry q 3)/10 = 1
    rw [q3, low3]
  have low5 : carry q 5 = 1 := by
    change (q 4+carry q 4)/10 = 1
    rw [q4, low4]
  have ext0 : extended q L L = 1 := by
    simp only [extended, Nat.lt_irrefl, if_false, hg]
  have delay0 := folded_delay_update q L 0 hi0 hq.2.2.2.1
  simp only [Nat.sub_zero, q0, high1] at delay0
  change extended q L (L-1) = 1 at delay0
  have delay1 := folded_delay_update q L 1 hi1 hq.2.2.2.1
  rw [hr1, q1, high2] at delay1
  change extended q L (L-2) = 0 at delay1
  have delay2 := folded_delay_update q L 2 hi2 hq.2.2.2.1
  rw [hr2, q2, high3] at delay2
  change extended q L (L-3) = 5 at delay2
  have delay3 := folded_delay_update q L 3 hi3 hq.2.2.2.1
  rw [hr3, q3, high4] at delay3
  change extended q L (L-4) = 5 at delay3
  have delay4 := folded_delay_update q L 4 hi4 hq.2.2.2.1
  rw [hr4, q4] at delay4
  have delay4' : extended q L (L-5) = 8+carry q (L-5) :=
    delay4.trans (eighteen_bit _ he).2

  have a0 : nextColumns q L 0 = 2 := by
    simpa only [Nat.sub_zero, q0, low0, ext0] using
      folded_emission_overflow q L 0 hi0 hg
  have a1 : nextColumns q L 1 = 2 := by
    simpa only [q1, low1, delay0] using
      folded_emission_overflow q L 1 hi1 hg
  have a2 : nextColumns q L 2 = 4 := by
    simpa only [q2, low2, delay1] using
      folded_emission_overflow q L 2 hi2 hg
  have a3 : nextColumns q L 3 = 9 := by
    simpa only [q3, low3, delay2] using
      folded_emission_overflow q L 3 hi3 hg
  have a4 : nextColumns q L 4 = 14 := by
    simpa only [q4, low4, delay3] using
      folded_emission_overflow q L 4 hi4 hg
  have a5 : nextColumns q L 5 = 8+carry q (L-5) := by
    simpa only [q5, low5, delay4', Nat.zero_add] using
      folded_emission_overflow q L 5 hi5 hg
  obtain ⟨a5Low, a5High⟩ := eight_bit_bounds (nextColumns q L 5)
    (carry q (L-5)) he a5
  exact ⟨a0, a1, a2, a3, a4, a5Low, a5High⟩

private theorem bounded_sixth_future_output
    (A : Nat → Nat) (W : Nat) (hA : Admissible W A) (hW : 6 ≤ W)
    (a0 : A 0 = 2) (a1 : A 1 = 2) (a2 : A 2 = 4)
    (a3 : A 3 = 9) (a4 : A 4 = 14) (a5Low : 8 ≤ A 5) (a5High : A 5 ≤ 9)
    (hcA : carry A W = 0) (hcB : carry (nextColumns A W) W = 0) :
    nextColumns (nextColumns A W) W 2 = 18 := by
  let B := nextColumns A W
  obtain ⟨hi0, hi1, hi2, hi3, hi4, hi5, hr1, hr2, hr3, hr4, hr5⟩ :=
    sixth_indices W hW
  have hB : Admissible W B := by
    simpa only [nextWidth, hcA, if_true] using
      NormalizationBridge.admissible_next A W hA
  have hk := carry_bounded A W hA.2.2.1 (W-5) (Nat.sub_le W 5)
  have hc := carry_bounded A W hA.2.2.1 (W-6) (Nat.sub_le W 6)
  have hl := carry_bounded B W hB.2.2.1 (W-5) (Nat.sub_le W 5)
  have hd := carry_bounded B W hB.2.2.1 (W-6) (Nat.sub_le W 6)

  have low0 : carry A 0 = 0 := rfl
  have low1 : carry A 1 = 0 := by
    change (A 0+0)/10 = 0
    rw [a0]
  have low2 : carry A 2 = 0 := by
    change (A 1+carry A 1)/10 = 0
    rw [a1, low1]
  have low3 : carry A 3 = 0 := by
    change (A 2+carry A 2)/10 = 0
    rw [a2, low2]
  have low4 : carry A 4 = 0 := by
    change (A 3+carry A 3)/10 = 0
    rw [a3, low3]
  have low5 : carry A 5 = 1 := by
    change (A 4+carry A 4)/10 = 1
    rw [a4, low4]
  have high4eq := (folded_carry_transition A W 4 hi4 hA.2.2.2.1).2
  rw [hr4, a4] at high4eq
  have high4 : carry A (W-4) = 1 := high4eq.trans (fourteen_bit _ hk).1
  have high3 := (folded_carry_transition A W 3 hi3 hA.2.2.2.1).2
  rw [hr3, a3, high4] at high3
  change carry A (W-3) = 1 at high3
  have high2 := (folded_carry_transition A W 2 hi2 hA.2.2.2.1).2
  rw [hr2, a2, high3] at high2
  change carry A (W-2) = 0 at high2
  have high1 := (folded_carry_transition A W 1 hi1 hA.2.2.2.1).2
  rw [hr1, a1, high2] at high1
  change carry A (W-1) = 0 at high1
  have b0 : B 0 = 4 := by
    simpa only [Nat.sub_zero, a0, low0, high1] using
      folded_emission_no_overflow A W 0 hi0 hA.2.2.2.1 hcA
  have b1 : B 1 = 4 := by
    simpa only [hr1, a1, low1, high2] using
      folded_emission_no_overflow A W 1 hi1 hA.2.2.2.1 hcA
  have b2 : B 2 = 9 := by
    simpa only [hr2, a2, low2, high3] using
      folded_emission_no_overflow A W 2 hi2 hA.2.2.2.1 hcA
  have b3 : B 3 = 9 := by
    simpa only [hr3, a3, low3, high4] using
      folded_emission_no_overflow A W 3 hi3 hA.2.2.2.1 hcA

  have b4 : B 4 = 8+carry A (W-5) := by
    calc
      B 4 = 4+(14+carry A (W-5))%10 := by
        simpa only [hr4, a4, low4] using
          folded_emission_no_overflow A W 4 hi4 hA.2.2.2.1 hcA
      _ = 8+carry A (W-5) := double_fourteen _ hk
  have b5 : B 5 = (A 5+1)%10+(A 5+carry A (W-6))%10 := by
    simpa only [hr5, low5] using
      folded_emission_no_overflow A W 5 hi5 hA.2.2.2.1 hcA
  have krec := (folded_carry_transition A W 5 hi5 hA.2.2.2.1).2
  have lrec := (folded_carry_transition B W 5 hi5 hB.2.2.2.1).2
  rw [hr5] at krec
  rw [hr5] at lrec
  have hblocked := blocked_sixth_pair (A 5) (carry A (W-6))
    (B 5) (carry B (W-6)) (carry A (W-5)) (carry B (W-5))
    a5Low a5High hc hd hk hl krec b5 lrec
  have bh4eq := (folded_carry_transition B W 4 hi4 hB.2.2.2.1).2
  rw [hr4, b4] at bh4eq
  have bh4 : carry B (W-4) = 0 := bh4eq.trans hblocked
  have bh3 := (folded_carry_transition B W 3 hi3 hB.2.2.2.1).2
  rw [hr3, b3, bh4] at bh3
  change carry B (W-3) = 0 at bh3
  have blow1 : carry B 1 = 0 := by
    change (B 0+0)/10 = 0
    rw [b0]
  have blow2 : carry B 2 = 0 := by
    change (B 1+carry B 1)/10 = 0
    rw [b1, blow1]
  simpa only [hr2, b2, blow2, bh3] using
    folded_emission_no_overflow B W 2 hi2 hB.2.2.2.1 hcB

/-- The literal six-entry prefix forces the actual third successor's
second coefficient to18, independently of any smallness premise. -/
theorem eighteen_nine_future_second
    (Q : Nat → Nat) (L : Nat) (hQ : Admissible L Q) (hL : 6 ≤ L)
    (hQ0 : Q 0 = 11) (hQ1 : Q 1 = 0) (hQ2 : Q 2 = 4)
    (hQ3 : Q 3 = 14) (hQ4 : Q 4 = 18) (hQ5 : Q 5 = 9)
    (hg : carry Q L = 1)
    (hA : carry (nextColumns Q L) (L+1) = 0)
    (hB : carry (nextColumns (nextColumns Q L) (L+1)) (L+1) = 0) :
    nextColumns (nextColumns (nextColumns Q L) (L+1)) (L+1) 2 = 18 := by
  let W := L+1
  let A := nextColumns Q L
  have hW : 6 ≤ W := Nat.le_trans hL (Nat.le_succ L)
  have hAd : Admissible W A := by
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using
      NormalizationBridge.admissible_next Q L hQ
  obtain ⟨a0, a1, a2, a3, a4, a5Low, a5High⟩ :=
    growing_eighteen_nine_prefix Q L hQ hL hQ0 hQ1 hQ2 hQ3 hQ4 hQ5 hg
  exact bounded_sixth_future_output A W hAd hW
    a0 a1 a2 a3 a4 a5Low a5High hA hB


private theorem third_fifth_low_profile (du dt dr t r : Nat)
    (hdu : du ≤ 1) (hdt : dt ≤ 1) (hdr : dr ≤ 1)
    (ht : t = (17+du)%10+7)
    (hr : r = (t+dt)%10+t%10)
    (hq : 18 = (r+dr)%10+(r+1)%10) :
    du = 0 ∧ dt = 0 ∧ dr = 1 ∧ t = 14 ∧ r = 8 := by
  have htLinear : t = 14+du := by omega
  have hrLinear : r+20 = 2*t+dt := by omega
  have hr8 : r = 8 := by omega
  have hdr1 : dr = 1 := by omega
  have ht14 : t = 14 := by omega
  have hdu0 : du = 0 := by omega
  have hdt0 : dt = 0 := by omega
  exact ⟨hdu0, hdt0, hdr1, ht14, hr8⟩

private theorem third_sixth_q_nine (x y z a b c q : Nat)
    (hx : 7 ≤ x) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : (x+a)/10 = 0)
    (hy : y = (x+1)%10+(x+a)%10)
    (hT : (y+b)/10 = 0)
    (hz : z = (y+1)%10+(y+b)%10)
    (hR : (z+c)/10 = 1)
    (hq : q = z%10+(z+c)%10) :
    q = 9 := by
  have hx9 : x = 9 := by omega
  have ha0 : a = 0 := by omega
  have hy9 : y = 9 := by omega
  have hb0 : b = 0 := by omega
  have hz9 : z = 9 := by omega
  have hc1 : c = 1 := by omega
  omega

private theorem seven_lower (p e x : Nat)
    (h : x = p%10+(7+e)) : 7 ≤ x := by omega

private theorem eighteen_not_small (s : Nat)
    (he : s = 18) (hsmall : s ≤ 9) : False := by omega

private theorem actual_third_predecessor_lower
    (P : Nat → Nat) (K : Nat) (hP : Admissible K P) (hK : 6 ≤ K)
    (hg : carry P K = 1) (p4 : P 4 = 7) :
    7 ≤ nextColumns P K 5 := by
  obtain ⟨_, _, _, _, hi4, hi5, _, _, _, hr4, _⟩ := sixth_indices K hK
  have hlow4 := carry_bounded P K hP.2.2.1 4 (Nat.le_of_lt hi4)
  have hhigh5 := carry_bounded P K hP.2.2.1 (K-5) (Nat.sub_le K 5)
  have low5 : carry P 5 = 0 := by
    change (P 4+carry P 4)/10 = 0
    rw [p4]
    exact (digit_with_bit 7 _ (by decide) hlow4).1
  have delay4 := folded_delay_update P K 4 hi4 hP.2.2.2.1
  rw [hr4, p4] at delay4
  have delay4' : extended P K (K-5) = 7+carry P (K-5) :=
    delay4.trans (digit_with_bit 7 _ (by decide) hhigh5).2
  have emit5 := folded_emission_overflow P K 5 hi5 hg
  simp only [low5, Nat.add_zero, delay4'] at emit5
  exact seven_lower (P 5) (carry P (K-5)) (nextColumns P K 5) emit5


private theorem third_fifth_case_forces_q5_nine
    (U : Nat → Nat) (L : Nat) (hU : Admissible L U) (hL : 6 ≤ L)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (u4 : U 4 = 17) (q4 : Q U L 4 = 18)
    (hu5 : carry U (L-5) = 0) (ht5 : carry (T U L) (L-5) = 0)
    (hr5One : carry (R U L) (L-5) = 1) (hLower : 7 ≤ U 5) :
    Q U L 5 = 9 := by
  obtain ⟨_, _, _, _, hi4, hi5, _, _, _, hindex4, hindex5⟩ :=
    sixth_indices L hL
  have hT : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T U L) L hT
  have bU4 := carry_bounded U L hU.2.2.1 4 (Nat.le_of_lt hi4)
  have bT4 := carry_bounded (T U L) L hT.2.2.1 4 (Nat.le_of_lt hi4)
  have bR4 := carry_bounded (R U L) L hR.2.2.1 4 (Nat.le_of_lt hi4)
  have eU4 := folded_emission_no_overflow U L 4 hi4 hU.2.2.2.1 hcU
  rw [hindex4, u4, hu5] at eU4
  change T U L 4 = (17+carry U 4)%10+7 at eU4
  have eT4 := folded_emission_no_overflow (T U L) L 4 hi4 hT.2.2.2.1 hcT
  simp only [hindex4, ht5, Nat.add_zero] at eT4
  have eR4 := folded_emission_no_overflow (R U L) L 4 hi4 hR.2.2.2.1 hcR
  simp only [hindex4] at eR4
  change Q U L 4 = (R U L 4+carry (R U L) 4)%10+
    (R U L 4+carry (R U L) (L-5))%10 at eR4
  rw [q4, hr5One] at eR4
  obtain ⟨lowU4, lowT4, lowR4, t4, r4⟩ := third_fifth_low_profile
    (carry U 4) (carry (T U L) 4) (carry (R U L) 4)
    (T U L 4) (R U L 4) bU4 bT4 bR4 eU4 eT4 eR4
  have lowU5 : carry U 5 = 1 := by
    change (U 4+carry U 4)/10 = 1
    rw [u4, lowU4]
  have lowT5 : carry (T U L) 5 = 1 := by
    change (T U L 4+carry (T U L) 4)/10 = 1
    rw [t4, lowT4]
  have lowR5 : carry (R U L) 5 = 0 := by
    change (R U L 4+carry (R U L) 4)/10 = 0
    rw [r4, lowR4]

  have hUq := (folded_carry_transition U L 5 hi5 hU.2.2.2.1).2
  have hTq := (folded_carry_transition (T U L) L 5 hi5 hT.2.2.2.1).2
  have hRq := (folded_carry_transition (R U L) L 5 hi5 hR.2.2.2.1).2
  rw [hindex5, hu5] at hUq
  rw [hindex5, ht5] at hTq
  rw [hindex5, hr5One] at hRq
  have eU5 := folded_emission_no_overflow U L 5 hi5 hU.2.2.2.1 hcU
  have eT5 := folded_emission_no_overflow (T U L) L 5 hi5 hT.2.2.2.1 hcT
  have eR5 := folded_emission_no_overflow (R U L) L 5 hi5 hR.2.2.2.1 hcR
  simp only [hindex5, lowU5] at eU5
  simp only [hindex5, lowT5] at eT5
  simp only [hindex5, lowR5, Nat.add_zero] at eR5
  have ha := carry_bounded U L hU.2.2.1 (L-6) (Nat.sub_le L 6)
  have hb := carry_bounded (T U L) L hT.2.2.1 (L-6) (Nat.sub_le L 6)
  have hc := carry_bounded (R U L) L hR.2.2.1 (L-6) (Nat.sub_le L 6)
  exact third_sixth_q_nine (U 5) (T U L 5) (R U L 5)
    (carry U (L-6)) (carry (T U L) (L-6)) (carry (R U L) (L-6))
    (Q U L 5) hLower ha hb hc hUq.symm eU5 hTq.symm eT5 hRq.symm eR5

/-- For K>=6, the same actual history retains only the first two fifth
tuples. The independent short-width obstruction is not assumed or imported. -/
theorem same_history_sixth_excludes_eighteen
    (P : Nat → Nat) (K : Nat) (hP : Admissible K P) (hK : 6 ≤ K) :
    let U := nextColumns P K
    let L := nextWidth P K
    carry U L = 0 →
    carry (T U L) L = 0 →
    carry (R U L) L = 0 →
    Q U L 0 = 11 →
    U 1 = 7 →
    (U 2 = 10 ∨ U 2 = 11) →
    Q U L 1 = 0 →
    Q U L 2 = 4 →
    carry (Q U L) L = 1 →
    carry (nextColumns (Q U L) L) (L+1) = 0 →
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) (L+1) = 0 →
    nextColumns (nextColumns (nextColumns (Q U L) L) (L+1)) (L+1) 2 ≤ 9 →
    (U 3,Q U L 3,carry U (L-4),carry (T U L) (L-4),carry (R U L) (L-4))
      = (3,14,1,1,0) ∧
    ((P 4,U 4,Q U L 4,carry U (L-5),carry (T U L) (L-5),carry (R U L) (L-5))
        = (5,15,4,0,1,1) ∨
     (P 4,U 4,Q U L 4,carry U (L-5),carry (T U L) (L-5),carry (R U L) (L-5))
        = (6,16,13,1,0,0)) := by
  dsimp only
  intro hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hgQ hA hB hS2
  let U := nextColumns P K
  let L := nextWidth P K
  have hK4 : 4 ≤ K := Nat.le_trans (by decide : 4 ≤ 6) hK
  obtain ⟨hOld, hFifth⟩ := ZeroFourFifth.same_history_fifth P K hP hK4
    hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hgQ hA hB hS2
  refine ⟨hOld, ?_⟩
  rcases hFifth with hFirst | hSecond | hThird
  · exact Or.inl hFirst
  · exact Or.inr hSecond

  · have hThirdParts :
        P 4 = 7 ∧ U 4 = 17 ∧ Q U L 4 = 18 ∧
        carry U (L-5) = 0 ∧ carry (T U L) (L-5) = 0 ∧
        carry (R U L) (L-5) = 1 := by
      simpa only [Prod.mk.injEq] using hThird
    obtain ⟨p4, u4, q4, hu5, ht5, hr5One⟩ := hThirdParts
    have hOldParts :
        U 3 = 3 ∧ Q U L 3 = 14 ∧ carry U (L-4) = 1 ∧
        carry (T U L) (L-4) = 1 ∧ carry (R U L) (L-4) = 0 := by
      simpa only [Prod.mk.injEq] using hOld
    have q3 : Q U L 3 = 14 := hOldParts.2.1
    have hgP : carry P K = 1 :=
      (ZeroFourWithPredecessor.same_history_with_predecessor P K hP hK4
        hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hgQ hA hB hS2).1
    have hUd : Admissible L U := NormalizationBridge.admissible_next P K hP
    have hWidth : L = K+1 := by
      simp only [L, nextWidth, hgP, Nat.one_ne_zero, if_false]
    have hL6 : 6 ≤ L := by
      rw [hWidth]
      exact Nat.le_trans hK (Nat.le_succ K)
    have hcu : carry U L = 0 := hcU
    have hct : carry (T U L) L = 0 := hcT
    have hcr : carry (R U L) L = 0 := hcR
    have hTd : Admissible L (T U L) := by
      simpa only [T, nextWidth, hcu, if_true] using
        NormalizationBridge.admissible_next U L hUd
    have hRd : Admissible L (R U L) := by
      simpa only [R, nextWidth, hct, if_true] using
        NormalizationBridge.admissible_next (T U L) L hTd
    have hQd : Admissible L (Q U L) := by
      simpa only [Q, nextWidth, hcr, if_true] using
        NormalizationBridge.admissible_next (R U L) L hRd
    have hLower : 7 ≤ U 5 := actual_third_predecessor_lower P K hP hK hgP p4
    have q5 := third_fifth_case_forces_q5_nine U L hUd hL6 hcU hcT hcR
      u4 q4 hu5 ht5 hr5One hLower
    have he := eighteen_nine_future_second (Q U L) L hQd hL6
      hQ0 hQone hQtwo q3 q4 q5 hgQ hA hB
    exact False.elim (eighteen_not_small _ he hS2)

#print axioms eighteen_nine_future_second
#print axioms same_history_sixth_excludes_eighteen

end P196.Actual196NongrowthAdjacency.ZeroFourSixth
