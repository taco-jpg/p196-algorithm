import P196.Actual196NongrowthAdjacency.ZeroFourWithPredecessor

/-! Source only; no compilation or replay is claimed.
New fifth-column restrictions retain one actual Q future and, in the
second endpoint, the same literal P -> U -> T -> R -> Q history.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroFourFifth

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem fifth_indices (L : Nat) (hL : 5 ≤ L) :
    0 < L ∧ 1 < L ∧ 2 < L ∧ 3 < L ∧ 4 < L ∧
    L-1-1 = L-2 ∧ L-1-2 = L-3 ∧ L-1-3 = L-4 ∧ L-1-4 = L-5 := by
  exact ⟨by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega⟩

private theorem digit_with_bit (d c : Nat) (hd : d ≤ 8) (hc : c ≤ 1) :
    (d+c)/10 = 0 ∧ (d+c)%10 = d+c := by
  constructor <;> omega

private theorem fourteen_bit (c : Nat) (hc : c ≤ 1) :
    (14+c)/10 = 1 ∧ (14+c)%10 = 4+c := by
  constructor <;> omega

private theorem double_four (c : Nat) (hc : c ≤ 1) :
    4+(4+c)%10 = 8+c := by omega

private theorem shifted_bound (v e : Nat) (he : e ≤ 1) :
    (v+1)%10+4+e ≤ 14 := by
  have hm := Nat.mod_lt (v+1) (by decide : 0 < 10)
  omega


private theorem nine_forces_high_four (k a b l c s : Nat)
    (hk : k ≤ 1) (ha : a ≤ 1) (hl : l ≤ 1) (hc : c ≤ 1)
    (hka : k = (9+a)/10)
    (hb : b = 9+(9+a)%10)
    (hlc : l = (b+c)/10)
    (hs : s = (8+k)%10+(8+k+l)%10) (hsmall : s ≤ 9) :
    a = 1 ∧ b = 9 ∧ c = 1 := by
  have hk1 : k = 1 := by omega
  have hl1 : l = 1 := by omega
  have ha1 : a = 1 := by omega
  have hb9 : b = 9 := by omega
  have hc1 : c = 1 := by omega
  exact ⟨ha1, hb9, hc1⟩

private theorem two_future_high_carries (a α b β : Nat)
    (ha : a ≤ 14) (hα : α ≤ 1) (hβ : β ≤ 1)
    (hk : (a+α)/10 = 1)
    (hb : b = a%10+(a+α)%10)
    (hl : (b+β)/10 = 1) :
    a = 9 ∨ a = 14 := by omega

private theorem original_fifth_values (v γ e a : Nat)
    (hv : v ≤ 18) (hγ : γ ≤ 1)
    (he : e = (v+γ)/10)
    (ha : a = (v+1)%10+4+e)
    (haCases : a = 9 ∨ a = 14) :
    v = 4 ∨ v = 13 ∨ v = 18 := by
  rcases haCases with h9 | h14 <;> omega

private theorem growing_fourteen_prefix
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 5 ≤ L)
    (q0 : q 0 = 11) (q1 : q 1 = 0) (q2 : q 2 = 4) (q3 : q 3 = 14)
    (hg : carry q L = 1) :
    nextColumns q L 0 = 2 ∧ nextColumns q L 1 = 2 ∧
    nextColumns q L 2 = 4 ∧ nextColumns q L 3 = 9 ∧
    nextColumns q L 4 = (q 4+1)%10+4+carry q (L-4) ∧
    carry q (L-4) = (q 4+carry q (L-5))/10 := by
  obtain ⟨hi0, hi1, hi2, hi3, hi4, hr1, hr2, hr3, hr4⟩ :=
    fifth_indices L hL
  have he := carry_bounded q L hq.2.2.1 (L-4) (Nat.sub_le L 4)
  have high3eq := (folded_carry_transition q L 3 hi3 hq.2.2.2.1).2
  rw [hr3, q3] at high3eq
  have high3 : carry q (L-3) = 1 := high3eq.trans (fourteen_bit _ he).1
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
  rw [hr3, q3] at delay3
  have delay3' : extended q L (L-4) = 4+carry q (L-4) :=
    delay3.trans (fourteen_bit _ he).2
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
  have a4 : nextColumns q L 4 = (q 4+1)%10+4+carry q (L-4) := by
    simpa only [low4, delay3', Nat.add_assoc] using
      folded_emission_overflow q L 4 hi4 hg
  have heq := (folded_carry_transition q L 4 hi4 hq.2.2.2.1).2
  rw [hr4] at heq
  exact ⟨a0, a1, a2, a3, a4, heq⟩


private theorem nine_future_high4
    (A : Nat → Nat) (W : Nat) (hAd : Admissible W A) (hW : 5 ≤ W)
    (a0 : A 0 = 2) (a1 : A 1 = 2) (a2 : A 2 = 4) (a3 : A 3 = 9)
    (hcA : carry A W = 0) (hcB : carry (nextColumns A W) W = 0)
    (hS2 : nextColumns (nextColumns A W) W 2 ≤ 9) :
    carry A (W-4) = 1 ∧ nextColumns A W 3 = 9 ∧
    carry (nextColumns A W) (W-4) = 1 ∧ carry A 4 = 0 := by
  let B := nextColumns A W
  obtain ⟨hi0, hi1, hi2, hi3, _, hr1, hr2, hr3, _⟩ := fifth_indices W hW
  have hBd : Admissible W B := by
    simpa only [nextWidth, hcA, if_true] using
      NormalizationBridge.admissible_next A W hAd
  have hk := carry_bounded A W hAd.2.2.1 (W-3) (Nat.sub_le W 3)
  have hα := carry_bounded A W hAd.2.2.1 (W-4) (Nat.sub_le W 4)
  have hl := carry_bounded B W hBd.2.2.1 (W-3) (Nat.sub_le W 3)
  have hβ := carry_bounded B W hBd.2.2.1 (W-4) (Nat.sub_le W 4)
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
  have high2eq := (folded_carry_transition A W 2 hi2 hAd.2.2.2.1).2
  rw [hr2, a2] at high2eq
  have high2 : carry A (W-2) = 0 :=
    high2eq.trans (digit_with_bit 4 _ (by decide) hk).1
  have high1 := (folded_carry_transition A W 1 hi1 hAd.2.2.2.1).2
  rw [hr1, a1, high2] at high1
  change carry A (W-1) = 0 at high1
  have b0 : B 0 = 4 := by
    simpa only [Nat.sub_zero, a0, low0, high1] using
      folded_emission_no_overflow A W 0 hi0 hAd.2.2.2.1 hcA
  have b1 : B 1 = 4 := by
    simpa only [hr1, a1, low1, high2] using
      folded_emission_no_overflow A W 1 hi1 hAd.2.2.2.1 hcA

  have b2 : B 2 = 8+carry A (W-3) := by
    calc
      B 2 = 4+(4+carry A (W-3))%10 := by
        simpa only [hr2, a2, low2] using
          folded_emission_no_overflow A W 2 hi2 hAd.2.2.2.1 hcA
      _ = 8+carry A (W-3) := double_four _ hk
  have b3 : B 3 = 9+(9+carry A (W-4))%10 := by
    simpa only [hr3, a3, low3] using
      folded_emission_no_overflow A W 3 hi3 hAd.2.2.2.1 hcA
  have hka := (folded_carry_transition A W 3 hi3 hAd.2.2.2.1).2
  rw [hr3, a3] at hka
  have hlc := (folded_carry_transition B W 3 hi3 hBd.2.2.2.1).2
  rw [hr3] at hlc
  have blow1 : carry B 1 = 0 := by
    change (B 0+0)/10 = 0
    rw [b0]
  have blow2 : carry B 2 = 0 := by
    change (B 1+carry B 1)/10 = 0
    rw [b1, blow1]
  have hs := folded_emission_no_overflow B W 2 hi2 hBd.2.2.2.1 hcB
  simp only [hr2, blow2, Nat.add_zero, b2] at hs
  obtain ⟨ha1, hb9, hc1⟩ := nine_forces_high_four
    (carry A (W-3)) (carry A (W-4)) (B 3)
    (carry B (W-3)) (carry B (W-4)) (nextColumns B W 2)
    hk hα hl hβ hka b3 hlc hs hS2
  exact ⟨ha1, hb9, hc1, low4⟩

/-- With Q(3)=14, the SAME local future restricts Q(4) to 4,13,18. -/
theorem shared_future_fifth
    (Q : Nat → Nat) (L : Nat) (hQ : Admissible L Q) (hL : 5 ≤ L)
    (hQ0 : Q 0 = 11) (hQ1 : Q 1 = 0) (hQ2 : Q 2 = 4) (hQ3 : Q 3 = 14)
    (hg : carry Q L = 1)
    (hA : carry (nextColumns Q L) (L+1) = 0)
    (hB : carry (nextColumns (nextColumns Q L) (L+1)) (L+1) = 0)
    (hS2 : nextColumns (nextColumns (nextColumns Q L) (L+1)) (L+1) 2 ≤ 9) :
    Q 4 ∈ [4,13,18] := by
  let W := L+1
  let A := nextColumns Q L
  let B := nextColumns A W
  have hcA : carry A W = 0 := hA
  have hcB : carry B W = 0 := hB
  have hsmall : nextColumns B W 2 ≤ 9 := hS2
  have hW : 5 ≤ W := Nat.le_trans hL (Nat.le_succ L)
  obtain ⟨_, _, _, _, hi4, _, _, _, _⟩ := fifth_indices L hL
  obtain ⟨_, _, _, _, hW4, _, _, _, hr4⟩ := fifth_indices W hW
  have hAd : Admissible W A := by
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using
      NormalizationBridge.admissible_next Q L hQ
  have hBd : Admissible W B := by
    simpa only [nextWidth, hcA, if_true] using
      NormalizationBridge.admissible_next A W hAd
  obtain ⟨a0, a1, a2, a3, a4, hqe⟩ :=
    growing_fourteen_prefix Q L hQ hL hQ0 hQ1 hQ2 hQ3 hg
  change A 4 = (Q 4+1)%10+4+carry Q (L-4) at a4
  obtain ⟨ha4, _, hb4, low4⟩ :=
    nine_future_high4 A W hAd hW a0 a1 a2 a3 hcA hcB hsmall

  have he := carry_bounded Q L hQ.2.2.1 (L-4) (Nat.sub_le L 4)
  have hγ := carry_bounded Q L hQ.2.2.1 (L-5) (Nat.sub_le L 5)
  have hα := carry_bounded A W hAd.2.2.1 (W-5) (Nat.sub_le W 5)
  have hβ := carry_bounded B W hBd.2.2.1 (W-5) (Nat.sub_le W 5)
  have aBound : A 4 ≤ 14 := by
    rw [a4]
    exact shifted_bound (Q 4) (carry Q (L-4)) he
  have hAe := (folded_carry_transition A W 4 hW4 hAd.2.2.2.1).2
  have hBe := (folded_carry_transition B W 4 hW4 hBd.2.2.2.1).2
  rw [hr4, ha4] at hAe
  rw [hr4, hb4] at hBe
  have b4 := folded_emission_no_overflow A W 4 hW4 hAd.2.2.2.1 hcA
  simp only [hr4, low4, Nat.add_zero] at b4
  have aCases := two_future_high_carries (A 4) (carry A (W-5))
    (B 4) (carry B (W-5)) aBound hα hβ hAe.symm b4 hBe.symm
  have hvalues := original_fifth_values (Q 4) (carry Q (L-5))
    (carry Q (L-4)) (A 4) (hQ.2.2.1 4 hi4) hγ hqe a4 aCases
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using hvalues


private theorem same_fifth_scalar (x y z a b c q : Nat)
    (hxLower : 9 ≤ x) (hx : x ≤ 18)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : (x+a)/10 = 1)
    (hy : y = x%10+(x+a)%10)
    (hT : (y+b)/10 = 1)
    (hz : z = y%10+(y+b)%10)
    (hR : (z+c)/10 = 0)
    (hq : q = (z+1)%10+(z+c)%10)
    (hallowed : q ∈ [4,13,18]) :
    (x,q,a,b,c) = (15,4,0,1,1) ∨
    (x,q,a,b,c) = (16,13,1,0,0) ∨
    (x,q,a,b,c) = (17,18,0,0,1) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hallowed
  simp only [Prod.mk.injEq]
  have hz8 : z ≤ 8 := by
    by_cases hz9 : z = 9
    · rcases hallowed with h4 | h13 | h18 <;> omega
    · omega
  have hy10 : 10 ≤ y := by omega
  have hx10 : 10 ≤ x := by omega
  have hyLinear : y+20 = 2*x+a := by omega
  have hzLinear : z+20 = 2*y+b := by omega
  have hqLinear : q = 2*z+1+c := by omega
  rcases hallowed with h4 | h13 | h18
  · left
    exact ⟨by omega, h4, by omega, by omega, by omega⟩
  · right; left
    exact ⟨by omega, h13, by omega, by omega, by omega⟩
  · right; right
    exact ⟨by omega, h18, by omega, by omega, by omega⟩

private theorem attach_predecessor_digit (p x q a b c : Nat)
    (hp : p ≤ 9) (hemit : x = (p+1)%10+9)
    (hcases :
      (x,q,a,b,c) = (15,4,0,1,1) ∨
      (x,q,a,b,c) = (16,13,1,0,0) ∨
      (x,q,a,b,c) = (17,18,0,0,1)) :
    (p,x,q,a,b,c) = (5,15,4,0,1,1) ∨
    (p,x,q,a,b,c) = (6,16,13,1,0,0) ∨
    (p,x,q,a,b,c) = (7,17,18,0,0,1) := by
  simp only [Prod.mk.injEq] at hcases ⊢
  rcases hcases with h | h | h
  · left
    exact ⟨by omega, h⟩
  · right; left
    exact ⟨by omega, h⟩
  · right; right
    exact ⟨by omega, h⟩

private theorem predecessor_width_five
    (P : Nat → Nat) (K : Nat) (hP : Admissible K P) (hK : 4 ≤ K)
    (p0 : P 0 = 10) (p3 : P 3 = 9) :
    5 ≤ K := by
  have hc : K = 4 ∨ 5 ≤ K := by omega
  rcases hc with h4 | h5
  · have hi : 0 < K := by omega
    have hs := hP.2.2.2.1 0 hi
    have h03 : P 0 = P 3 := by simpa only [h4] using hs
    rw [p0, p3] at h03
    omega
  · exact h5

private theorem preceding_low_three (b : Nat) (hb : b = 6 ∨ b = 15) :
    (13+(b+1)/10)/10 = 1 := by
  rcases hb with h6 | h15
  · rw [h6]
  · rw [h15]

private theorem predecessor_fifth_bounds (p c x : Nat)
    (hc : (p+c)/10 = 0) (hemit : x = (p+1)%10+9) :
    p ≤ 9 ∧ 9 ≤ x := by
  constructor <;> omega


private theorem actual_predecessor_fifth_data
    (P : Nat → Nat) (K : Nat) (hP : Admissible K P) (hK : 5 ≤ K)
    (hg : carry P K = 1) (p0 : P 0 = 10)
    (p1 : P 1 = 6 ∨ P 1 = 15) (p2 : P 2 = 13) (p3 : P 3 = 9)
    (hHigh : carry P (K-4) = 0) :
    P 4 ≤ 9 ∧ 9 ≤ nextColumns P K 4 ∧
    nextColumns P K 4 = (P 4+1)%10+9 := by
  obtain ⟨_, _, _, hi3, hi4, _, _, hr3, hr4⟩ := fifth_indices K hK
  have low1 : carry P 1 = 1 := by
    change (P 0+0)/10 = 1
    rw [p0]
  have low2 : carry P 2 = (P 1+1)/10 := by
    change (P 1+carry P 1)/10 = (P 1+1)/10
    rw [low1]
  have low3 : carry P 3 = 1 := by
    change (P 2+carry P 2)/10 = 1
    rw [p2, low2]
    exact preceding_low_three (P 1) p1
  have low4 : carry P 4 = 1 := by
    change (P 3+carry P 3)/10 = 1
    rw [p3, low3]
  have delay3 := folded_delay_update P K 3 hi3 hP.2.2.2.1
  rw [hr3, p3, hHigh] at delay3
  change extended P K (K-4) = 9 at delay3
  have emit4 := folded_emission_overflow P K 4 hi4 hg
  rw [low4, delay3] at emit4
  have high4 := (folded_carry_transition P K 4 hi4 hP.2.2.2.1).2
  rw [hr4, hHigh] at high4
  obtain ⟨hp, hlower⟩ := predecessor_fifth_bounds (P 4)
    (carry P (K-5)) (nextColumns P K 4) high4.symm emit4
  exact ⟨hp, hlower, emit4⟩


private theorem ten_low_carry (c : Nat) (hc : c ≤ 1) :
    (10+c)/10 = 1 := by omega

private theorem same_history_fifth_data
    (U : Nat → Nat) (L : Nat) (hU : Admissible L U) (hL : 5 ≤ L)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (u2 : U 2 = 10) (t2 : T U L 2 = 0) (r2 : R U L 2 = 1)
    (u3 : U 3 = 3)
    (hu4 : carry U (L-4) = 1) (ht4 : carry (T U L) (L-4) = 1)
    (hr4zero : carry (R U L) (L-4) = 0)
    (hLower : 9 ≤ U 4) (hAllowed : Q U L 4 ∈ [4,13,18]) :
    (U 4,Q U L 4,carry U (L-5),carry (T U L) (L-5),carry (R U L) (L-5))
      = (15,4,0,1,1) ∨
    (U 4,Q U L 4,carry U (L-5),carry (T U L) (L-5),carry (R U L) (L-5))
      = (16,13,1,0,0) ∨
    (U 4,Q U L 4,carry U (L-5),carry (T U L) (L-5),carry (R U L) (L-5))
      = (17,18,0,0,1) := by
  obtain ⟨_, _, hi2, hi3, hi4, _, _, hr3, hr4⟩ := fifth_indices L hL
  have hT : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T U L) L hT
  have ub := carry_bounded U L hU.2.2.1 2 (Nat.le_of_lt hi2)
  have tb := carry_bounded (T U L) L hT.2.2.1 2 (Nat.le_of_lt hi2)
  have rb := carry_bounded (R U L) L hR.2.2.1 2 (Nat.le_of_lt hi2)
  have lowU3 : carry U 3 = 1 := by
    change (U 2+carry U 2)/10 = 1
    rw [u2]
    exact ten_low_carry _ ub
  have lowT3 : carry (T U L) 3 = 0 := by
    change (T U L 2+carry (T U L) 2)/10 = 0
    rw [t2]
    exact (digit_with_bit 0 _ (by decide) tb).1
  have lowR3 : carry (R U L) 3 = 0 := by
    change (R U L 2+carry (R U L) 2)/10 = 0
    rw [r2]
    exact (digit_with_bit 1 _ (by decide) rb).1

  have t3 := folded_emission_no_overflow U L 3 hi3 hU.2.2.2.1 hcU
  rw [hr3, u3, lowU3, hu4] at t3
  change T U L 3 = 8 at t3
  have r3 := folded_emission_no_overflow (T U L) L 3 hi3 hT.2.2.2.1 hcT
  rw [hr3, t3, lowT3, ht4] at r3
  change R U L 3 = 17 at r3
  have lowU4 : carry U 4 = 0 := by
    change (U 3+carry U 3)/10 = 0
    rw [u3, lowU3]
  have lowT4 : carry (T U L) 4 = 0 := by
    change (T U L 3+carry (T U L) 3)/10 = 0
    rw [t3, lowT3]
  have lowR4 : carry (R U L) 4 = 1 := by
    change (R U L 3+carry (R U L) 3)/10 = 1
    rw [r3, lowR3]
  have hUq := (folded_carry_transition U L 4 hi4 hU.2.2.2.1).2
  have hTq := (folded_carry_transition (T U L) L 4 hi4 hT.2.2.2.1).2
  have hRq := (folded_carry_transition (R U L) L 4 hi4 hR.2.2.2.1).2
  rw [hr4, hu4] at hUq
  rw [hr4, ht4] at hTq
  rw [hr4, hr4zero] at hRq
  have eU := folded_emission_no_overflow U L 4 hi4 hU.2.2.2.1 hcU
  have eT := folded_emission_no_overflow (T U L) L 4 hi4 hT.2.2.2.1 hcT
  have eR := folded_emission_no_overflow (R U L) L 4 hi4 hR.2.2.2.1 hcR
  simp only [hr4, lowU4, Nat.add_zero] at eU
  simp only [hr4, lowT4, Nat.add_zero] at eT
  simp only [hr4, lowR4] at eR
  have ha := carry_bounded U L hU.2.2.1 (L-5) (Nat.sub_le L 5)
  have hb := carry_bounded (T U L) L hT.2.2.1 (L-5) (Nat.sub_le L 5)
  have hc := carry_bounded (R U L) L hR.2.2.1 (L-5) (Nat.sub_le L 5)
  exact same_fifth_scalar (U 4) (T U L 4) (R U L 4)
    (carry U (L-5)) (carry (T U L) (L-5)) (carry (R U L) (L-5))
    (Q U L 4) hLower (hU.2.2.1 4 hi4) ha hb hc
    hUq.symm eU hTq.symm eT hRq.symm eR hAllowed


/-- SAME actual predecessor history: retain the fourth tuple and correlate
the predecessor fifth coefficient with all fifth-column reflected carries. -/
theorem same_history_fifth
    (P : Nat → Nat) (K : Nat) (hP : Admissible K P) (hK : 4 ≤ K) :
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
        = (6,16,13,1,0,0) ∨
     (P 4,U 4,Q U L 4,carry U (L-5),carry (T U L) (L-5),carry (R U L) (L-5))
        = (7,17,18,0,0,1)) := by
  dsimp only
  intro hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hgQ hA hB hS2
  let U := nextColumns P K
  let L := nextWidth P K
  obtain ⟨hgP, p0, p1, p2, p3, hPhigh4, hOld⟩ :=
    ZeroFourWithPredecessor.same_history_with_predecessor P K hP hK
      hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hgQ hA hB hS2
  have hOldParts :
      U 3 = 3 ∧ Q U L 3 = 14 ∧ carry U (L-4) = 1 ∧
      carry (T U L) (L-4) = 1 ∧ carry (R U L) (L-4) = 0 := by
    simpa only [Prod.mk.injEq] using hOld
  obtain ⟨u3, q3, hu4, ht4, hr4zero⟩ := hOldParts
  have hK5 := predecessor_width_five P K hP hK p0 p3
  have hWidth : L = K+1 := by
    simp only [L, nextWidth, hgP, Nat.one_ne_zero, if_false]
  have hL5 : 5 ≤ L := by
    rw [hWidth]
    exact Nat.le_trans hK5 (Nat.le_succ K)
  have hL4 : 4 ≤ L := Nat.le_trans (by decide : 4 ≤ 5) hL5

  have hUd : Admissible L U := NormalizationBridge.admissible_next P K hP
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
  have hAllowed := shared_future_fifth (Q U L) L hQd hL5
    hQ0 hQone hQtwo q3 hgQ hA hB hS2
  obtain ⟨u2, t2, r2, _, _, _, _, _⟩ :=
    ZeroFourPastFutureFourth.same_word_past_future_fourth U L hUd hL4
      hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hgQ hA hB hS2
  obtain ⟨p4Bound, u4Lower, u4Emit⟩ :=
    actual_predecessor_fifth_data P K hP hK5 hgP p0 p1 p2 p3 hPhigh4
  have hFifth := same_history_fifth_data U L hUd hL5 hcU hcT hcR
    u2 t2 r2 u3 hu4 ht4 hr4zero u4Lower hAllowed
  have hFinal := attach_predecessor_digit (P 4) (U 4) (Q U L 4)
    (carry U (L-5)) (carry (T U L) (L-5)) (carry (R U L) (L-5))
    p4Bound u4Emit hFifth
  exact ⟨hOld, hFinal⟩

#print axioms shared_future_fifth
#print axioms same_history_fifth

end P196.Actual196NongrowthAdjacency.ZeroFourFifth
