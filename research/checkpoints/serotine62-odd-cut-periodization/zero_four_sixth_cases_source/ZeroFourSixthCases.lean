import P196.Actual196NongrowthAdjacency.ZeroFourSixthRefined

/-! Source-only correlated sixth-column continuation.
All rows, widths and inward carries below are the original actual history.
The two surviving fifth cases have four and two necessary sixth tuples.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroFourSixthCases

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

private theorem small_fourth_growing_value (v c : Nat)
    (hv : v = 4 ∨ v = 13) (hc : c ≤ 1) :
    (v+1)%10+4+(v+c)/10 = 9 := by
  rcases hv with h | h <;> omega

private theorem two_nines_force_inner_pair
    (k p e b3 l r f b4 s : Nat)
    (hk : k ≤ 1) (hp : p ≤ 1) (he : e ≤ 1)
    (hl : l ≤ 1) (hr : r ≤ 1) (hf : f ≤ 1)
    (hkp : k = (9+p)/10)
    (hb3 : b3 = 9+(9+p)%10)
    (hlr : l = (b3+r)/10)
    (hpe : p = (9+e)/10)
    (hb4 : b4 = 9+(9+e)%10)
    (hrf : r = (b4+f)/10)
    (hs : s = (8+k)%10+(8+k+l)%10)
    (hsmall : s ≤ 9) :
    e = 1 ∧ b4 = 9 ∧ f = 1 := by
  have hk1 : k = 1 := by omega
  have hl1 : l = 1 := by omega
  have hp1 : p = 1 := by omega
  have hb39 : b3 = 9 := by omega
  have hr1 : r = 1 := by omega
  have he1 : e = 1 := by omega
  have hb49 : b4 = 9 := by omega
  have hf1 : f = 1 := by omega
  exact ⟨he1, hb49, hf1⟩

private theorem two_inner_ones
    (a α b β : Nat)
    (ha : a ≤ 14) (hα : α ≤ 1) (hβ : β ≤ 1)
    (hk : 1 = (a+α)/10)
    (hb : b = a%10+(a+α)%10)
    (hl : 1 = (b+β)/10) :
    a = 9 ∨ a = 14 := by omega

private theorem fourth_four_future_values
    (q γ e a : Nat) (hq : q ≤ 18) (hγ : γ ≤ 1) (he : e ≤ 1)
    (heq : e = (q+γ)/10)
    (ha : a = q%10+4+e) (hcases : a = 9 ∨ a = 14) :
    q = 5 ∨ q = 9 ∨ q = 14 := by
  rcases hcases with h | h <;> omega

private theorem fourth_thirteen_future_values
    (q γ e a : Nat) (hq : q ≤ 18) (hγ : γ ≤ 1) (he : e ≤ 1)
    (heq : e = (q+γ)/10)
    (ha : a = (q+1)%10+3+e) (hcases : a = 9 ∨ a = 14) :
    q = 5 ∨ q = 14 := by
  have hm := Nat.mod_lt (q+1) (by decide : 0 < 10)
  rcases hcases with h | h <;> omega

private theorem four_bit (c : Nat) (hc : c ≤ 1) :
    (4+c)%10 = 4+c := by omega

private theorem thirteen_bit (c : Nat) (hc : c ≤ 1) :
    (13+c)%10 = 3+c := by omega

private theorem growing_two_case_prefix
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 6 ≤ L)
    (q0 : q 0 = 11) (q1 : q 1 = 0) (q2 : q 2 = 4) (q3 : q 3 = 14)
    (q4 : q 4 = 4 ∨ q 4 = 13) (hg : carry q L = 1) :
    nextColumns q L 0 = 2 ∧ nextColumns q L 1 = 2 ∧
    nextColumns q L 2 = 4 ∧ nextColumns q L 3 = 9 ∧
    nextColumns q L 4 = 9 ∧
    nextColumns q L 5 =
      (q 5+(q 4+1)/10)%10+(q 4+carry q (L-5))%10 ∧
    carry q (L-5) = (q 5+carry q (L-6))/10 := by
  obtain ⟨hi0, hi1, hi2, hi3, hi4, hi5, hr1, hr2, hr3, hr4, hr5⟩ :=
    sixth_indices L hL
  have he := carry_bounded q L hq.2.2.1 (L-4) (Nat.sub_le L 4)
  have hf := carry_bounded q L hq.2.2.1 (L-5) (Nat.sub_le L 5)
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
  have low5 : carry q 5 = (q 4+1)/10 := by
    change (q 4+carry q 4)/10 = (q 4+1)/10
    rw [low4]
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
  have delay4 := folded_delay_update q L 4 hi4 hq.2.2.2.1
  rw [hr4] at delay4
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
  have high4 := (folded_carry_transition q L 4 hi4 hq.2.2.2.1).2
  rw [hr4] at high4
  have a4 : nextColumns q L 4 = 9 := by
    calc
      nextColumns q L 4 = (q 4+1)%10+4+carry q (L-4) := by
        simpa only [low4, delay3', Nat.add_assoc] using
          folded_emission_overflow q L 4 hi4 hg
      _ = (q 4+1)%10+4+(q 4+carry q (L-5))/10 := by rw [high4]
      _ = 9 := small_fourth_growing_value _ _ q4 hf
  have a5 : nextColumns q L 5 =
      (q 5+(q 4+1)/10)%10+(q 4+carry q (L-5))%10 := by
    simpa only [low5, delay4] using
      folded_emission_overflow q L 5 hi5 hg
  have high5 := (folded_carry_transition q L 5 hi5 hq.2.2.2.1).2
  rw [hr5] at high5
  exact ⟨a0, a1, a2, a3, a4, a5, high5⟩

private theorem double_four (c : Nat) (hc : c ≤ 1) :
    4+(4+c)%10 = 8+c := by omega

private theorem mod_small_add (q k e : Nat) (hk : k ≤ 4) (he : e ≤ 1) :
    q%10+k+e ≤ 14 := by
  have hm := Nat.mod_lt q (by decide : 0 < 10)
  omega

private theorem two_nine_future_high5
    (A : Nat → Nat) (W : Nat) (hAd : Admissible W A) (hW : 6 ≤ W)
    (a0 : A 0 = 2) (a1 : A 1 = 2) (a2 : A 2 = 4)
    (a3 : A 3 = 9) (a4 : A 4 = 9)
    (hcA : carry A W = 0) (hcB : carry (nextColumns A W) W = 0)
    (hS2 : nextColumns (nextColumns A W) W 2 ≤ 9) :
    carry A (W-5) = 1 ∧ carry (nextColumns A W) (W-5) = 1 ∧
    carry A 5 = 0 := by
  let B := nextColumns A W
  obtain ⟨hi0, hi1, hi2, hi3, hi4, _, hr1, hr2, hr3, hr4, _⟩ :=
    sixth_indices W hW
  have hBd : Admissible W B := by
    simpa only [nextWidth, hcA, if_true] using
      NormalizationBridge.admissible_next A W hAd
  have hk := carry_bounded A W hAd.2.2.1 (W-3) (Nat.sub_le W 3)
  have hp := carry_bounded A W hAd.2.2.1 (W-4) (Nat.sub_le W 4)
  have he := carry_bounded A W hAd.2.2.1 (W-5) (Nat.sub_le W 5)
  have hl := carry_bounded B W hBd.2.2.1 (W-3) (Nat.sub_le W 3)
  have hr := carry_bounded B W hBd.2.2.1 (W-4) (Nat.sub_le W 4)
  have hf := carry_bounded B W hBd.2.2.1 (W-5) (Nat.sub_le W 5)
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
  have low5 : carry A 5 = 0 := by
    change (A 4+carry A 4)/10 = 0
    rw [a4, low4]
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
  have b4 : B 4 = 9+(9+carry A (W-5))%10 := by
    simpa only [hr4, a4, low4] using
      folded_emission_no_overflow A W 4 hi4 hAd.2.2.2.1 hcA
  have hkp := (folded_carry_transition A W 3 hi3 hAd.2.2.2.1).2
  have hlr := (folded_carry_transition B W 3 hi3 hBd.2.2.2.1).2
  have hpe := (folded_carry_transition A W 4 hi4 hAd.2.2.2.1).2
  have hrf := (folded_carry_transition B W 4 hi4 hBd.2.2.2.1).2
  rw [hr3, a3] at hkp
  rw [hr3] at hlr
  rw [hr4, a4] at hpe
  rw [hr4] at hrf
  have blow1 : carry B 1 = 0 := by
    change (B 0+0)/10 = 0
    rw [b0]
  have blow2 : carry B 2 = 0 := by
    change (B 1+carry B 1)/10 = 0
    rw [b1, blow1]
  have hs := folded_emission_no_overflow B W 2 hi2 hBd.2.2.2.1 hcB
  simp only [hr2, blow2, Nat.add_zero, b2] at hs
  obtain ⟨he1, _, hf1⟩ := two_nines_force_inner_pair
    (carry A (W-3)) (carry A (W-4)) (carry A (W-5)) (B 3)
    (carry B (W-3)) (carry B (W-4)) (carry B (W-5)) (B 4)
    (nextColumns B W 2) hk hp he hl hr hf hkp b3 hlr hpe b4 hrf hs hS2
  exact ⟨he1, hf1, low5⟩

/-- The actual future correlates Q(4)=4 or13 with the possible Q(5) values. -/
theorem shared_future_sixth
    (Q : Nat → Nat) (L : Nat) (hQ : Admissible L Q) (hL : 6 ≤ L)
    (hQ0 : Q 0 = 11) (hQ1 : Q 1 = 0) (hQ2 : Q 2 = 4)
    (hQ3 : Q 3 = 14) (hQ4 : Q 4 = 4 ∨ Q 4 = 13)
    (hg : carry Q L = 1)
    (hA : carry (nextColumns Q L) (L+1) = 0)
    (hB : carry (nextColumns (nextColumns Q L) (L+1)) (L+1) = 0)
    (hS2 : nextColumns (nextColumns (nextColumns Q L) (L+1)) (L+1) 2 ≤ 9) :
    (Q 4 = 4 ∧ Q 5 ∈ [5,9,14]) ∨
    (Q 4 = 13 ∧ Q 5 ∈ [5,14]) := by
  let W := L+1
  let A := nextColumns Q L
  let B := nextColumns A W
  have hcA : carry A W = 0 := hA
  have hcB : carry B W = 0 := hB
  have hsmall : nextColumns B W 2 ≤ 9 := hS2
  have hW : 6 ≤ W := Nat.le_trans hL (Nat.le_succ L)
  obtain ⟨_, _, _, _, _, hi5, _, _, _, _, _⟩ := sixth_indices L hL
  obtain ⟨_, _, _, _, _, hW5, _, _, _, _, hr5⟩ := sixth_indices W hW
  have hAd : Admissible W A := by
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using
      NormalizationBridge.admissible_next Q L hQ
  have hBd : Admissible W B := by
    simpa only [nextWidth, hcA, if_true] using
      NormalizationBridge.admissible_next A W hAd
  obtain ⟨a0, a1, a2, a3, a4, a5, hqe⟩ :=
    growing_two_case_prefix Q L hQ hL hQ0 hQ1 hQ2 hQ3 hQ4 hg
  obtain ⟨ha5, hb5, low5⟩ :=
    two_nine_future_high5 A W hAd hW a0 a1 a2 a3 a4 hcA hcB hsmall
  have he := carry_bounded Q L hQ.2.2.1 (L-5) (Nat.sub_le L 5)
  have hγ := carry_bounded Q L hQ.2.2.1 (L-6) (Nat.sub_le L 6)
  have hα := carry_bounded A W hAd.2.2.1 (W-6) (Nat.sub_le W 6)
  have hβ := carry_bounded B W hBd.2.2.1 (W-6) (Nat.sub_le W 6)
  have hAe := (folded_carry_transition A W 5 hW5 hAd.2.2.2.1).2
  have hBe := (folded_carry_transition B W 5 hW5 hBd.2.2.2.1).2
  rw [hr5, ha5] at hAe
  rw [hr5, hb5] at hBe
  have b5 := folded_emission_no_overflow A W 5 hW5 hAd.2.2.2.1 hcA
  simp only [hr5, low5, Nat.add_zero] at b5
  rcases hQ4 with h4 | h13
  · have a5Eq : A 5 = Q 5%10+4+carry Q (L-5) := by
      simpa only [h4, Nat.add_zero, four_bit _ he, Nat.add_assoc] using a5
    have aBound : A 5 ≤ 14 := by
      rw [a5Eq]
      exact mod_small_add (Q 5) 4 _ (by decide) he
    have aCases := two_inner_ones (A 5) (carry A (W-6)) (B 5)
      (carry B (W-6)) aBound hα hβ hAe b5 hBe
    have hvalues := fourth_four_future_values (Q 5) (carry Q (L-6))
      (carry Q (L-5)) (A 5) (hQ.2.2.1 5 hi5) hγ he hqe a5Eq aCases
    refine Or.inl ⟨h4, ?_⟩
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hvalues
  · have a5Eq : A 5 = (Q 5+1)%10+3+carry Q (L-5) := by
      simpa only [h13, thirteen_bit _ he, Nat.add_assoc] using a5
    have aBound : A 5 ≤ 14 := by
      rw [a5Eq]
      exact mod_small_add (Q 5+1) 3 _ (by decide) he
    have aCases := two_inner_ones (A 5) (carry A (W-6)) (B 5)
      (carry B (W-6)) aBound hα hβ hAe b5 hBe
    have hvalues := fourth_thirteen_future_values (Q 5) (carry Q (L-6))
      (carry Q (L-5)) (A 5) (hQ.2.2.1 5 hi5) hγ he hqe a5Eq aCases
    refine Or.inr ⟨h13, ?_⟩
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hvalues

private theorem fifth_profile_low5
    (u t r q du dt dr a b c : Nat)
    (hdu : du ≤ 1) (hdt : dt ≤ 1) (hdr : dr ≤ 1)
    (ht : t = (u+du)%10+(u+a)%10)
    (hr : r = (t+dt)%10+(t+b)%10)
    (hq : q = (r+dr)%10+(r+c)%10)
    (hcase : (u,q,a,b,c) = (15,4,0,1,1) ∨
             (u,q,a,b,c) = (16,13,1,0,0)) :
    (u+du)/10 = 1 ∧ (t+dt)/10 = 1 ∧ (r+dr)/10 = 0 := by
  rcases hcase with h | h
  · have hs : u = 15 ∧ q = 4 ∧ a = 0 ∧ b = 1 ∧ c = 1 := by
      simpa only [Prod.mk.injEq] using h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
    exact ⟨by omega, by omega, by omega⟩
  · have hs : u = 16 ∧ q = 13 ∧ a = 1 ∧ b = 0 ∧ c = 0 := by
      simpa only [Prod.mk.injEq] using h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
    exact ⟨by omega, by omega, by omega⟩

private theorem first_sixth_scalar
    (x y z q a b c : Nat)
    (hx : 5 ≤ x) (hxb : x ≤ 18)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : 0 = (x+a)/10)
    (hy : y = (x+1)%10+(x+a)%10)
    (hT : 1 = (y+b)/10)
    (hz : z = (y+1)%10+(y+b)%10)
    (hR : 1 = (z+c)/10)
    (hq : q = z%10+(z+c)%10)
    (hvalues : q = 5 ∨ q = 9 ∨ q = 14) :
    (x,q,a,b,c) = (6,9,1,0,1) ∨
    (x,q,a,b,c) = (7,5,0,1,1) ∨
    (x,q,a,b,c) = (7,9,1,1,1) ∨
    (x,q,a,b,c) = (8,14,1,0,0) := by
  simp only [Prod.mk.injEq]
  rcases hvalues with h5 | h9 | h14 <;> omega

private theorem second_sixth_scalar
    (x y z q a b c : Nat)
    (hx : 6 ≤ x) (hxb : x ≤ 18)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : 1 = (x+a)/10)
    (hy : y = (x+1)%10+(x+a)%10)
    (hT : 0 = (y+b)/10)
    (hz : z = (y+1)%10+(y+b)%10)
    (hR : 0 = (z+c)/10)
    (hq : q = z%10+(z+c)%10)
    (hvalues : q = 5 ∨ q = 14) :
    (x,q,a,b,c) = (9,5,1,1,1) ∨
    (x,q,a,b,c) = (11,14,0,0,0) := by
  simp only [Prod.mk.injEq]
  rcases hvalues with h5 | h14 <;> omega

private theorem actual_sixth_relations
    (U : Nat → Nat) (L : Nat)
    (hUd : Admissible L U) (hTd : Admissible L (T U L))
    (hRd : Admissible L (R U L)) (hL : 6 ≤ L)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hcase : (U 4,Q U L 4,carry U (L-5),
                carry (T U L) (L-5),carry (R U L) (L-5)) = (15,4,0,1,1) ∨
             (U 4,Q U L 4,carry U (L-5),
                carry (T U L) (L-5),carry (R U L) (L-5)) = (16,13,1,0,0)) :
    carry U (L-5) = (U 5+carry U (L-6))/10 ∧
    T U L 5 = (U 5+1)%10+(U 5+carry U (L-6))%10 ∧
    carry (T U L) (L-5) = (T U L 5+carry (T U L) (L-6))/10 ∧
    R U L 5 = (T U L 5+1)%10+(T U L 5+carry (T U L) (L-6))%10 ∧
    carry (R U L) (L-5) = (R U L 5+carry (R U L) (L-6))/10 ∧
    Q U L 5 = R U L 5%10+(R U L 5+carry (R U L) (L-6))%10 := by
  obtain ⟨_, _, _, _, hi4, hi5, _, _, _, hr4, hr5⟩ :=
    sixth_indices L hL
  have hdu := carry_bounded U L hUd.2.2.1 4 (Nat.le_of_lt hi4)
  have hdt := carry_bounded (T U L) L hTd.2.2.1 4 (Nat.le_of_lt hi4)
  have hdr := carry_bounded (R U L) L hRd.2.2.1 4 (Nat.le_of_lt hi4)
  have eT4 := folded_emission_no_overflow U L 4 hi4 hUd.2.2.2.1 hcU
  have eR4 := folded_emission_no_overflow (T U L) L 4 hi4 hTd.2.2.2.1 hcT
  have eQ4 := folded_emission_no_overflow (R U L) L 4 hi4 hRd.2.2.2.1 hcR
  rw [hr4] at eT4 eR4 eQ4
  have hLow : carry U 5 = 1 ∧ carry (T U L) 5 = 1 ∧
      carry (R U L) 5 = 0 := by
    change (U 4+carry U 4)/10 = 1 ∧
      (T U L 4+carry (T U L) 4)/10 = 1 ∧
      (R U L 4+carry (R U L) 4)/10 = 0
    exact fifth_profile_low5 (U 4) (T U L 4) (R U L 4) (Q U L 4)
      (carry U 4) (carry (T U L) 4) (carry (R U L) 4)
      (carry U (L-5)) (carry (T U L) (L-5)) (carry (R U L) (L-5))
      hdu hdt hdr eT4 eR4 eQ4 hcase
  obtain ⟨lowU5, lowT5, lowR5⟩ := hLow
  have hU := (folded_carry_transition U L 5 hi5 hUd.2.2.2.1).2
  have hT := (folded_carry_transition (T U L) L 5 hi5 hTd.2.2.2.1).2
  have hR := (folded_carry_transition (R U L) L 5 hi5 hRd.2.2.2.1).2
  rw [hr5] at hU hT hR
  have eT : T U L 5 = (U 5+1)%10+(U 5+carry U (L-6))%10 := by
    simpa only [hr5, lowU5] using
      folded_emission_no_overflow U L 5 hi5 hUd.2.2.2.1 hcU
  have eR : R U L 5 = (T U L 5+1)%10+(T U L 5+carry (T U L) (L-6))%10 := by
    simpa only [hr5, lowT5] using
      folded_emission_no_overflow (T U L) L 5 hi5 hTd.2.2.2.1 hcT
  have eQ : Q U L 5 = R U L 5%10+(R U L 5+carry (R U L) (L-6))%10 := by
    simpa only [hr5, lowR5, Nat.add_zero] using
      folded_emission_no_overflow (R U L) L 5 hi5 hRd.2.2.2.1 hcR
  exact ⟨hU, eT, hT, eR, hR, eQ⟩

private theorem delayed_digit_lower (p d c : Nat) :
    d ≤ p%10+d+c := by omega

private theorem predecessor_sixth_lower
    (P : Nat → Nat) (K : Nat) (hP : Admissible K P) (hK : 6 ≤ K)
    (hg : carry P K = 1) (hP4 : P 4 ≤ 6) :
    P 4 ≤ nextColumns P K 5 := by
  obtain ⟨_, _, _, _, hi4, hi5, _, _, _, hr4, _⟩ :=
    sixth_indices K hK
  have hlow4 := carry_bounded P K hP.2.2.1 4 (Nat.le_of_lt hi4)
  have hhigh5 := carry_bounded P K hP.2.2.1 (K-5) (Nat.sub_le K 5)
  have hP4small : P 4 ≤ 8 := Nat.le_trans hP4 (by decide : 6 ≤ 8)
  have low5 : carry P 5 = 0 := by
    change (P 4+carry P 4)/10 = 0
    exact (digit_with_bit _ _ hP4small hlow4).1
  have delay4 := folded_delay_update P K 4 hi4 hP.2.2.2.1
  rw [hr4] at delay4
  have delay4' : extended P K (K-5) = P 4+carry P (K-5) :=
    delay4.trans (digit_with_bit _ _ hP4small hhigh5).2
  have e5 : nextColumns P K 5 = P 5%10+P 4+carry P (K-5) := by
    simpa only [low5, Nat.add_zero, delay4', Nat.add_assoc] using
      folded_emission_overflow P K 5 hi5 hg
  rw [e5]
  exact delayed_digit_lower _ _ _

/-- The two surviving actual fifth profiles have four and two correlated sixth profiles. -/
theorem same_history_correlated_sixth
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
    11 ≤ K ∧
    (U 3,Q U L 3,carry U (L-4),carry (T U L) (L-4),carry (R U L) (L-4))
      = (3,14,1,1,0) ∧
    (((P 4,U 4,Q U L 4,carry U (L-5),carry (T U L) (L-5),carry (R U L) (L-5))
        = (5,15,4,0,1,1) ∧
      ((U 5,Q U L 5,carry U (L-6),carry (T U L) (L-6),carry (R U L) (L-6))
          = (6,9,1,0,1) ∨
       (U 5,Q U L 5,carry U (L-6),carry (T U L) (L-6),carry (R U L) (L-6))
          = (7,5,0,1,1) ∨
       (U 5,Q U L 5,carry U (L-6),carry (T U L) (L-6),carry (R U L) (L-6))
          = (7,9,1,1,1) ∨
       (U 5,Q U L 5,carry U (L-6),carry (T U L) (L-6),carry (R U L) (L-6))
          = (8,14,1,0,0))) ∨
     ((P 4,U 4,Q U L 4,carry U (L-5),carry (T U L) (L-5),carry (R U L) (L-5))
        = (6,16,13,1,0,0) ∧
      ((U 5,Q U L 5,carry U (L-6),carry (T U L) (L-6),carry (R U L) (L-6))
          = (9,5,1,1,1) ∨
       (U 5,Q U L 5,carry U (L-6),carry (T U L) (L-6),carry (R U L) (L-6))
          = (11,14,0,0,0)))) := by
  dsimp only
  intro hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hgQ hA hB hS2
  let U := nextColumns P K
  let L := nextWidth P K
  obtain ⟨hWidth, hOld, hFifth⟩ :=
    ZeroFourSixthRefined.same_history_width_and_sixth_restriction P K hP hK
      hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hgQ hA hB hS2
  have hK6 : 6 ≤ K := Nat.le_trans (by decide : 6 ≤ 11) hWidth
  have hgP : carry P K = 1 :=
    (ZeroFourWithPredecessor.same_history_with_predecessor P K hP hK
      hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hgQ hA hB hS2).1
  have hL : L = K+1 := by
    simp only [L, nextWidth, hgP, Nat.one_ne_zero, if_false]
  have hL6 : 6 ≤ L := by
    rw [hL]
    exact Nat.le_trans hK6 (Nat.le_succ K)
  obtain ⟨_, _, _, _, _, hi5, _, _, _, _, _⟩ := sixth_indices L hL6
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
  have q3 : Q U L 3 = 14 :=
    congrArg (fun z : Nat × Nat × Nat × Nat × Nat => z.2.1) hOld
  have q4Cases : Q U L 4 = 4 ∨ Q U L 4 = 13 := by
    rcases hFifth with h | h
    · exact Or.inl
        (congrArg (fun z : Nat × Nat × Nat × Nat × Nat × Nat => z.2.2.1) h)
    · exact Or.inr
        (congrArg (fun z : Nat × Nat × Nat × Nat × Nat × Nat => z.2.2.1) h)
  have hProfile :
      (U 4,Q U L 4,carry U (L-5),carry (T U L) (L-5),carry (R U L) (L-5))
        = (15,4,0,1,1) ∨
      (U 4,Q U L 4,carry U (L-5),carry (T U L) (L-5),carry (R U L) (L-5))
        = (16,13,1,0,0) := by
    rcases hFifth with h | h
    · exact Or.inl (congrArg Prod.snd h)
    · exact Or.inr (congrArg Prod.snd h)
  have hP4 : P 4 ≤ 6 := by
    rcases hFifth with h | h
    · have he : P 4 = 5 := congrArg Prod.fst h
      simpa only [he] using (by decide : (5 : Nat) ≤ 6)
    · have he : P 4 = 6 := congrArg Prod.fst h
      simpa only [he] using (Nat.le_refl 6)
  have hLower : P 4 ≤ U 5 := predecessor_sixth_lower P K hP hK6 hgP hP4
  have hFuture := shared_future_sixth (Q U L) L hQd hL6
    hQ0 hQone hQtwo q3 q4Cases hgQ hA hB hS2
  obtain ⟨hUr, eT, hTr, eR, hRr, eQ⟩ :=
    actual_sixth_relations U L hUd hTd hRd hL6 hcu hct hcr hProfile
  have hxb := hUd.2.2.1 5 hi5
  have ha := carry_bounded U L hUd.2.2.1 (L-6) (Nat.sub_le L 6)
  have hb := carry_bounded (T U L) L hTd.2.2.1 (L-6) (Nat.sub_le L 6)
  have hc := carry_bounded (R U L) L hRd.2.2.1 (L-6) (Nat.sub_le L 6)
  refine ⟨hWidth, hOld, ?_⟩
  rcases hFifth with hFirst | hSecond
  · have hParts : P 4 = 5 ∧ U 4 = 15 ∧ Q U L 4 = 4 ∧
        carry U (L-5) = 0 ∧ carry (T U L) (L-5) = 1 ∧
        carry (R U L) (L-5) = 1 := by
      simpa only [Prod.mk.injEq] using hFirst
    obtain ⟨p4, _, q4, hu5, ht5, hr5⟩ := hParts
    have hLow : 5 ≤ U 5 := by simpa only [p4] using hLower
    have qValues : Q U L 5 = 5 ∨ Q U L 5 = 9 ∨ Q U L 5 = 14 := by
      rcases hFuture with h | h
      · simpa only [List.mem_cons, List.not_mem_nil, or_false] using h.2
      · exact False.elim ((by decide : (4 : Nat) ≠ 13) (q4.symm.trans h.1))
    rw [hu5] at hUr
    rw [ht5] at hTr
    rw [hr5] at hRr
    refine Or.inl ⟨hFirst, ?_⟩
    exact first_sixth_scalar (U 5) (T U L 5) (R U L 5) (Q U L 5)
      (carry U (L-6)) (carry (T U L) (L-6)) (carry (R U L) (L-6))
      hLow hxb ha hb hc hUr eT hTr eR hRr eQ qValues
  · have hParts : P 4 = 6 ∧ U 4 = 16 ∧ Q U L 4 = 13 ∧
        carry U (L-5) = 1 ∧ carry (T U L) (L-5) = 0 ∧
        carry (R U L) (L-5) = 0 := by
      simpa only [Prod.mk.injEq] using hSecond
    obtain ⟨p4, _, q4, hu5, ht5, hr5⟩ := hParts
    have hLow : 6 ≤ U 5 := by simpa only [p4] using hLower
    have qValues : Q U L 5 = 5 ∨ Q U L 5 = 14 := by
      rcases hFuture with h | h
      · exact False.elim ((by decide : (13 : Nat) ≠ 4) (q4.symm.trans h.1))
      · simpa only [List.mem_cons, List.not_mem_nil, or_false] using h.2
    rw [hu5] at hUr
    rw [ht5] at hTr
    rw [hr5] at hRr
    refine Or.inr ⟨hSecond, ?_⟩
    exact second_sixth_scalar (U 5) (T U L 5) (R U L 5) (Q U L 5)
      (carry U (L-6)) (carry (T U L) (L-6)) (carry (R U L) (L-6))
      hLow hxb ha hb hc hUr eT hTr eR hRr eQ qValues

#print axioms shared_future_sixth
#print axioms same_history_correlated_sixth

end P196.Actual196NongrowthAdjacency.ZeroFourSixthCases
