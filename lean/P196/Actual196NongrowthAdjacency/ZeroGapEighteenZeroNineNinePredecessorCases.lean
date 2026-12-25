import P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent

/-!
Necessary prefix cases for five supplied physical predecessor edges ending
in 18,0,9,9. The accepted four-edge entry theorem supplies the first three
coordinates and nongrowth clocks. Only the fourth-coordinate propagation
and the preceding growth edge are proved here.
No predecessor existence, orbit occurrence, or first-hit claim is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def EarlierPrefixCases (a : Nat → Nat) : Prop :=
  (a 0 = 10 ∧ a 1 = 1 ∧ a 2 = 18) ∨
  (a 0 = 10 ∧ a 1 = 1 ∧ a 2 = 9 ∧ a 3 = 0) ∨
  (a 0 = 10 ∧ a 1 = 10 ∧ a 2 = 18 ∧ (a 3 = 0 ∨ a 3 = 9))

private theorem fourth_zero_one_scalar
    (x z y : Nat) (hx : x ≤ 18) (hz : z ≤ 1)
    (hq : (x+z)/10 = 1) (he : y = x%10+(x+z)%10) :
    (y = 9 → x = 9 ∨ x = 14) ∧
    (y = 14 → x = 17) ∧
    (y = 17 → x = 18) := by
  constructor
  · intro hy
    omega
  constructor
  · intro hy
    omega
  · intro hy
    omega

private theorem fourth_one_zero_scalar
    (x z y : Nat) (hx : x ≤ 18) (hz : z ≤ 1)
    (hq : (x+z)/10 = 0) (he : y = (x+1)%10+(x+z)%10)
    (hy : y = 9 ∨ y = 14 ∨ y = 17 ∨ y = 18) :
    x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 9 := by
  rcases hy with h9 | h14 | h17 | h18
  · omega
  · omega
  · omega
  · omega

private theorem fourth_zero_one_cases
    (a : Nat → Nat) (L : Nat) (ha : Admissible L a)
    (hL : 4 ≤ L) (hc : carry a L = 0)
    (hl : carry a 3 = 0) (hh : carry a (L-3) = 1) :
    (nextColumns a L 3 = 9 → a 3 = 9 ∨ a 3 = 14) ∧
    (nextColumns a L 3 = 14 → a 3 = 17) ∧
    (nextColumns a L 3 = 17 → a 3 = 18) := by
  have hi : 3 < L := by omega
  have hr : L-1-3 = L-4 := by omega
  have hz := carry_bounded a L ha.2.2.1 (L-4) (Nat.sub_le L 4)
  have hq : (a 3+carry a (L-4))/10 = 1 := by
    have h := (folded_carry_transition a L 3 hi ha.2.2.2.1).2
    simpa only [hr, hh] using h.symm
  have he : nextColumns a L 3 =
      a 3%10+(a 3+carry a (L-4))%10 := by
    simpa only [hr, hl, Nat.add_zero] using
      folded_emission_no_overflow a L 3 hi ha.2.2.2.1 hc
  exact fourth_zero_one_scalar (a 3) (carry a (L-4))
    (nextColumns a L 3) (ha.2.2.1 3 hi) hz hq he

private theorem fourth_one_zero_cases
    (a : Nat → Nat) (L : Nat) (ha : Admissible L a)
    (hL : 4 ≤ L) (hc : carry a L = 0)
    (hl : carry a 3 = 1) (hh : carry a (L-3) = 0)
    (hy : nextColumns a L 3 = 9 ∨ nextColumns a L 3 = 14 ∨
      nextColumns a L 3 = 17 ∨ nextColumns a L 3 = 18) :
    a 3 = 4 ∨ a 3 = 6 ∨ a 3 = 8 ∨ a 3 = 9 := by
  have hi : 3 < L := by omega
  have hr : L-1-3 = L-4 := by omega
  have hz := carry_bounded a L ha.2.2.1 (L-4) (Nat.sub_le L 4)
  have hq : (a 3+carry a (L-4))/10 = 0 := by
    have h := (folded_carry_transition a L 3 hi ha.2.2.2.1).2
    simpa only [hr, hh] using h.symm
  have he : nextColumns a L 3 =
      (a 3+1)%10+(a 3+carry a (L-4))%10 := by
    simpa only [hr, hl] using
      folded_emission_no_overflow a L 3 hi ha.2.2.2.1 hc
  exact fourth_one_zero_scalar (a 3) (carry a (L-4))
    (nextColumns a L 3) (ha.2.2.1 3 hi) hz hq he hy

private theorem growing_one_two_ten_scalar
    (x y z b c d e : Nat)
    (hx : x ≤ 18) (hy : y ≤ 18) (hz : z ≤ 18)
    (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1) (he : e ≤ 1)
    (hh1 : b = (x+c)/10) (hh2 : c = (y+d)/10)
    (hh3 : d = (z+e)/10)
    (h1 : (x+1)%10+(10+b)%10 = 2)
    (h2 : (y+(x+1)/10)%10+(x+c)%10 = 10)
    (h3 : (z+(y+(x+1)/10)/10)%10+(y+d)%10 ≤ 9) :
    (x = 1 ∧ y = 18) ∨
    (x = 1 ∧ y = 9 ∧ z = 0) ∨
    (x = 10 ∧ y = 18 ∧ (z = 0 ∨ z = 9)) := by
  by_cases hb0 : b = 0
  · have hx1 : x = 1 := by omega
    simp only [hx1] at hh1 h2 h3
    change y%10+(1+c)%10 = 10 at h2
    change (z+y/10)%10+(y+d)%10 ≤ 9 at h3
    by_cases hc0 : c = 0
    · have hy9 : y = 9 := by omega
      simp only [hy9] at hh2 h3
      change z%10+(9+d)%10 ≤ 9 at h3
      have hd0 : d = 0 := by omega
      have hz0 : z = 0 := by omega
      exact Or.inr (Or.inl ⟨hx1, hy9, hz0⟩)
    · have hc1 : c = 1 := by omega
      have hy18 : y = 18 := by omega
      exact Or.inl ⟨hx1, hy18⟩
  · have hb1 : b = 1 := by omega
    have hx10 : x = 10 := by omega
    simp only [hx10] at hh1 h2 h3
    change (y+1)%10+(10+c)%10 = 10 at h2
    change (z+(y+1)/10)%10+(y+d)%10 ≤ 9 at h3
    have hc1 : c = 1 := by omega
    have hy18 : y = 18 := by omega
    simp only [hy18] at hh2 h3
    change (z+1)%10+(18+d)%10 ≤ 9 at h3
    have hzcases : z = 0 ∨ z = 9 := by
      by_cases hd0 : d = 0
      · omega
      · have hd1 : d = 1 := by omega
        omega
    exact Or.inr (Or.inr ⟨hx10, hy18, hzcases⟩)

private theorem one_two_ten_with_small_fourth
    (a : Nat → Nat) (L : Nat)
    (ha : Admissible L a) (hL : 4 ≤ L)
    (h0 : nextColumns a L 0 = 1)
    (h1 : nextColumns a L 1 = 2)
    (h2 : nextColumns a L 2 = 10)
    (h3 : nextColumns a L 3 ≤ 9) :
    carry a L = 1 ∧ EarlierPrefixCases a := by
  have hb := carry_bounded a L ha.2.2.1
  have hlast := hb L (Nat.le_refl L)
  have hx0 := ha.2.2.1 0 (by omega)
  have hx1 := ha.2.2.1 1 (by omega)
  have hx2 := ha.2.2.1 2 (by omega)
  have hx3 := ha.2.2.1 3 (by omega)
  have hpositive := ha.2.1
  have hb1 := hb (L-1) (Nat.sub_le L 1)
  have hb2 := hb (L-2) (Nat.sub_le L 2)
  have hb3 := hb (L-3) (Nat.sub_le L 3)
  have hb4 := hb (L-4) (Nat.sub_le L 4)
  have hzero : carry a 0 = 0 := rfl
  have hc : carry a L = 1 := by
    by_cases hc0 : carry a L = 0
    · have hq : (a 0+carry a (L-1))/10 = 0 := by
        have h := (folded_carry_transition a L 0 (by omega) ha.2.2.2.1).2
        simpa only [Nat.sub_zero, hc0] using h.symm
      have he0 : a 0%10+(a 0+carry a (L-1))%10 = 1 := by
        have h := (folded_emission_no_overflow a L 0
          (by omega) ha.2.2.2.1 hc0).symm.trans h0
        simpa only [Nat.sub_zero, hzero, Nat.add_zero] using h
      omega
    · omega
  have htop : extended a L L = 1 := by
    simp only [extended, Nat.lt_irrefl, if_false, hc]
  have he0 : nextColumns a L 0 = a 0%10+1 := by
    simpa only [Nat.sub_zero, hzero, Nat.add_zero, htop] using
      folded_emission_overflow a L 0 (by omega) hc
  have ha0 : a 0 = 10 := by omega
  have hl1 : carry a 1 = 1 := by
    change a 0/10 = 1
    rw [ha0]
  have hl2 : carry a 2 = (a 1+1)/10 := by
    change (a 1+carry a 1)/10 = (a 1+1)/10
    rw [hl1]
  have hl3 : carry a 3 = (a 2+(a 1+1)/10)/10 := by
    change (a 2+carry a 2)/10 = (a 2+(a 1+1)/10)/10
    rw [hl2]
  have ix1 : L-1-1 = L-2 := by omega
  have ix2 : L-1-2 = L-3 := by omega
  have ix3 : L-1-3 = L-4 := by omega
  have hh1 : carry a (L-1) = (a 1+carry a (L-2))/10 := by
    simpa only [ix1] using
      (folded_carry_transition a L 1 (by omega) ha.2.2.2.1).2
  have hh2 : carry a (L-2) = (a 2+carry a (L-3))/10 := by
    simpa only [ix2] using
      (folded_carry_transition a L 2 (by omega) ha.2.2.2.1).2
  have hh3 : carry a (L-3) = (a 3+carry a (L-4))/10 := by
    simpa only [ix3] using
      (folded_carry_transition a L 3 (by omega) ha.2.2.2.1).2
  have hd1 : extended a L (L-1) = (10+carry a (L-1))%10 := by
    simpa only [Nat.sub_zero, ha0] using
      folded_delay_update a L 0 (by omega) ha.2.2.2.1
  have hd2 : extended a L (L-2) = (a 1+carry a (L-2))%10 := by
    simpa only [ix1] using
      folded_delay_update a L 1 (by omega) ha.2.2.2.1
  have hd3 : extended a L (L-3) = (a 2+carry a (L-3))%10 := by
    simpa only [ix2] using
      folded_delay_update a L 2 (by omega) ha.2.2.2.1
  have he1 : (a 1+1)%10+(10+carry a (L-1))%10 = 2 := by
    have h := (folded_emission_overflow a L 1 (by omega) hc).symm.trans h1
    simpa only [hl1, hd1] using h
  have he2 : (a 2+(a 1+1)/10)%10+(a 1+carry a (L-2))%10 = 10 := by
    have h := (folded_emission_overflow a L 2 (by omega) hc).symm.trans h2
    simpa only [hl2, hd2] using h
  have he3 : (a 3+(a 2+(a 1+1)/10)/10)%10+
      (a 2+carry a (L-3))%10 ≤ 9 := by
    have h := folded_emission_overflow a L 3 (by omega) hc
    rw [h] at h3
    simpa only [hl3, hd3] using h3
  have hs := growing_one_two_ten_scalar (a 1) (a 2) (a 3)
    (carry a (L-1)) (carry a (L-2)) (carry a (L-3)) (carry a (L-4))
    hx1 hx2 hx3 hb1 hb2 hb3 hb4 hh1 hh2 hh3 he1 he2 he3
  refine ⟨hc, ?_⟩
  rcases hs with ⟨ha1, ha2⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩
  · exact Or.inl ⟨ha0, ha1, ha2⟩
  · exact Or.inr (Or.inl ⟨ha0, ha1, ha2, ha3⟩)
  · exact Or.inr (Or.inr ⟨ha0, ha1, ha2, ha3⟩)

private theorem finite_successor_admissible
    (a b : Nat → Nat) (L W : Nat)
    (ha : Admissible L a) (hw : nextWidth a L = W)
    (he : ∀ i, i < W → nextColumns a L i = b i) :
    Admissible W b := by
  have h : Admissible W (nextColumns a L) := by
    simpa only [hw] using NormalizationBridge.admissible_next a L ha
  exact NormalizationBridge.admissible_congr W (nextColumns a L) b h he

/-- Five supplied complete successor edges ending in prefix18,0,9,9 retain
the accepted four nongrowth entry records. Their new fourth-coordinate
constraints force the earliest edge to grow and give three necessary source
prefix alternatives. No earlier predecessor or orbit occurrence is asserted. -/
theorem five_predecessors_of_eighteen_zero_nine_nine_cases
    (a b c d e p : Nat → Nat) (A B C D E P : Nat)
    (ha : Admissible A a) (hA : 4 ≤ A)
    (hAB : nextWidth a A = B)
    (hBC : nextWidth b B = C)
    (hCD : nextWidth c C = D)
    (hDE : nextWidth d D = E)
    (hEP : nextWidth e E = P)
    (hab : ∀ i, i < B → nextColumns a A i = b i)
    (hbc : ∀ i, i < C → nextColumns b B i = c i)
    (hcd : ∀ i, i < D → nextColumns c C i = d i)
    (hde : ∀ i, i < E → nextColumns d D i = e i)
    (hep : ∀ i, i < P → nextColumns e E i = p i)
    (hp0 : p 0 = 18) (hp1 : p 1 = 0) (hp2 : p 2 = 9)
    (hp3 : p 3 = 9) :
    TwoFiveZeroEntry b B ∧
    FourTenOneEntry c C ∧
    NineZeroFourEntry d D ∧
    EighteenZeroNineEntry e E ∧
    B = C ∧ C = D ∧ D = E ∧ E = P ∧
    (e 3 = 9 ∨ e 3 = 14) ∧
    (d 3 = 9 ∨ d 3 = 14 ∨ d 3 = 17) ∧
    (c 3 = 9 ∨ c 3 = 14 ∨ c 3 = 17 ∨ c 3 = 18) ∧
    (b 3 = 4 ∨ b 3 = 6 ∨ b 3 = 8 ∨ b 3 = 9) ∧
    carry a A = 1 ∧ B = A+1 ∧ EarlierPrefixCases a := by
  have hb := finite_successor_admissible a b A B ha hAB hab
  have hc := finite_successor_admissible b c B C hb hBC hbc
  have hd := finite_successor_admissible c d C D hc hCD hcd
  have he := finite_successor_admissible d e D E hd hDE hde
  have hABle : A ≤ B := by
    rw [← hAB]
    unfold nextWidth
    split <;> omega
  have hB : 4 ≤ B := Nat.le_trans hA hABle
  obtain ⟨eb, ec, ed, ee, wBC, wCD, wDE, wEP⟩ :=
    four_predecessors_of_eighteen_zero_nine_are_nongrowth
      b c d e p B C D E P hb (by omega)
      hBC hCD hDE hEP hbc hcd hde hep hp0 hp1 hp2
  have hC : 4 ≤ C := by omega
  have hD : 4 ≤ D := by omega
  have hE : 4 ≤ E := by omega
  have hP : 4 ≤ P := by omega
  have bports :
      carry b B = 0 ∧ carry b 3 = 1 ∧ carry b (B-3) = 0 := by
    rcases eb with ⟨hn, _, _, _, _, _, hl, _, _, hh⟩
    exact ⟨hn, hl, hh⟩
  have cports :
      carry c C = 0 ∧ carry c 3 = 0 ∧ carry c (C-3) = 1 := by
    rcases ec with ⟨hn, _, _, _, _, _, hl, _, _, hh⟩
    exact ⟨hn, hl, hh⟩
  have dports :
      carry d D = 0 ∧ carry d 3 = 0 ∧ carry d (D-3) = 1 := by
    rcases ed with ⟨hn, _, _, _, _, _, hl, _, _, hh⟩
    exact ⟨hn, hl, hh⟩
  have eports :
      carry e E = 0 ∧ carry e 3 = 0 ∧ carry e (E-3) = 1 := by
    rcases ee with ⟨hn, _, _, _, _, _, hl, _, _, hh⟩
    exact ⟨hn, hl, hh⟩
  have enext := fourth_zero_one_cases e E he hE
    eports.1 eports.2.1 eports.2.2
  have dnext := fourth_zero_one_cases d D hd hD
    dports.1 dports.2.1 dports.2.2
  have cnext := fourth_zero_one_cases c C hc hC
    cports.1 cports.2.1 cports.2.2
  have e3cases : e 3 = 9 ∨ e 3 = 14 :=
    enext.1 ((hep 3 (by omega)).trans hp3)
  have d3cases : d 3 = 9 ∨ d 3 = 14 ∨ d 3 = 17 := by
    rcases e3cases with he9 | he14
    · rcases dnext.1 ((hde 3 (by omega)).trans he9) with hd9 | hd14
      · exact Or.inl hd9
      · exact Or.inr (Or.inl hd14)
    · exact Or.inr (Or.inr (dnext.2.1 ((hde 3 (by omega)).trans he14)))
  have c3cases : c 3 = 9 ∨ c 3 = 14 ∨ c 3 = 17 ∨ c 3 = 18 := by
    rcases d3cases with hd9 | hd14 | hd17
    · rcases cnext.1 ((hcd 3 (by omega)).trans hd9) with hc9 | hc14
      · exact Or.inl hc9
      · exact Or.inr (Or.inl hc14)
    · exact Or.inr (Or.inr (Or.inl
        (cnext.2.1 ((hcd 3 (by omega)).trans hd14))))
    · exact Or.inr (Or.inr (Or.inr
        (cnext.2.2 ((hcd 3 (by omega)).trans hd17))))
  have bnext : nextColumns b B 3 = 9 ∨ nextColumns b B 3 = 14 ∨
      nextColumns b B 3 = 17 ∨ nextColumns b B 3 = 18 := by
    simpa only [hbc 3 (by omega)] using c3cases
  have b3cases : b 3 = 4 ∨ b 3 = 6 ∨ b 3 = 8 ∨ b 3 = 9 :=
    fourth_one_zero_cases b B hb hB bports.1 bports.2.1 bports.2.2 bnext
  have hasmall : nextColumns a A 3 ≤ 9 := by
    rw [hab 3 (by omega)]
    omega
  obtain ⟨haGrow, haCases⟩ := one_two_ten_with_small_fourth a A ha hA
    ((hab 0 (by omega)).trans eb.2.1)
    ((hab 1 (by omega)).trans eb.2.2.1)
    ((hab 2 (by omega)).trans eb.2.2.2.1) hasmall
  have wAB : B = A+1 := by
    simpa only [nextWidth, haGrow, Nat.one_ne_zero, if_false] using hAB.symm
  exact ⟨eb, ec, ed, ee, wBC, wCD, wDE, wEP,
    e3cases, d3cases, c3cases, b3cases, haGrow, wAB, haCases⟩

#print axioms five_predecessors_of_eighteen_zero_nine_nine_cases

end P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases
