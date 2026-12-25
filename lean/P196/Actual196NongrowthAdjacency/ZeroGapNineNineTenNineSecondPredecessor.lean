import P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor

/-!
Necessary actual immediate-predecessor profiles for the three nongrowth
9,9,10,9 source heads. The original entry theorem is imported and reused.
Both clocks and the full finite SAME-edge join are retained; no earlier
predecessor existence, orbit occurrence, or further prefix exclusion is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000


def PrefixCarryProfile
    (a : Nat → Nat) (L A B C D l1 l2 l3 l4 r1 r2 r3 r4 : Nat) : Prop :=
  a 0 = A ∧ a 1 = B ∧ a 2 = C ∧ a 3 = D ∧
  carry a 1 = l1 ∧ carry a 2 = l2 ∧ carry a 3 = l3 ∧ carry a 4 = l4 ∧
  carry a (L-1) = r1 ∧ carry a (L-2) = r2 ∧
  carry a (L-3) = r3 ∧ carry a (L-4) = r4

def SecondPredecessorSupport
    (a : Nat → Nat) (L : Nat) (b : Nat → Nat) (W : Nat) : Prop :=
  (carry a L = 0 ∧ W = L ∧
    ((b 1 = 9 ∧ b 2 = 15 ∧
      ((b 3 = 4 ∧ PrefixCarryProfile a L 2 4 17 11 0 0 1 1 0 1 1 1) ∨
       (b 3 = 9 ∧ PrefixCarryProfile a L 2 4 17 14 0 0 1 1 0 1 1 0))) ∨
     (b 1 = 14 ∧ b 2 = 14 ∧ b 3 = 14 ∧
      PrefixCarryProfile a L 2 7 7 7 0 0 0 0 0 0 0 0))) ∨
  (carry a L = 1 ∧ W = L+1 ∧ b 1 = 9 ∧ b 2 = 15 ∧
    ((b 3 = 4 ∧
      PrefixCarryProfile a L 13 5 9 14 1 0 0 1 0 1 1 (carry a (L-4)) ∧
      carry a (L-4) ≤ 1) ∨
     (b 3 = 9 ∧ PrefixCarryProfile a L 13 5 9 9 1 0 0 0 0 1 1 1)))

private def OutputHeads (b : Nat → Nat) : Prop :=
  (b 1 = 9 ∧ b 2 = 15 ∧ (b 3 = 4 ∨ b 3 = 9)) ∨
  (b 1 = 14 ∧ b 2 = 14 ∧ b 3 = 14)

private structure NongrowthCell (x l u h z y : Nat) : Prop where
  coefficient_bound : x ≤ 18
  low_bound : l ≤ 1
  next_low_bound : u ≤ 1
  high_bound : h ≤ 1
  next_high_bound : z ≤ 1
  low_equation : u = (x+l)/10
  high_equation : h = (x+z)/10
  emission : y = (x+l)%10+(x+z)%10

private theorem actual_nongrowth_cell
    (a : Nat → Nat) (L i : Nat) (ha : Admissible L a)
    (hi : i < L) (hc : carry a L = 0) :
    NongrowthCell (a i) (carry a i) (carry a (i+1))
      (carry a (L-i)) (carry a (L-(i+1))) (nextColumns a L i) := by
  have hb := carry_bounded a L ha.2.2.1
  have hr : L-1-i = L-(i+1) := by omega
  have ht := folded_carry_transition a L i hi ha.2.2.2.1
  refine ⟨ha.2.2.1 i hi, hb i (by omega), hb (i+1) (by omega),
    hb (L-i) (by omega), hb (L-(i+1)) (by omega), ht.1, ?_, ?_⟩
  · simpa only [hr] using ht.2
  · simpa only [hr] using
      folded_emission_no_overflow a L i hi ha.2.2.2.1 hc

private theorem nongrowth_outer_four
    {x u z : Nat} (hc : NongrowthCell x 0 u 0 z 4) :
    x = 2 ∧ u = 0 ∧ z = 0 := by
  rcases hc with ⟨hx, _, huB, _, hz, hu, hh, he⟩
  omega

private theorem nine_at_zero_zero
    {x u z : Nat} (hc : NongrowthCell x 0 u 0 z 9) :
    x = 4 ∧ u = 0 ∧ z = 1 := by
  rcases hc with ⟨hx, _, huB, _, hz, hu, hh, he⟩
  omega

private theorem fifteen_at_zero_one
    {x u z : Nat} (hc : NongrowthCell x 0 u 1 z 15) :
    x = 17 ∧ u = 1 ∧ z = 1 := by
  rcases hc with ⟨hx, _, huB, _, hz, hu, hh, he⟩
  omega

private theorem four_at_one_one
    {x u z : Nat} (hc : NongrowthCell x 1 u 1 z 4) :
    x = 11 ∧ u = 1 ∧ z = 1 := by
  rcases hc with ⟨hx, _, huB, _, hz, hu, hh, he⟩
  omega

private theorem nine_at_one_one
    {x u z : Nat} (hc : NongrowthCell x 1 u 1 z 9) :
    x = 14 ∧ u = 1 ∧ z = 0 := by
  rcases hc with ⟨hx, _, huB, _, hz, hu, hh, he⟩
  omega

private theorem fourteen_at_zero_zero
    {x u z : Nat} (hc : NongrowthCell x 0 u 0 z 14) :
    x = 7 ∧ u = 0 ∧ z = 0 := by
  rcases hc with ⟨hx, _, huB, _, hz, hu, hh, he⟩
  omega

private theorem growth_outer_four
    (x u z : Nat) (hx : x ≤ 18) (hz : z ≤ 1)
    (hu : u = x/10) (hh : (x+z)/10 = 1)
    (he : 4+10*u = x+1) :
    x = 13 ∧ u = 1 := by omega

private theorem growth_four_nine_fifteen
    (x y z b c d e Y : Nat)
    (hx : x ≤ 18) (hy : y ≤ 18) (hz : z ≤ 18)
    (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1) (he : e ≤ 1)
    (hh1 : b = (x+c)/10) (hh2 : c = (y+d)/10)
    (hh3 : d = (z+e)/10)
    (h1 : (x+1)%10+(13+b)%10 = 9)
    (h2 : (y+(x+1)/10)%10+(x+c)%10 = 15)
    (h3 : (z+(y+(x+1)/10)/10)%10+(y+d)%10 = Y)
    (hY : Y = 4 ∨ Y = 9) :
    x = 5 ∧ y = 9 ∧ b = 0 ∧ c = 1 ∧ d = 1 ∧
      ((Y = 4 ∧ z = 14) ∨ (Y = 9 ∧ z = 9 ∧ e = 1)) := by
  have hb0 : b = 0 := by
    by_cases hb0 : b = 0
    · exact hb0
    · have hb1 : b = 1 := by omega
      have hx14 : x = 14 := by omega
      simp only [hx14] at hh1 h2
      change (y+1)%10+(14+c)%10 = 15 at h2
      omega
  have hx5 : x = 5 := by omega
  simp only [hx5] at hh1 h2 h3
  change y%10+(5+c)%10 = 15 at h2
  change (z+y/10)%10+(y+d)%10 = Y at h3
  have hc1 : c = 1 := by omega
  have hy9 : y = 9 := by omega
  simp only [hy9] at hh2 h3
  change z%10+(9+d)%10 = Y at h3
  have hd1 : d = 1 := by omega
  refine ⟨hx5, hy9, hb0, hc1, hd1, ?_⟩
  rcases hY with hY4 | hY9
  · have hz14 : z = 14 := by omega
    exact Or.inl ⟨hY4, hz14⟩
  · have hz9 : z = 9 := by omega
    have he1 : e = 1 := by omega
    exact Or.inr ⟨hY9, hz9, he1⟩

private theorem growth_second_fourteen_impossible
    (x b : Nat) (hb : b ≤ 1)
    (he : (x+1)%10+(13+b)%10 = 14) : False := by omega

private theorem actual_nongrowth_heads
    (a : Nat → Nat) (L : Nat) (ha : Admissible L a) (hL : 4 ≤ L)
    (hc : carry a L = 0) (h0 : nextColumns a L 0 = 4)
    (hh : OutputHeads (nextColumns a L)) :
    SecondPredecessorSupport a L (nextColumns a L) L := by
  have hz : carry a 0 = 0 := rfl
  have c0 : NongrowthCell (a 0) 0 (carry a 1) 0 (carry a (L-1)) 4 := by
    simpa only [Nat.sub_zero, hz, hc, h0] using
      actual_nongrowth_cell a L 0 ha (by omega) hc
  obtain ⟨ha0, hl1, hr1⟩ := nongrowth_outer_four c0
  unfold SecondPredecessorSupport
  apply Or.inl
  refine ⟨hc, rfl, ?_⟩
  rcases hh with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have c1 : NongrowthCell (a 1) 0 (carry a 2) 0 (carry a (L-2)) 9 := by
      simpa only [hl1, hr1, h1] using
        actual_nongrowth_cell a L 1 ha (by omega) hc
    obtain ⟨ha1, hl2, hr2⟩ := nine_at_zero_zero c1
    have c2 : NongrowthCell (a 2) 0 (carry a 3) 1 (carry a (L-3)) 15 := by
      simpa only [hl2, hr2, h2] using
        actual_nongrowth_cell a L 2 ha (by omega) hc
    obtain ⟨ha2, hl3, hr3⟩ := fifteen_at_zero_one c2
    apply Or.inl
    refine ⟨h1, h2, ?_⟩
    rcases h3 with h34 | h39
    · have c3 : NongrowthCell (a 3) 1 (carry a 4) 1 (carry a (L-4)) 4 := by
        simpa only [hl3, hr3, h34] using
          actual_nongrowth_cell a L 3 ha (by omega) hc
      obtain ⟨ha3, hl4, hr4⟩ := four_at_one_one c3
      have hp : PrefixCarryProfile a L 2 4 17 11 0 0 1 1 0 1 1 1 :=
        ⟨ha0, ha1, ha2, ha3, hl1, hl2, hl3, hl4, hr1, hr2, hr3, hr4⟩
      exact Or.inl ⟨h34, hp⟩
    · have c3 : NongrowthCell (a 3) 1 (carry a 4) 1 (carry a (L-4)) 9 := by
        simpa only [hl3, hr3, h39] using
          actual_nongrowth_cell a L 3 ha (by omega) hc
      obtain ⟨ha3, hl4, hr4⟩ := nine_at_one_one c3
      have hp : PrefixCarryProfile a L 2 4 17 14 0 0 1 1 0 1 1 0 :=
        ⟨ha0, ha1, ha2, ha3, hl1, hl2, hl3, hl4, hr1, hr2, hr3, hr4⟩
      exact Or.inr ⟨h39, hp⟩
  · have c1 : NongrowthCell (a 1) 0 (carry a 2) 0 (carry a (L-2)) 14 := by
      simpa only [hl1, hr1, h1] using
        actual_nongrowth_cell a L 1 ha (by omega) hc
    obtain ⟨ha1, hl2, hr2⟩ := fourteen_at_zero_zero c1
    have c2 : NongrowthCell (a 2) 0 (carry a 3) 0 (carry a (L-3)) 14 := by
      simpa only [hl2, hr2, h2] using
        actual_nongrowth_cell a L 2 ha (by omega) hc
    obtain ⟨ha2, hl3, hr3⟩ := fourteen_at_zero_zero c2
    have c3 : NongrowthCell (a 3) 0 (carry a 4) 0 (carry a (L-4)) 14 := by
      simpa only [hl3, hr3, h3] using
        actual_nongrowth_cell a L 3 ha (by omega) hc
    obtain ⟨ha3, hl4, hr4⟩ := fourteen_at_zero_zero c3
    have hp : PrefixCarryProfile a L 2 7 7 7 0 0 0 0 0 0 0 0 :=
      ⟨ha0, ha1, ha2, ha3, hl1, hl2, hl3, hl4, hr1, hr2, hr3, hr4⟩
    exact Or.inr ⟨h1, h2, h3, hp⟩


private theorem actual_growth_heads
    (a : Nat → Nat) (L : Nat) (ha : Admissible L a) (hL : 4 ≤ L)
    (hc : carry a L = 1) (h0 : nextColumns a L 0 = 4)
    (hh : OutputHeads (nextColumns a L)) :
    SecondPredecessorSupport a L (nextColumns a L) (L+1) := by
  have hb := carry_bounded a L ha.2.2.1
  have hl1 : carry a 1 = a 0/10 := rfl
  have hh0 : (a 0+carry a (L-1))/10 = 1 := by
    have h := (folded_carry_transition a L 0 (by omega) ha.2.2.2.1).2
    simpa only [Nat.sub_zero, hc] using h.symm
  have he0 : 4+10*carry a 1 = a 0+1 := by
    simpa only [h0] using next_column_overflow_outer a L ha.1 hc
  obtain ⟨ha0, hlo1⟩ := growth_outer_four (a 0) (carry a 1) (carry a (L-1))
    (ha.2.2.1 0 (by omega)) (hb (L-1) (Nat.sub_le _ _)) hl1 hh0 he0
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
  have hl2 : carry a 2 = (a 1+1)/10 := by
    change (a 1+carry a 1)/10 = (a 1+1)/10
    rw [hlo1]
  have hl3 : carry a 3 = (a 2+(a 1+1)/10)/10 := by
    change (a 2+carry a 2)/10 = (a 2+(a 1+1)/10)/10
    rw [hl2]
  have hd1 : extended a L (L-1) = (a 0+carry a (L-1))%10 := by
    simpa only [Nat.sub_zero] using
      folded_delay_update a L 0 (by omega) ha.2.2.2.1
  have hd2 : extended a L (L-2) = (a 1+carry a (L-2))%10 := by
    simpa only [ix1] using folded_delay_update a L 1 (by omega) ha.2.2.2.1
  have hd3 : extended a L (L-3) = (a 2+carry a (L-3))%10 := by
    simpa only [ix2] using folded_delay_update a L 2 (by omega) ha.2.2.2.1
  have he1 : (a 1+1)%10+(13+carry a (L-1))%10 = nextColumns a L 1 := by
    simpa only [hlo1, hd1, ha0] using
      (folded_emission_overflow a L 1 (by omega) hc).symm
  have he2 : (a 2+(a 1+1)/10)%10+(a 1+carry a (L-2))%10 =
      nextColumns a L 2 := by
    simpa only [hl2, hd2] using
      (folded_emission_overflow a L 2 (by omega) hc).symm
  have he3 : (a 3+(a 2+(a 1+1)/10)/10)%10+(a 2+carry a (L-3))%10 =
      nextColumns a L 3 := by
    simpa only [hl3, hd3] using
      (folded_emission_overflow a L 3 (by omega) hc).symm
  rcases hh with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨ha1, ha2, hr1, hr2, hr3, hlast⟩ :=
      growth_four_nine_fifteen (a 1) (a 2) (a 3)
        (carry a (L-1)) (carry a (L-2)) (carry a (L-3)) (carry a (L-4))
        (nextColumns a L 3)
        (ha.2.2.1 1 (by omega)) (ha.2.2.1 2 (by omega))
        (ha.2.2.1 3 (by omega))
        (hb (L-1) (Nat.sub_le _ _)) (hb (L-2) (Nat.sub_le _ _))
        (hb (L-3) (Nat.sub_le _ _)) (hb (L-4) (Nat.sub_le _ _))
        hh1 hh2 hh3 (he1.trans h1) (he2.trans h2) he3 h3
    have hlo2 : carry a 2 = 0 := by
      simpa only [ha1] using hl2
    have hlo3 : carry a 3 = 0 := by
      simpa only [ha1, ha2] using hl3
    unfold SecondPredecessorSupport
    apply Or.inr
    refine ⟨hc, rfl, h1, h2, ?_⟩
    rcases hlast with ⟨h34, ha3⟩ | ⟨h39, ha3, hr4⟩
    · have hlo4 : carry a 4 = 1 := by
        simpa only [ha3, hlo3] using
          (show carry a 4 = (a 3+carry a 3)/10 from rfl)
      have hp :
          PrefixCarryProfile a L 13 5 9 14 1 0 0 1 0 1 1 (carry a (L-4)) :=
        ⟨ha0, ha1, ha2, ha3, hlo1, hlo2, hlo3, hlo4, hr1, hr2, hr3, rfl⟩
      exact Or.inl ⟨h34, hp, hb (L-4) (Nat.sub_le _ _)⟩
    · have hlo4 : carry a 4 = 0 := by
        simpa only [ha3, hlo3] using
          (show carry a 4 = (a 3+carry a 3)/10 from rfl)
      have hp : PrefixCarryProfile a L 13 5 9 9 1 0 0 0 0 1 1 1 :=
        ⟨ha0, ha1, ha2, ha3, hlo1, hlo2, hlo3, hlo4, hr1, hr2, hr3, hr4⟩
      exact Or.inr ⟨h39, hp⟩
  · exact False.elim (growth_second_fourteen_impossible
      (a 1) (carry a (L-1)) (hb (L-1) (Nat.sub_le _ _)) (he1.trans h1))


/-- Two supplied physical edges with a nongrowth second edge ending in
9,9,10,9 retain the full first-entry record and one of five correlated
earlier profiles. The growth-fourth14 branch retains its last inward bit. -/
theorem nine_nine_ten_nine_two_predecessor_structure
    (a b : Nat → Nat) (L W : Nat)
    (ha : Admissible L a) (hL : 4 ≤ L)
    (hW : nextWidth a L = W)
    (hab : ∀ i, i < W → nextColumns a L i = b i)
    (hc : carry b W = 0)
    (h0 : nextColumns b W 0 = 9)
    (h1 : nextColumns b W 1 = 9)
    (h2 : nextColumns b W 2 = 10)
    (h3 : nextColumns b W 3 = 9) :
    Admissible W b ∧ NineNineTenNineNongrowthEntry b W ∧
      SecondPredecessorSupport a L b W := by
  have han := NormalizationBridge.admissible_next a L ha
  rw [hW] at han
  have hba := NormalizationBridge.admissible_congr W (nextColumns a L) b han hab
  have hLW : L ≤ W := by
    rw [←hW]
    unfold nextWidth
    split <;> omega
  have hW4 : 4 ≤ W := by omega
  have he := nine_nine_ten_nine_nongrowth_predecessor_entry
    b W hba hW4 hc h0 h1 h2 h3
  have hbh : OutputHeads b := by
    rcases he with ⟨_, _, _, _, _, _, _, hh⟩
    rcases hh with ⟨hb1, hb2, _, _, hlast⟩ | ⟨hb1, hb2, hb3, _, _, _⟩
    · rcases hlast with ⟨hb3, _⟩ | ⟨hb3, _⟩
      · exact Or.inl ⟨hb1, hb2, Or.inl hb3⟩
      · exact Or.inl ⟨hb1, hb2, Or.inr hb3⟩
    · exact Or.inr ⟨hb1, hb2, hb3⟩
  have e1 := hab 1 (by omega)
  have e2 := hab 2 (by omega)
  have e3 := hab 3 (by omega)
  have hh : OutputHeads (nextColumns a L) := by
    simpa only [OutputHeads, e1, e2, e3] using hbh
  have ha0 : nextColumns a L 0 = 4 :=
    (hab 0 (by omega)).trans he.2.1
  refine ⟨hba, he, ?_⟩
  by_cases hc0 : carry a L = 0
  · have hw : W = L := by
      simpa [nextWidth, hc0] using hW.symm
    have hs := actual_nongrowth_heads a L ha hL hc0 ha0 hh
    simpa only [SecondPredecessorSupport, hw, e1, e2, e3] using hs
  · have hc1 : carry a L = 1 := by
      have hbit := carry_bounded a L ha.2.2.1 L (Nat.le_refl L)
      omega
    have hw : W = L+1 := by
      simpa [nextWidth, hc1] using hW.symm
    have hs := actual_growth_heads a L ha hL hc1 ha0 hh
    simpa only [SecondPredecessorSupport, hw, e1, e2, e3] using hs

#print axioms nine_nine_ten_nine_two_predecessor_structure

end P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor
