import P196.Foundations.LychrelDigitSums

/-!
Four supplied physical predecessor edges cannot end in the prefix
10,10,18,0 or 10,10,18,9. All width changes and reflected carries remain
actual. This is a finite ancestry statement, with no orbit or first-hit claim.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private structure NongrowthCell (x l u h z y : Nat) : Prop where
  coefficient_bound : x ≤ 18
  low_bound : l ≤ 1
  next_low_bound : u ≤ 1
  high_bound : h ≤ 1
  next_high_bound : z ≤ 1
  low_equation : u = (x+l)/10
  high_equation : h = (x+z)/10
  emission : y = (x+l)%10 + (x+z)%10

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

private theorem zero_inlets
    {x u z y : Nat} (hc : NongrowthCell x 0 u 0 z y) :
    u = 0 ∧ y = 2*x+z := by
  rcases hc with ⟨hx, _, _, _, hz, hu, hh, he⟩
  omega

private theorem five_at_zero_one
    {x u z : Nat} (hc : NongrowthCell x 0 u 1 z 5) :
    x = 12 ∧ u = 1 ∧ z = 1 := by
  rcases hc with ⟨hx, _, huB, _, hz, hu, hh, he⟩
  omega

private theorem nine_at_one_one
    {x u z : Nat} (hc : NongrowthCell x 1 u 1 z 9) :
    x = 14 ∧ u = 1 ∧ z = 0 := by
  rcases hc with ⟨hx, _, huB, _, hz, hu, hh, he⟩
  omega

private theorem four_at_one_zero
    {x u z : Nat} (hc : NongrowthCell x 1 u 0 z 4) :
    x = 1 ∧ u = 0 ∧ z = 1 := by
  rcases hc with ⟨hx, _, huB, _, hz, hu, hh, he⟩
  omega

private theorem zero_at_one_zero_impossible
    {x u z : Nat} (hc : NongrowthCell x 1 u 0 z 0) : False := by
  rcases hc with ⟨hx, _, huB, _, hz, hu, hh, he⟩
  omega

private theorem growth_five_five_nine_delay
    (x y b c d : Nat)
    (hx : x ≤ 18) (hy : y ≤ 18)
    (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (hh1 : b = (x+c)/10) (hh2 : c = (y+d)/10)
    (he1 : (x+1)%10 + (14+b)%10 = 5)
    (he2 : (y+(x+1)/10)%10 + (x+c)%10 = 9) :
    8 ≤ (y+d)%10 := by
  have hbits : b = 0 ∨ b = 1 := by
    clear hx hy hc hd hh1 hh2 he1 he2
    omega
  rcases hbits with hb0 | hb1
  · subst hb0
    have hx0 : x = 0 := by
      clear hy hd hh2 he2
      omega
    subst x
    simp only [Nat.zero_add] at he2
    change y%10 + c%10 = 9 at he2
    clear hx hb hh1 he1
    have hycases : y = 9 ∨ y = 18 := by
      have hcbits : c = 0 ∨ c = 1 := by
        clear hy hd hh2 he2
        omega
      rcases hcbits with hc0 | hc1
      · subst hc0
        change y%10 = 9 at he2
        exact Or.inl (by omega)
      · subst hc1
        change y%10 + 1 = 9 at he2
        have hylower : 9 ≤ y := by
          clear hy hc he2
          omega
        exact Or.inr (by omega)
    rcases hycases with hy9 | hy18
    · subst y
      omega
    · subst y
      omega
  · subst hb1
    have hx9 : x = 9 := by
      clear hy hd hh2 he2
      omega
    subst x
    change (y+1)%10 + (9+c)%10 = 9 at he2
    clear hx hb he1
    have hc1 : c = 1 := by
      clear hy hd hh2 he2
      omega
    subst hc1
    change (y+1)%10 = 9 at he2
    clear hc hh1
    have hy18 : y = 18 := by omega
    subst y
    omega


private theorem growth_one_six_seven_delay
    (x y b c d : Nat)
    (hx : x ≤ 18) (hy : y ≤ 18)
    (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (hh1 : b = (x+c)/10) (hh2 : c = (y+d)/10)
    (he1 : (x+1)%10 + (10+b)%10 = 6)
    (he2 : (y+(x+1)/10)%10 + (x+c)%10 = 7) :
    0 < (y+d)%10 := by
  have hbits : b = 0 ∨ b = 1 := by
    clear hx hy hc hd hh1 hh2 he1 he2
    omega
  rcases hbits with hb0 | hb1
  · subst hb0
    have hx5 : x = 5 := by
      clear hy hd hh2 he2
      omega
    subst x
    change y%10 + (5+c)%10 = 7 at he2
    clear hx hb hh1 he1
    have hycases : y = 2 ∨ y = 11 := by
      have hcbits : c = 0 ∨ c = 1 := by
        clear hy hd hh2 he2
        omega
      rcases hcbits with hc0 | hc1
      · subst hc0
        change y%10 + 5 = 7 at he2
        have hyupper : y ≤ 9 := by
          clear hy hc he2
          omega
        exact Or.inl (by omega)
      · subst hc1
        change y%10 + 6 = 7 at he2
        have hylower : 9 ≤ y := by
          clear hy hc he2
          omega
        exact Or.inr (by omega)
    rcases hycases with hy2 | hy11
    · subst y
      omega
    · subst y
      omega
  · subst hb1
    have hx14 : x = 14 := by
      clear hy hd hh2 he2
      omega
    subst x
    change (y+1)%10 + (14+c)%10 = 7 at he2
    clear hx hb hh1 he1
    have hycases : y = 2 ∨ y = 11 := by
      have hcbits : c = 0 ∨ c = 1 := by
        clear hy hd hh2 he2
        omega
      rcases hcbits with hc0 | hc1
      · subst hc0
        change (y+1)%10 + 4 = 7 at he2
        have hyupper : y ≤ 9 := by
          clear hy hc he2
          omega
        exact Or.inl (by omega)
      · subst hc1
        change (y+1)%10 + 5 = 7 at he2
        have hylower : 9 ≤ y := by
          clear hy hc he2
          omega
        exact Or.inr (by omega)
    rcases hycases with hy2 | hy11
    · subst y
      omega
    · subst y
      omega


private theorem growth_small_outer
    (x b r : Nat) (hx : x ≤ 18) (hb : b ≤ 1)
    (hh : (x+b)/10 = 1) (hr : r ≤ 9)
    (he : x%10+1 = r) : x = r+9 ∧ x/10 = 1 := by
  omega

private theorem growth_ten_ten_scalar_impossible
    (x y b : Nat) (hx : x ≤ 18) (hb : b ≤ 1)
    (hh : (x+b)/10 = 1)
    (he0 : x%10+1 = 10)
    (he1 : (y+x/10)%10 + (x+b)%10 = 10) : False := by
  have hx9 : x = 9 := by
    clear hb hh he1
    omega
  subst x
  have hb1 : b = 1 := by
    clear he0 he1
    omega
  subst b
  change y%10 = 10 at he1
  have hm : y%10 < 10 := Nat.mod_lt y (by decide)
  omega

private theorem growth_two_twelve_scalar_impossible
    (x y b : Nat) (hx : x ≤ 18) (hb : b ≤ 1)
    (hh : (x+b)/10 = 1)
    (he0 : x%10+1 = 2)
    (he1 : (y+x/10)%10 + (x+b)%10 = 12) : False := by
  have houter := growth_small_outer x b 2 hx hb hh (by decide) he0
  have hx11 : x = 11 := houter.1
  subst x
  change (y+1)%10 + (11+b)%10 = 12 at he1
  clear hx hh he0 houter
  have hm : (y+1)%10 < 10 := Nat.mod_lt (y+1) (by decide)
  omega

private theorem growth_large_delay_contradiction
    (x y z : Nat) (hy : 8 ≤ y) (he : z = x+y)
    (hz : z ≤ 4) : False := by
  omega

private theorem growth_positive_delay_contradiction
    (x y z : Nat) (hy : 0 < y) (he : z = x+y)
    (hz : z = 0) : False := by
  omega

private def ForbiddenGrowthPrefix (y0 y1 y2 y3 : Nat) : Prop :=
  (y0 = 10 ∧ y1 = 10) ∨
  (y0 = 5 ∧ y1 = 5 ∧ y2 = 9 ∧ y3 ≤ 4) ∨
  (y0 = 2 ∧ y1 = 12) ∨
  (y0 = 1 ∧ y1 = 6 ∧ y2 = 7 ∧ y3 = 0)

private theorem growing_prefix_impossible
    (a : Nat → Nat) (L : Nat)
    (ha : Admissible L a) (hL : 4 ≤ L)
    (hc : carry a L = 1)
    (hbad : ForbiddenGrowthPrefix
      (nextColumns a L 0) (nextColumns a L 1)
      (nextColumns a L 2) (nextColumns a L 3)) : False := by
  have hindices : 0 < L ∧ 1 < L ∧ 2 < L ∧ 3 < L := by
    clear ha hc hbad
    omega
  rcases hindices with ⟨hi0, hi1, hi2, hi3⟩
  have hsubs : L-1-1 = L-2 ∧ L-1-2 = L-3 := by
    clear ha hc hbad
    omega
  rcases hsubs with ⟨hr1, hr2⟩
  have hbound := carry_bounded a L ha.2.2.1
  have hx0 := ha.2.2.1 0 hi0
  have hx1 := ha.2.2.1 1 hi1
  have hx2 := ha.2.2.1 2 hi2
  have hb := hbound (L-1) (Nat.sub_le L 1)
  have hd := hbound (L-2) (Nat.sub_le L 2)
  have hf := hbound (L-3) (Nat.sub_le L 3)
  have hz : carry a 0 = 0 := rfl
  have hl1 : carry a 1 = a 0 / 10 := rfl
  have hl2 : carry a 2 = (a 1 + carry a 1)/10 := rfl
  have hh0 : (a 0 + carry a (L-1))/10 = 1 := by
    have h := (folded_carry_transition a L 0 hi0 ha.2.2.2.1).2
    simpa only [Nat.sub_zero, hc] using h.symm
  have hh1 : carry a (L-1) = (a 1 + carry a (L-2))/10 := by
    simpa only [hr1] using
      (folded_carry_transition a L 1 hi1 ha.2.2.2.1).2
  have hh2 : carry a (L-2) = (a 2 + carry a (L-3))/10 := by
    simpa only [hr2] using
      (folded_carry_transition a L 2 hi2 ha.2.2.2.1).2
  have htop : extended a L L = 1 := by
    simp only [extended, Nat.lt_irrefl, if_false, hc]
  have hd1 : extended a L (L-1) = (a 0 + carry a (L-1))%10 := by
    simpa only [Nat.sub_zero] using
      folded_delay_update a L 0 hi0 ha.2.2.2.1
  have hd2 : extended a L (L-2) = (a 1 + carry a (L-2))%10 := by
    simpa only [hr1] using
      folded_delay_update a L 1 hi1 ha.2.2.2.1
  have hd3 : extended a L (L-3) = (a 2 + carry a (L-3))%10 := by
    simpa only [hr2] using
      folded_delay_update a L 2 hi2 ha.2.2.2.1
  have he0 : nextColumns a L 0 = a 0 % 10 + 1 := by
    simpa only [Nat.sub_zero, hz, Nat.add_zero, htop] using
      folded_emission_overflow a L 0 hi0 hc
  have he1 : nextColumns a L 1 =
      (a 1 + carry a 1)%10 + (a 0 + carry a (L-1))%10 := by
    simpa only [hd1] using folded_emission_overflow a L 1 hi1 hc
  have he2 : nextColumns a L 2 =
      (a 2 + carry a 2)%10 + (a 1 + carry a (L-2))%10 := by
    simpa only [hd2] using folded_emission_overflow a L 2 hi2 hc
  have he3 : nextColumns a L 3 =
      (a 3 + carry a 3)%10 + (a 2 + carry a (L-3))%10 := by
    simpa only [hd3] using folded_emission_overflow a L 3 hi3 hc
  rcases hbad with hten | hfive | htwo | hone
  · rcases hten with ⟨h0, h1⟩
    exact growth_ten_ten_scalar_impossible (a 0) (a 1) (carry a (L-1))
      hx0 hb hh0 (by simpa only [h0] using he0.symm)
      (by simpa only [hl1, h1] using he1.symm)
  · rcases hfive with ⟨h0, h1, h2, h3⟩
    have houter := growth_small_outer (a 0) (carry a (L-1)) 5 hx0 hb hh0
      (by decide) (by simpa only [h0] using he0.symm)
    have hx14 : a 0 = 14 := houter.1
    have hl : carry a 1 = 1 := hl1.trans houter.2
    have hfirst : (a 1+1)%10 + (14+carry a (L-1))%10 = 5 := by
      simpa only [hx14, hl, h1] using he1.symm
    have hsecond :
        (a 2+(a 1+1)/10)%10 + (a 1+carry a (L-2))%10 = 9 := by
      simpa only [hl2, hl, h2] using he2.symm
    have hdelay := growth_five_five_nine_delay (a 1) (a 2)
      (carry a (L-1)) (carry a (L-2)) (carry a (L-3))
      hx1 hx2 hb hd hf hh1 hh2 hfirst hsecond
    exact growth_large_delay_contradiction
      ((a 3 + carry a 3)%10) ((a 2 + carry a (L-3))%10)
      (nextColumns a L 3) hdelay he3 h3
  · rcases htwo with ⟨h0, h1⟩
    exact growth_two_twelve_scalar_impossible (a 0) (a 1) (carry a (L-1))
      hx0 hb hh0 (by simpa only [h0] using he0.symm)
      (by simpa only [hl1, h1] using he1.symm)
  · rcases hone with ⟨h0, h1, h2, h3⟩
    have houter := growth_small_outer (a 0) (carry a (L-1)) 1 hx0 hb hh0
      (by decide) (by simpa only [h0] using he0.symm)
    have hx10 : a 0 = 10 := houter.1
    have hl : carry a 1 = 1 := hl1.trans houter.2
    have hfirst : (a 1+1)%10 + (10+carry a (L-1))%10 = 6 := by
      simpa only [hx10, hl, h1] using he1.symm
    have hsecond :
        (a 2+(a 1+1)/10)%10 + (a 1+carry a (L-2))%10 = 7 := by
      simpa only [hl2, hl, h2] using he2.symm
    have hdelay := growth_one_six_seven_delay (a 1) (a 2)
      (carry a (L-1)) (carry a (L-2)) (carry a (L-3))
      hx1 hx2 hb hd hf hh1 hh2 hfirst hsecond
    exact growth_positive_delay_contradiction
      ((a 3 + carry a 3)%10) ((a 2 + carry a (L-3))%10)
      (nextColumns a L 3) hdelay he3 h3


private theorem nongrowth_from_forbidden_growth
    (a : Nat → Nat) (L : Nat)
    (ha : Admissible L a) (hL : 4 ≤ L)
    (hbad : ForbiddenGrowthPrefix
      (nextColumns a L 0) (nextColumns a L 1)
      (nextColumns a L 2) (nextColumns a L 3)) :
    carry a L = 0 := by
  have hb := carry_bounded a L ha.2.2.1 L (Nat.le_refl L)
  by_cases hc : carry a L = 0
  · exact hc
  · have hc1 : carry a L = 1 := by omega
    exact False.elim (growing_prefix_impossible a L ha hL hc1 hbad)

private theorem predecessor_of_ten_ten_eighteen
    (a : Nat → Nat) (L : Nat)
    (ha : Admissible L a) (hL : 4 ≤ L)
    (h0 : nextColumns a L 0 = 10)
    (h1 : nextColumns a L 1 = 10)
    (h2 : nextColumns a L 2 = 18)
    (h3 : nextColumns a L 3 = 0 ∨ nextColumns a L 3 = 9) :
    carry a L = 0 ∧ a 0 = 5 ∧ a 1 = 5 ∧ a 2 = 9 ∧
      (a 3 = 0 ∨ a 3 = 4) := by
  have hc := nongrowth_from_forbidden_growth a L ha hL (Or.inl ⟨h0, h1⟩)
  have hz : carry a 0 = 0 := rfl
  have c0 : NongrowthCell (a 0) 0 (carry a 1) 0 (carry a (L-1)) 10 := by
    simpa only [Nat.sub_zero, hz, hc, h0] using
      actual_nongrowth_cell a L 0 ha (by omega) hc
  have z0 := zero_inlets c0
  have b0 := c0.next_high_bound
  have v0 : a 0 = 5 ∧ carry a 1 = 0 ∧ carry a (L-1) = 0 := by omega
  rcases v0 with ⟨ha0, hl1, hh1⟩
  have c1 : NongrowthCell (a 1) 0 (carry a 2) 0 (carry a (L-2)) 10 := by
    simpa only [hl1, hh1, h1] using
      actual_nongrowth_cell a L 1 ha (by omega) hc
  have z1 := zero_inlets c1
  have b1 := c1.next_high_bound
  have v1 : a 1 = 5 ∧ carry a 2 = 0 ∧ carry a (L-2) = 0 := by omega
  rcases v1 with ⟨ha1, hl2, hh2⟩
  have c2 : NongrowthCell (a 2) 0 (carry a 3) 0 (carry a (L-3)) 18 := by
    simpa only [hl2, hh2, h2] using
      actual_nongrowth_cell a L 2 ha (by omega) hc
  have z2 := zero_inlets c2
  have b2 := c2.next_high_bound
  have v2 : a 2 = 9 ∧ carry a 3 = 0 ∧ carry a (L-3) = 0 := by omega
  rcases v2 with ⟨ha2, hl3, hh3⟩
  have c3 : NongrowthCell (a 3) 0 (carry a 4) 0 (carry a (L-4))
      (nextColumns a L 3) := by
    simpa only [hl3, hh3] using
      actual_nongrowth_cell a L 3 ha (by omega) hc
  have z3 := zero_inlets c3
  have b3 := c3.next_high_bound
  have ha3 : a 3 = 0 ∨ a 3 = 4 := by
    rcases h3 with h30 | h39
    · omega
    · omega
  exact ⟨hc, ha0, ha1, ha2, ha3⟩

private theorem predecessor_of_five_five_nine
    (a : Nat → Nat) (L : Nat)
    (ha : Admissible L a) (hL : 4 ≤ L)
    (h0 : nextColumns a L 0 = 5)
    (h1 : nextColumns a L 1 = 5)
    (h2 : nextColumns a L 2 = 9)
    (h3 : nextColumns a L 3 = 0 ∨ nextColumns a L 3 = 4) :
    carry a L = 0 ∧ a 0 = 2 ∧ a 1 = 12 ∧ a 2 = 14 ∧ a 3 = 1 := by
  have hsmall : nextColumns a L 3 ≤ 4 := by omega
  have hc := nongrowth_from_forbidden_growth a L ha hL
    (Or.inr (Or.inl ⟨h0, h1, h2, hsmall⟩))
  have hz : carry a 0 = 0 := rfl
  have c0 : NongrowthCell (a 0) 0 (carry a 1) 0 (carry a (L-1)) 5 := by
    simpa only [Nat.sub_zero, hz, hc, h0] using
      actual_nongrowth_cell a L 0 ha (by omega) hc
  have z0 := zero_inlets c0
  have b0 := c0.next_high_bound
  have v0 : a 0 = 2 ∧ carry a 1 = 0 ∧ carry a (L-1) = 1 := by omega
  rcases v0 with ⟨ha0, hl1, hh1⟩
  have c1 : NongrowthCell (a 1) 0 (carry a 2) 1 (carry a (L-2)) 5 := by
    simpa only [hl1, hh1, h1] using
      actual_nongrowth_cell a L 1 ha (by omega) hc
  rcases five_at_zero_one c1 with ⟨ha1, hl2, hh2⟩
  have c2 : NongrowthCell (a 2) 1 (carry a 3) 1 (carry a (L-3)) 9 := by
    simpa only [hl2, hh2, h2] using
      actual_nongrowth_cell a L 2 ha (by omega) hc
  rcases nine_at_one_one c2 with ⟨ha2, hl3, hh3⟩
  have c3 : NongrowthCell (a 3) 1 (carry a 4) 0 (carry a (L-4))
      (nextColumns a L 3) := by
    simpa only [hl3, hh3] using
      actual_nongrowth_cell a L 3 ha (by omega) hc
  rcases h3 with h30 | h34
  · have c30 : NongrowthCell (a 3) 1 (carry a 4) 0 (carry a (L-4)) 0 := by
      simpa only [h30] using c3
    exact False.elim (zero_at_one_zero_impossible c30)
  · have c34 : NongrowthCell (a 3) 1 (carry a 4) 0 (carry a (L-4)) 4 := by
      simpa only [h34] using c3
    have ha3 := (four_at_one_zero c34).1
    exact ⟨hc, ha0, ha1, ha2, ha3⟩

private theorem predecessor_of_two_twelve_fourteen_one
    (a : Nat → Nat) (L : Nat)
    (ha : Admissible L a) (hL : 4 ≤ L)
    (h0 : nextColumns a L 0 = 2)
    (h1 : nextColumns a L 1 = 12)
    (h2 : nextColumns a L 2 = 14)
    (h3 : nextColumns a L 3 = 1) :
    carry a L = 0 ∧ a 0 = 1 ∧ a 1 = 6 ∧ a 2 = 7 ∧ a 3 = 0 := by
  have hc := nongrowth_from_forbidden_growth a L ha hL
    (Or.inr (Or.inr (Or.inl ⟨h0, h1⟩)))
  have hz : carry a 0 = 0 := rfl
  have c0 : NongrowthCell (a 0) 0 (carry a 1) 0 (carry a (L-1)) 2 := by
    simpa only [Nat.sub_zero, hz, hc, h0] using
      actual_nongrowth_cell a L 0 ha (by omega) hc
  have z0 := zero_inlets c0
  have b0 := c0.next_high_bound
  have v0 : a 0 = 1 ∧ carry a 1 = 0 ∧ carry a (L-1) = 0 := by omega
  rcases v0 with ⟨ha0, hl1, hh1⟩
  have c1 : NongrowthCell (a 1) 0 (carry a 2) 0 (carry a (L-2)) 12 := by
    simpa only [hl1, hh1, h1] using
      actual_nongrowth_cell a L 1 ha (by omega) hc
  have z1 := zero_inlets c1
  have b1 := c1.next_high_bound
  have v1 : a 1 = 6 ∧ carry a 2 = 0 ∧ carry a (L-2) = 0 := by omega
  rcases v1 with ⟨ha1, hl2, hh2⟩
  have c2 : NongrowthCell (a 2) 0 (carry a 3) 0 (carry a (L-3)) 14 := by
    simpa only [hl2, hh2, h2] using
      actual_nongrowth_cell a L 2 ha (by omega) hc
  have z2 := zero_inlets c2
  have b2 := c2.next_high_bound
  have v2 : a 2 = 7 ∧ carry a 3 = 0 ∧ carry a (L-3) = 0 := by omega
  rcases v2 with ⟨ha2, hl3, hh3⟩
  have c3 : NongrowthCell (a 3) 0 (carry a 4) 0 (carry a (L-4)) 1 := by
    simpa only [hl3, hh3, h3] using
      actual_nongrowth_cell a L 3 ha (by omega) hc
  have z3 := zero_inlets c3
  have b3 := c3.next_high_bound
  have ha3 : a 3 = 0 := by omega
  exact ⟨hc, ha0, ha1, ha2, ha3⟩

private theorem one_six_seven_zero_has_no_predecessor
    (a : Nat → Nat) (L : Nat)
    (ha : Admissible L a) (hL : 4 ≤ L)
    (h0 : nextColumns a L 0 = 1)
    (h1 : nextColumns a L 1 = 6)
    (h2 : nextColumns a L 2 = 7)
    (h3 : nextColumns a L 3 = 0) : False := by
  have hc := nongrowth_from_forbidden_growth a L ha hL
    (Or.inr (Or.inr (Or.inr ⟨h0, h1, h2, h3⟩)))
  have hz : carry a 0 = 0 := rfl
  have c0 : NongrowthCell (a 0) 0 (carry a 1) 0 (carry a (L-1)) 1 := by
    simpa only [Nat.sub_zero, hz, hc, h0] using
      actual_nongrowth_cell a L 0 ha (by omega) hc
  have z0 := zero_inlets c0
  have b0 := c0.next_high_bound
  have hp := ha.2.1
  omega

private theorem width_never_decreases (a : Nat → Nat) (L : Nat) :
    L ≤ nextWidth a L := by
  unfold nextWidth
  split <;> omega

private theorem supplied_successor_admissible
    (a b : Nat → Nat) (A B : Nat) (ha : Admissible A a)
    (hw : B = nextWidth a A)
    (he : ∀ i, i < B → nextColumns a A i = b i) :
    Admissible B b := by
  have hn : Admissible B (nextColumns a A) := by
    simpa only [← hw] using NormalizationBridge.admissible_next a A ha
  exact NormalizationBridge.admissible_congr B (nextColumns a A) b hn he

/-- Four supplied actual predecessor edges cannot end in the complete
four-column prefix10,10,18,0 or10,10,18,9. No incoming clock is assumed. -/
theorem ten_ten_eighteen_zero_or_nine_has_no_four_predecessors
    (a0 a1 a2 a3 a4 : Nat → Nat) (L0 L1 L2 L3 L4 : Nat)
    (ha0 : Admissible L0 a0) (hL0 : 4 ≤ L0)
    (h01 : L1 = nextWidth a0 L0 ∧
      ∀ i, i < L1 → nextColumns a0 L0 i = a1 i)
    (h12 : L2 = nextWidth a1 L1 ∧
      ∀ i, i < L2 → nextColumns a1 L1 i = a2 i)
    (h23 : L3 = nextWidth a2 L2 ∧
      ∀ i, i < L3 → nextColumns a2 L2 i = a3 i)
    (h34 : L4 = nextWidth a3 L3 ∧
      ∀ i, i < L4 → nextColumns a3 L3 i = a4 i)
    (h0 : a4 0 = 10) (h1 : a4 1 = 10) (h2 : a4 2 = 18)
    (h3 : a4 3 = 0 ∨ a4 3 = 9) : False := by
  have hL1 : 4 ≤ L1 := by
    have h := width_never_decreases a0 L0
    have hw := h01.1
    omega
  have hL2 : 4 ≤ L2 := by
    have h := width_never_decreases a1 L1
    have hw := h12.1
    omega
  have hL3 : 4 ≤ L3 := by
    have h := width_never_decreases a2 L2
    have hw := h23.1
    omega
  have hL4 : 4 ≤ L4 := by
    have h := width_never_decreases a3 L3
    have hw := h34.1
    omega
  have ha1 := supplied_successor_admissible a0 a1 L0 L1 ha0 h01.1 h01.2
  have ha2 := supplied_successor_admissible a1 a2 L1 L2 ha1 h12.1 h12.2
  have ha3 := supplied_successor_admissible a2 a3 L2 L3 ha2 h23.1 h23.2
  have hlast : nextColumns a3 L3 3 = 0 ∨ nextColumns a3 L3 3 = 9 := by
    rcases h3 with hz | hn
    · exact Or.inl ((h34.2 3 (by omega)).trans hz)
    · exact Or.inr ((h34.2 3 (by omega)).trans hn)
  obtain ⟨_, h30, h31, h32, h33⟩ :=
    predecessor_of_ten_ten_eighteen a3 L3 ha3 hL3
      ((h34.2 0 (by omega)).trans h0)
      ((h34.2 1 (by omega)).trans h1)
      ((h34.2 2 (by omega)).trans h2) hlast
  have hnext : nextColumns a2 L2 3 = 0 ∨ nextColumns a2 L2 3 = 4 := by
    rcases h33 with hz | hf
    · exact Or.inl ((h23.2 3 (by omega)).trans hz)
    · exact Or.inr ((h23.2 3 (by omega)).trans hf)
  obtain ⟨_, h20, h21, h22, h23last⟩ :=
    predecessor_of_five_five_nine a2 L2 ha2 hL2
      ((h23.2 0 (by omega)).trans h30)
      ((h23.2 1 (by omega)).trans h31)
      ((h23.2 2 (by omega)).trans h32) hnext
  obtain ⟨_, h10, h11, h12last, h13⟩ :=
    predecessor_of_two_twelve_fourteen_one a1 L1 ha1 hL1
      ((h12.2 0 (by omega)).trans h20)
      ((h12.2 1 (by omega)).trans h21)
      ((h12.2 2 (by omega)).trans h22)
      ((h12.2 3 (by omega)).trans h23last)
  exact one_six_seven_zero_has_no_predecessor a0 L0 ha0 hL0
    ((h01.2 0 (by omega)).trans h10)
    ((h01.2 1 (by omega)).trans h11)
    ((h01.2 2 (by omega)).trans h12last)
    ((h01.2 3 (by omega)).trans h13)

#print axioms ten_ten_eighteen_zero_or_nine_has_no_four_predecessors

end P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion
