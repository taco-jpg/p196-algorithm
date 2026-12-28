import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal
import P196.Direct196Overflow.ZeroGapASecondActual

/-!
Necessary SAME-row incoming profile for actual canonical [3,10,14+2*a].
The accepted outer-one tail theorem excludes the nongrowing [1,15] arm.
All growing witnesses, carry cuts and small-width corners remain explicit.
Eight accepted helper declarations are literal copies. Native pending.
-/

namespace P196.Actual196NongrowthAdjacency.ThreeTenFourteenAffineIncomingProfile

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedVariables true

private def NgCell (x lo hi y a b : Nat) : Prop :=
  x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧
  a = (x + lo) / 10 ∧ hi = (x + b) / 10 ∧
  y + 10 * (a + hi) = 2 * x + lo + b

private theorem ng_cell
    (p : Nat → Nat) (L i lo hi y : Nat)
    (ha : Admissible L p) (hfit : i < L) (hng : carry p L = 0)
    (hl : carry p i = lo) (hh : carry p (L-i) = hi)
    (hy : nextColumns p L i = y) :
    NgCell (p i) lo hi y (carry p (i+1)) (carry p (L-(i+1))) := by
  have hind : L-1-i = L-(i+1) := by omega
  have ht := folded_carry_transition p L i hfit ha.2.2.2.1
  have he := next_column_no_overflow p L i hfit ha.2.2.2.1 hng
  refine ⟨ha.2.2.1 i hfit,
    carry_bounded p L ha.2.2.1 (i+1) (by omega),
    carry_bounded p L ha.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1)), ?_, ?_, ?_⟩
  · simpa only [hl] using ht.1
  · simpa only [hind, hh] using ht.2
  · simpa only [hind, hl, hh, hy] using he

private def GrowingHead (x a b y : Nat) : Prop :=
  x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧
  y + 10*a = x+1 ∧ 1 = (x+b)/10

private theorem growing_head
    (p : Nat → Nat) (L y : Nat) (ha : Admissible L p)
    (hg : carry p L = 1) (hy : nextColumns p L 0 = y) :
    GrowingHead (p 0) (carry p 1) (carry p (L-1)) y := by
  have ht := (folded_carry_transition p L 0 ha.1 ha.2.2.2.1).2
  have he := next_column_overflow_outer p L ha.1 hg
  refine ⟨ha.2.2.1 0 ha.1,
    carry_bounded p L ha.2.2.1 1 ha.1,
    carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1), ?_, ?_⟩
  · simpa only [hy] using he
  · simpa only [Nat.sub_zero, hg] using ht

private theorem growing_emission
    (p : Nat → Nat) (L i : Nat) (ha : Admissible L p)
    (hi : 0 < i) (hfit : i < L) (hg : carry p L = 1) :
    nextColumns p L i =
      (p i + carry p i)%10 + (p (i-1) + carry p (L-i))%10 := by
  have hprev : i-1 < L := by omega
  have hdelay := folded_delay_update p L (i-1) hprev ha.2.2.2.1
  have hi1 : i-1+1 = i := by omega
  have hi2 : L-1-(i-1) = L-i := by omega
  rw [hi1, hi2] at hdelay
  have he := folded_emission_overflow p L i hfit hg
  rw [hdelay] at he
  exact he

private theorem high_transition
    (p : Nat → Nat) (L i : Nat) (ha : Admissible L p) (hfit : i < L) :
    carry p (L-i) = (p i + carry p (L-(i+1)))/10 := by
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using (folded_carry_transition p L i hfit ha.2.2.2.1).2

private theorem growing_head_small
    (x a b y : Nat) (hy0 : 1 ≤ y) (hy9 : y ≤ 9)
    (h : GrowingHead x a b y) :
    x = y+9 ∧ a = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega

private theorem ng_zero_zero
    (x y a b : Nat) (hn : NgCell x 0 0 y a b) :
    x = y/2 ∧ a = 0 ∧ b = y%2 := by
  rcases hn with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_zero_one_ten
    (x l h : Nat) (hn : NgCell x 0 1 10 l h) :
    x = 15 ∧ l = 1 ∧ h = 0 := by
  rcases hn with ⟨_hx, _hl, _hh, _hlo, _hhi, _he⟩
  refine ⟨?_, ?_, ?_⟩ <;> omega

private theorem growing_three_ten_second
    (x l h t : Nat)
    (_hx : x ≤ 18) (_hl : l ≤ 1) (hh : h ≤ 1) (_ht : t ≤ 1)
    (_hlo : l = (x+1)/10) (_hback : h = (x+t)/10)
    (_hout : (x+1)%10+(12+h)%10 = 10) :
    x = 7+9*h ∧ l = h := by
  have hres : (12+h)%10 = 2+h := by omega
  rw [hres] at _hout
  exact ⟨by omega, by omega⟩

private theorem growing_three_ten_even_third
    (x l u v t a : Nat)
    (_hx : x ≤ 18) (_hl : l ≤ 1) (hu : u ≤ 1)
    (hv : v ≤ 1) (_ht : t ≤ 1) (_ha : a ≤ 1)
    (_hlo : l = (x+u)/10) (_hback : v = (x+t)/10)
    (_hout : (x+u)%10+(7+9*u+v)%10 = 14+2*a) :
    x = 7+2*a+9*v ∧ l = v ∧ a+u ≤ v+1 ∧
      (a = 1 → v = 0 → t = 0) := by
  have hucase : u = 0 ∨ u = 1 := by omega
  rcases hucase with hu0 | hu1
  · subst u
    have hres : (7+v)%10 = 7+v := by omega
    simp only [Nat.mul_zero, Nat.add_zero, hres] at _hout
    refine ⟨?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · intro ha1 hv0
      omega
  · subst u
    have hres : (16+v)%10 = 6+v := by omega
    simp only [Nat.mul_one, Nat.reduceAdd, hres] at _hout
    refine ⟨?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · intro ha1 hv0
      omega

theorem actual196_three_ten_fourteen_affine_incoming_profile
    (k W a : Nat) (d : Nat → Nat)
    (ha : a ≤ 1)
    (hcanon : Canonical (orbit 196 k) d W)
    (h0 : columnSum d W 0 = 3)
    (h1 : columnSum d W 1 = 10)
    (h2 : columnSum d W 2 = 14+2*a) :
    5 ≤ W ∧ 3 ≤ k ∧
    ∃ (r : Nat → Nat) (L u v t : Nat),
      4 ≤ L ∧ L+1 = W ∧
      Canonical (orbit 196 (k-1)) r L ∧
      Admissible L (columnSum r L) ∧
      nextWidth (columnSum r L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum r L) L i = columnSum d W i) ∧
      carry (columnSum r L) L = 1 ∧
      u ≤ 1 ∧ v ≤ 1 ∧ t ≤ 1 ∧
      [columnSum r L 0,columnSum r L 1,columnSum r L 2] =
        [12,7+9*u,7+2*a+9*v] ∧
      [carry (columnSum r L) 0,carry (columnSum r L) 1,
       carry (columnSum r L) 2,carry (columnSum r L) 3] = [0,1,u,v] ∧
      [carry (columnSum r L) L,carry (columnSum r L) (L-1),
       carry (columnSum r L) (L-2),carry (columnSum r L) (L-3)] = [1,u,v,t] ∧
      a+u ≤ v+1 ∧
      (a = 1 → v = 0 → t = 0) ∧
      (L = 4 → a = 0 ∧ u = v ∧ t = 1) ∧
      (L = 5 → v = 1 ∧ t = u) ∧
      (L = 6 → t = v) := by
  obtain ⟨e, V, hcanE, hlo, hhi⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds k
  have hVW : V = W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 k) e V hcanE).symm.trans
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 k) d W hcanon)
  have hloW : k + 11 ≤ 4 * W := by
    simpa only [hVW] using hlo
  have hhiW : 2 * W ≤ k + 7 := by
    simpa only [hVW] using hhi
  have hW3 : 3 ≤ W := by omega
  have hW5 : 5 ≤ W := by
    by_cases hw3 : W = 3
    · have hs := columnSum_symmetric d W 0 (by omega)
      have hs02 : columnSum d W 0 = columnSum d W 2 := by
        simpa only [hw3] using hs
      omega
    by_cases hw4 : W = 4
    · have hs := columnSum_symmetric d W 1 (by omega)
      have hs12 : columnSum d W 1 = columnSum d W 2 := by
        simpa only [hw4] using hs
      omega
    omega
  have hk3 : 3 ≤ k := by omega
  have hk : 0 < k := by omega
  obtain ⟨r, L, hcanR, hwidth, hcolumns⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns
      k W d hk hcanon
  let p : Nat → Nat := columnSum r L
  have hp : Admissible L p :=
    NormalizationBridge.canonical_admissible
      (orbit 196 (k-1)) r L hcanR
  have hwidthP : nextWidth p L = W := hwidth
  have hstep : nextWidth p L ≤ L+1 := by
    unfold nextWidth
    split <;> omega
  have hL : 4 ≤ L := by omega
  have he0 : nextColumns p L 0 = 3 :=
    (hcolumns 0 (by omega)).trans h0
  have he1 : nextColumns p L 1 = 10 :=
    (hcolumns 1 (by omega)).trans h1
  have he2 : nextColumns p L 2 = 14+2*a :=
    (hcolumns 2 (by omega)).trans h2
  have hcarry : carry p L ≤ 1 :=
    carry_bounded p L hp.2.2.1 L (Nat.le_refl L)
  have hg : carry p L = 1 := by
    apply Decidable.byContradiction
    intro hnot
    have hng : carry p L = 0 := by omega
    have hn0 : p 0 = 1 ∧ carry p 1 = 0 ∧ carry p (L-1) = 1 :=
      ng_zero_zero (p 0) 3 (carry p 1) (carry p (L-1))
        (ng_cell p L 0 0 0 3 hp (by omega) hng rfl
          (by simpa only [Nat.sub_zero] using hng) he0)
    have hn1 : p 1 = 15 ∧ carry p 2 = 1 ∧ carry p (L-2) = 0 :=
      ng_zero_one_ten (p 1) (carry p 2) (carry p (L-2))
        (ng_cell p L 1 0 1 10 hp (by omega) hng hn0.2.1 hn0.2.2 he1)
    have hglobal :=
      P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
        (k-1) r L hcanR hn0.1
    have htail : p 1 ≤ 10 := hglobal.1
    omega
  have hne : carry p L ≠ 0 := by omega
  have hLW : L+1 = W := by
    simpa only [nextWidth, if_neg hne] using hwidthP
  obtain ⟨hp0, hl1⟩ :=
    growing_head_small (p 0) (carry p 1) (carry p (L-1)) 3
      (by omega) (by omega) (growing_head p L 3 hp hg he0)
  change p 0 = 12 at hp0
  let u : Nat := carry p (L-1)
  let v : Nat := carry p (L-2)
  let t : Nat := carry p (L-3)
  have hu : u ≤ 1 :=
    carry_bounded p L hp.2.2.1 (L-1) (Nat.sub_le L 1)
  have hv : v ≤ 1 :=
    carry_bounded p L hp.2.2.1 (L-2) (Nat.sub_le L 2)
  have ht : t ≤ 1 :=
    carry_bounded p L hp.2.2.1 (L-3) (Nat.sub_le L 3)
  have hl2bound : carry p 2 ≤ 1 :=
    carry_bounded p L hp.2.2.1 2 (by omega)
  have hl3bound : carry p 3 ≤ 1 :=
    carry_bounded p L hp.2.2.1 3 (by omega)
  have hfront1 := (folded_carry_transition p L 1 (by omega) hp.2.2.2.1).1
  change carry p 2 = (p 1 + carry p 1)/10 at hfront1
  rw [hl1] at hfront1
  have hback1 := high_transition p L 1 hp (by omega)
  change u = (p 1+v)/10 at hback1
  have hem1 := growing_emission p L 1 hp (by omega) (by omega) hg
  change nextColumns p L 1 =
    (p 1+carry p 1)%10+(p 0+u)%10 at hem1
  rw [he1, hp0, hl1] at hem1
  obtain ⟨hp1, hl2⟩ :=
    growing_three_ten_second (p 1) (carry p 2) u v
      (hp.2.2.1 1 (by omega)) hl2bound hu hv
      hfront1 hback1 hem1.symm
  have hfront2 := (folded_carry_transition p L 2 (by omega) hp.2.2.2.1).1
  change carry p 3 = (p 2+carry p 2)/10 at hfront2
  rw [hl2] at hfront2
  have hback2 := high_transition p L 2 hp (by omega)
  change v = (p 2+t)/10 at hback2
  have hem2 := growing_emission p L 2 hp (by omega) (by omega) hg
  change nextColumns p L 2 =
    (p 2+carry p 2)%10+(p 1+v)%10 at hem2
  rw [he2, hp1, hl2] at hem2
  obtain ⟨hp2, hl3, hcorr, htail⟩ :=
    growing_three_ten_even_third (p 2) (carry p 3) u v t a
      (hp.2.2.1 2 (by omega)) hl3bound hu hv ht ha
      hfront2 hback2 hem2.symm
  have hfour : L = 4 → a = 0 ∧ u = v ∧ t = 1 := by
    intro hL4
    have hind : L-1-1 = 2 := by omega
    have hs12 : p 1 = p 2 := by
      simpa only [hind] using
        (columnSum_symmetric r L 1 (by omega))
    have ha0 : a = 0 := by omega
    have huv : u = v := by omega
    have ht1 : t = 1 := by
      have hcut : L-3 = 1 := by omega
      change carry p (L-3) = 1
      rw [hcut]
      exact hl1
    exact ⟨ha0, huv, ht1⟩
  have hfive : L = 5 → v = 1 ∧ t = u := by
    intro hL5
    have hcenter : p 2 = r 2 + r 2 := by
      change columnSum r L 2 = r 2 + r 2
      simp only [columnSum, reflected, hL5, Nat.reduceSub]
    have hv1 : v = 1 := by omega
    have htu : t = u := by
      have hcut : L-3 = 2 := by omega
      change carry p (L-3) = u
      rw [hcut]
      exact hl2
    exact ⟨hv1, htu⟩
  have hsix : L = 6 → t = v := by
    intro hL6
    have hcut : L-3 = 3 := by omega
    change carry p (L-3) = v
    rw [hcut]
    exact hl3
  have hprefix :
      [columnSum r L 0,columnSum r L 1,columnSum r L 2] =
        [12,7+9*u,7+2*a+9*v] := by
    change [p 0,p 1,p 2] = [12,7+9*u,7+2*a+9*v]
    simp only [hp0, hp1, hp2]
  have hlow :
      [carry (columnSum r L) 0,carry (columnSum r L) 1,
       carry (columnSum r L) 2,carry (columnSum r L) 3] = [0,1,u,v] := by
    change [carry p 0,carry p 1,carry p 2,carry p 3] = [0,1,u,v]
    have hl0 : carry p 0 = 0 := rfl
    simp only [hl0, hl1, hl2, hl3]
  have hhigh :
      [carry (columnSum r L) L,carry (columnSum r L) (L-1),
       carry (columnSum r L) (L-2),carry (columnSum r L) (L-3)] = [1,u,v,t] := by
    change [carry p L,u,v,t] = [1,u,v,t]
    simp only [hg]
  exact ⟨hW5, hk3, r, L, u, v, t, hL, hLW, hcanR, hp, hwidthP,
    hcolumns, hg, hu, hv, ht, hprefix, hlow, hhigh, hcorr, htail,
    hfour, hfive, hsix⟩

#print axioms P196.Actual196NongrowthAdjacency.ThreeTenFourteenAffineIncomingProfile.actual196_three_ten_fourteen_affine_incoming_profile

end P196.Actual196NongrowthAdjacency.ThreeTenFourteenAffineIncomingProfile
