import P196.NeutralNineCap.EightBulkObservedNextCarries

/-! Exact original-row compatibility at the OUTER boundaries of a
constant margin. These conditions reclaim cells omitted by the
guaranteed core without consuming the central gap. No recurrence of
the compatibility conditions or next global clock is asserted. -/
namespace NeutralNineCap.EightBulkOuterMarginCompatibility

open DecimalDigits FoldedDecimal
open NeutralNineCap.EightBulkObservedPhysicalTransition
open NeutralNineCap.EightBulkPhysicalPrefixEdge
open NeutralNineCap.EightBulkOriginalPortContinuation
open NeutralNineCap.EightBulkObservedNextCarries

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem matched_label_pair (x : Nat) (hx : x=6 ∨ x=12) :
    (x+x/10)%10+(x+x/10)%10=18-x := by
  rcases hx with rfl|rfl <;> rfl

private theorem actual_reverse_label_reset
    (L : Nat) (q : Nat→Nat) (i x : Nat)
    (hAd : Admissible L q) (hi : i<L)
    (hx : x=6 ∨ x=12) (hcell : q i=x) :
    carry q (L-i)=x/10 := by
  have he := (existingPortContinuationReverse L q hAd i 1 (by omega)).1
  change (q i+carry q (L-(i+1)))/10=carry q (L-i) at he
  apply he.symm.trans
  rw [hcell]
  exact existingNextObservedStableReset x _ hx
    (carry_bounded q L hAd.2.2.1 _ (by omega))

private theorem growth_boundary_arithmetic (x z b : Nat)
    (hx : x=6 ∨ x=12) (hz : z≤18) (hb : b≤1) :
    ((x+(z+b)/10)%10+(z+x/10)%10=18-x) ↔
      (z=x ∨ z=27-2*x) := by
  have hcarry : (z+b)/10=0 ∨ (z+b)/10=1 := by omega
  rcases hx with rfl|rfl <;> rcases hcarry with hcarry|hcarry <;>
    simp only [hcarry,Nat.reduceDiv,Nat.reduceMul,Nat.reduceSub,
      Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] <;> omega

/-- At a positive physical position, the growth boundary equality is
an exact condition on the preceding ORIGINAL coefficient. For label6
the possibilities are6/15; for label12 they are12/3. The arbitrary
carry preceding that coefficient is eliminated by its actual recurrence. -/
theorem growth_outer_coefficient_iff_original_neighbor
    (L : Nat) (q : Nat→Nat) (i x : Nat)
    (hAd : Admissible L q) (hpos : 0<i) (hi : i<L)
    (hx : x=6 ∨ x=12) (hcell : q i=x) (hg : carry q L=1) :
    nextColumns q L i=18-x ↔
      q (i-1)=x ∨ q (i-1)=27-2*x := by
  have hhigh := actual_reverse_label_reset L q i x hAd hi hx hcell
  have hlow : carry q i=(q (i-1)+carry q (i-1))/10 := by
    have hidx : i=(i-1)+1 := by omega
    rw [hidx]
    rfl
  have he := existingPortContinuationInterior L q hAd i hpos hi
  simp only [hcell,hlow,hhigh,hg,Nat.one_ne_zero,ite_false] at he
  rw [he]
  exact growth_boundary_arithmetic x (q (i-1)) (carry q (i-1)) hx
    (hAd.2.2.1 _ (by omega))
    (carry_bounded q L hAd.2.2.1 _ (by omega))

/-- In nongrowth, matching the original forward inlet at the left
boundary and reverse inlet at the right boundary restores the ENTIRE
constant strip at the same physical coordinates. No target strip is
assumed, and the central gap need not be shortened. -/
theorem nongrowth_outer_ports_preserve_whole_margin
    (L : Nat) (q : Nat→Nat) (lo hi x : Nat)
    (hAd : Admissible L q) (hwidth : lo+2≤hi) (hfit : hi≤L)
    (hx : x=6 ∨ x=12)
    (hmargin : ∀ i,lo≤i→i<hi→q i=x)
    (hg : carry q L=0)
    (hlow : carry q lo=x/10) (hhigh : carry q (L-hi)=x/10) :
    ∀ i,lo≤i→i<hi→nextColumns q L i=18-x := by
  intro i hi0 hi1
  by_cases hfirst : i=lo
  · subst i
    have hcell : q lo=x := hmargin lo (by omega) (by omega)
    have hpost := actual_reverse_label_reset L q (lo+1) x hAd
      (by omega) hx (hmargin (lo+1) (by omega) (by omega))
    have he := FoldedDecimal.folded_emission_no_overflow q L lo
      (by omega) hAd.2.2.2.1 hg
    have hidx : L-1-lo=L-(lo+1) := by omega
    simp only [hidx,hcell,hlow,hpost] at he
    exact he.trans (matched_label_pair x hx)
  · by_cases hlast : i+1=hi
    · have hcell : q i=x := hmargin i hi0 hi1
      have hlow' : carry q i=x/10 := by
        have hidx : i=(i-1)+1 := by omega
        rw [hidx]
        change (q (i-1)+carry q (i-1))/10=x/10
        rw [hmargin (i-1) (by omega) (by omega)]
        exact existingNextObservedStableReset x _ hx
          (carry_bounded q L hAd.2.2.1 _ (by omega))
      have he := FoldedDecimal.folded_emission_no_overflow q L i
        (by omega) hAd.2.2.2.1 hg
      have hidx : L-1-i=L-hi := by omega
      simp only [hidx,hcell,hlow',hhigh] at he
      exact he.trans (matched_label_pair x hx)
    · exact actual_constant_margin_interior L q lo hi x hAd hfit hx
        hmargin i (by omega) (by omega)

/-- In growth, every interior cell already flips. Preserving the whole
strip is therefore equivalent to the exact original neighbor condition
at its positive left boundary. Its right boundary needs no additional
exterior inlet assumption in this branch. -/
theorem growth_whole_margin_iff_original_outer_neighbor
    (L : Nat) (q : Nat→Nat) (lo hi x : Nat)
    (hAd : Admissible L q) (hpos : 0<lo) (hwidth : lo<hi)
    (hfit : hi≤L) (hx : x=6 ∨ x=12)
    (hmargin : ∀ i,lo≤i→i<hi→q i=x) (hg : carry q L=1) :
    (∀ i,lo≤i→i<hi→nextColumns q L i=18-x) ↔
      (q (lo-1)=x ∨ q (lo-1)=27-2*x) := by
  have hboundary := growth_outer_coefficient_iff_original_neighbor
    L q lo x hAd hpos (by omega) hx
    (hmargin lo (by omega) hwidth) hg
  constructor
  · intro h
    exact hboundary.mp (h lo (by omega) hwidth)
  · intro h i hi0 hi1
    by_cases he : i=lo
    · subst i
      exact hboundary.mpr h
    · exact actual_constant_margin_interior L q lo hi x hAd hfit hx
        hmargin i (by omega) (by omega)

/-- The positive-boundary hypothesis above is material. At the global
head in growth, the actual delayed digit is the appended overflow1;
a6/12 leading coefficient therefore cannot flip to12/6 there. -/
theorem growth_at_zero_does_not_preserve_constant_label
    (L : Nat) (q : Nat→Nat) (x : Nat)
    (hAd : Admissible L q) (hx : x=6 ∨ x=12)
    (hcell : q 0=x) (hg : carry q L=1) :
    nextColumns q L 0≠18-x := by
  have he := FoldedDecimal.folded_emission_overflow q L 0 hAd.1 hg
  have hzero : carry q 0=0 := rfl
  have hext : extended q L L=1 := by
    simp only [extended,Nat.lt_irrefl,ite_false,hg]
  simp only [Nat.sub_zero,hcell,hzero,Nat.add_zero,hext] at he
  rw [he]
  rcases hx with rfl|rfl <;> omega


/-- The right outer growth cell has the symmetric ORIGINAL-neighbor
criterion. Its preceding margin cell fixes the forward scan; the actual
reverse scan through q i eliminates the still-unknown exterior inlet. -/
theorem growth_right_outer_coefficient_iff_original_cell
    (L : Nat) (q : Nat→Nat) (i x : Nat)
    (hAd : Admissible L q) (hpos : 0<i) (hi : i<L)
    (hx : x=6 ∨ x=12) (hprevious : q (i-1)=x) (hg : carry q L=1) :
    nextColumns q L i=18-x ↔
      q i=x ∨ q i=27-2*x := by
  have hlow : carry q i=x/10 := by
    have hidx : i=(i-1)+1 := by omega
    rw [hidx]
    change (q (i-1)+carry q (i-1))/10=x/10
    rw [hprevious]
    exact existingNextObservedStableReset x _ hx
      (carry_bounded q L hAd.2.2.1 _ (by omega))
  have hback := (existingPortContinuationReverse L q hAd i 1 (by omega)).1
  change (q i+carry q (L-(i+1)))/10=carry q (L-i) at hback
  have he := existingPortContinuationInterior L q hAd i hpos hi
  simp only [hlow,hprevious,hg,Nat.one_ne_zero,ite_false] at he
  rw [←hback] at he
  have he' : nextColumns q L i=
      (x+(q i+carry q (L-(i+1)))/10)%10+(q i+x/10)%10 := by
    exact he.trans (Nat.add_comm _ _)
  rw [he']
  exact growth_boundary_arithmetic x (q i) (carry q (L-(i+1))) hx
    (hAd.2.2.1 i hi)
    (carry_bounded q L hAd.2.2.1 _ (by omega))

/-- Moving the right margin one cell to the right in growth preserves
its original width exactly when the original outer cell has the stated
label-dependent value. The tested outer cell must still be in the
original physical row. -/
theorem growth_right_shifted_margin_iff_original_outer_cell
    (L : Nat) (q : Nat→Nat) (lo hi x : Nat)
    (hAd : Admissible L q) (hwidth : lo<hi) (hfit : hi<L)
    (hx : x=6 ∨ x=12)
    (hmargin : ∀ i,lo≤i→i<hi→q i=x) (hg : carry q L=1) :
    (∀ i,lo+1≤i→i<hi+1→nextColumns q L i=18-x) ↔
      (q hi=x ∨ q hi=27-2*x) := by
  have hboundary := growth_right_outer_coefficient_iff_original_cell
    L q hi x hAd (by omega) hfit hx
    (hmargin (hi-1) (by omega) (by omega)) hg
  constructor
  · intro h
    exact hboundary.mp (h hi (by omega) (by omega))
  · intro h i hi0 hi1
    by_cases he : i=hi
    · subst i
      exact hboundary.mpr h
    · exact actual_constant_margin_interior L q lo hi x hAd
        (by omega) hx hmargin i hi0 (by omega)

/-- With outer compatibility, the new gap keeps the original start
and tracks actual global width growth instead of consuming margin. -/
def widthTrackingGap (x y : Nat) (gap : List Nat) (g : Nat) : List Nat :=
  cells (observedOutput x y gap g) 1 (gap.length+g)

/-- A same-row observation recurrence preserving BOTH original margin
widths. In nongrowth the four original boundary ports are required.
In growth two original outside coefficients are checked, at lo-1 and
hi; both coordinates must exist. The next global overflow and recurrence
of these boundary conditions remain separate obligations. -/
theorem outer_compatibility_preserves_margin_widths_and_tracks_growth
    (L : Nat) (q : Nat→Nat) (a m n x y : Nat) (gap : List Nat)
    (hAd : Admissible L q)
    (hm : 8≤m) (hn : 9≤n) (hfit : m≤a)
    (hend : a+gap.length+n≤L)
    (hx : x=6 ∨ x=12) (hy : y=6 ∨ y=12)
    (hleft : ∀ i,a-m≤i→i<a→q i=x)
    (hgap : ∀ i,i<gap.length→q (a+i)=gap.getD i 0)
    (hright : ∀ i,a+gap.length≤i→i<a+gap.length+n→q i=y)
    (hflat : carry q L=0 →
      carry q (a-m)=x/10 ∧ carry q (L-a)=x/10 ∧
      carry q (a+gap.length)=y/10 ∧
      carry q (L-(a+gap.length+n))=y/10)
    (hgrowth : carry q L=1 →
      0<a-m ∧ a+gap.length+n<L ∧
      (q (a-m-1)=x ∨ q (a-m-1)=27-2*x) ∧
      (q (a+gap.length+n)=y ∨ q (a+gap.length+n)=27-2*y)) :
    let g := carry q L
    let G := widthTrackingGap x y gap g
    G.length=gap.length+g ∧
    m≤a ∧ a+G.length+n≤nextWidth q L ∧
    (∀ i,a-m≤i→i<a→nextColumns q L i=18-x) ∧
    (∀ i,i<G.length→nextColumns q L (a+i)=G.getD i 0) ∧
    (∀ i,a+G.length≤i→i<a+G.length+n→nextColumns q L i=18-y) := by
  let g := carry q L
  let G := widthTrackingGap x y gap g
  change G.length=gap.length+g ∧
    m≤a ∧ a+G.length+n≤nextWidth q L ∧
    (∀ i,a-m≤i→i<a→nextColumns q L i=18-x) ∧
    (∀ i,i<G.length→nextColumns q L (a+i)=G.getD i 0) ∧
    (∀ i,a+G.length≤i→i<a+G.length+n→nextColumns q L i=18-y)
  have hgbit : carry q L≤1 := carry_bounded q L hAd.2.2.1 L (by omega)
  have hgb : g≤1 := hgbit
  have hwidth : nextWidth q L=L+g := by
    by_cases hg0 : carry q L=0
    · simp only [nextWidth,hg0,ite_true,g,Nat.add_zero]
    · have hg1 : carry q L=1 := by omega
      simp only [nextWidth,g,hg1,Nat.one_ne_zero,ite_false]
  have hlen : G.length=gap.length+g :=
    existingNextObservedCellsLength (observedOutput x y gap g) 1 (gap.length+g)
  have hleftQ : ∀ i,a-m≤i→i<a→nextColumns q L i=18-x := by
    by_cases hg0 : carry q L=0
    · have hports := hflat hg0
      exact nongrowth_outer_ports_preserve_whole_margin
        L q (a-m) a x hAd (by omega) (by omega) hx hleft
        hg0 hports.1 hports.2.1
    · have hg1 : carry q L=1 := by omega
      have hb := hgrowth hg1
      exact (growth_whole_margin_iff_original_outer_neighbor
        L q (a-m) a x hAd hb.1 (by omega) (by omega) hx hleft hg1).mpr
          hb.2.2.1
  have hrightQ : ∀ i,a+gap.length+g≤i→i<a+gap.length+g+n→
      nextColumns q L i=18-y := by
    intro i hi hj
    by_cases hg0 : carry q L=0
    · have hgv : g=0 := hg0
      have hports := hflat hg0
      exact nongrowth_outer_ports_preserve_whole_margin L q
        (a+gap.length) (a+gap.length+n) y hAd (by omega) hend hy hright
        hg0 hports.2.2.1 hports.2.2.2 i (by omega) (by omega)
    · have hg1 : carry q L=1 := by omega
      have hgv : g=1 := hg1
      have hb := hgrowth hg1
      have h := (growth_right_shifted_margin_iff_original_outer_cell
        L q (a+gap.length) (a+gap.length+n) y hAd (by omega)
        hb.2.1 hy hright hg1).mpr hb.2.2.2
      exact h i (by omega) (by omega)
  have hout := actual_observed_buffer_output L q a m n x y gap
    hAd hm hn hfit hend hx hy hleft hgap hright
  refine ⟨hlen,hfit,?_,hleftQ,?_,?_⟩
  · rw [hlen,hwidth]
    omega
  · intro i hi
    have hib : i<gap.length+g := by simpa only [hlen] using hi
    have he := existingNextObservedCellsGetD (observedOutput x y gap g)
      1 (gap.length+g) i hib
    change G.getD i 0=observedOutput x y gap g (1+i) at he
    rw [he]
    have hcoord : a+i=a-1+(1+i) := by omega
    rw [hcoord]
    exact hout (1+i) (by omega)
  · intro i hi hj
    rw [hlen] at hi hj
    exact hrightQ i (by omega) (by omega)

end NeutralNineCap.EightBulkOuterMarginCompatibility
