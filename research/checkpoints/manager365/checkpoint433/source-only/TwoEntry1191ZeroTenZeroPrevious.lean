import P196.Direct196Nongrowth.TwoEntry1191ZeroEightZero
import P196.Direct196Nongrowth.ThreeEntryElevenCountZeroCanonicalEntry
import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal

/-!
SOURCE_ONLY_UNCOMPILED.
The supplied epsilon-zero ports contain the SAME actual G10/9/0 row.
A finite actual-predecessor argument excludes its flat5/4/10 image
using the original head-one cap. Its genuine growing9 predecessor
then restricts G's fourth coefficient and both adjacent reflected
cuts. No return, iteration, or whole epsilon-zero exclusion is claimed.
-/
namespace Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenCountZeroCanonicalEntry
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStep
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStepPrevious
open Direct196Nongrowth.TwoEntry1191ZeroFourteenFirst
open Direct196Nongrowth.TwoEntry1191ZeroFourteenTen
open Direct196Nongrowth.TwoEntry1191ZeroFourteenOneSurvivor
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSevenExcluded
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage
open Direct196Nongrowth.TwoEntry1191ZeroSixteenAncestor
open Direct196Nongrowth.TwoEntry1191ZeroFifteenEleven
open Direct196Nongrowth.TwoEntry1191ZeroEightAncestor
open Direct196Nongrowth.TwoEntry1191ZeroEightZero

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private structure FlatCell
    (a lo hi loNext hiNext out : Nat) : Prop where
  aBound : a ≤ 18
  loBound : lo ≤ 1
  hiBound : hi ≤ 1
  loNextBound : loNext ≤ 1
  hiNextBound : hiNext ≤ 1
  ordinary : loNext = (a+lo)/10
  reflected : hi = (a+hiNext)/10
  emitted : out = (a+lo)%10+(a+hiNext)%10

private theorem actual_flat_cell
    (q : Nat → Nat) (K j out : Nat) (admissible : Admissible K q)
    (room : j<K) (flat : carry q K=0) (map : nextColumns q K j=out) :
    FlatCell (q j) (carry q j) (carry q (K-j))
      (carry q (j+1)) (carry q (K-(j+1))) out := by
  have bits := carry_bounded q K admissible.2.2.1
  have cuts := folded_carry_transition q K j room admissible.2.2.2.1
  have emitted := folded_emission_no_overflow q K j room
    admissible.2.2.2.1 flat
  have index : K-1-j=K-(j+1) := by omega
  rw [index] at cuts emitted
  rw [map] at emitted
  exact ⟨admissible.2.2.1 j room,bits j (by omega),
    bits (K-j) (by omega),bits (j+1) (by omega),
    bits (K-(j+1)) (by omega),cuts.1,cuts.2,emitted⟩

private structure GrowCell
    (a lo hi delay loNext hiNext delayNext out : Nat) : Prop where
  aBound : a ≤ 18
  loBound : lo ≤ 1
  hiBound : hi ≤ 1
  loNextBound : loNext ≤ 1
  hiNextBound : hiNext ≤ 1
  ordinary : loNext = (a+lo)/10
  reflected : hi = (a+hiNext)/10
  delayed : delayNext = (a+hiNext)%10
  emitted : out = (a+lo)%10+delay

private theorem actual_grow_cell
    (q : Nat → Nat) (K j out : Nat) (admissible : Admissible K q)
    (room : j<K) (growing : carry q K=1) (map : nextColumns q K j=out) :
    GrowCell (q j) (carry q j) (carry q (K-j)) (extended q K (K-j))
      (carry q (j+1)) (carry q (K-(j+1)))
      (extended q K (K-(j+1))) out := by
  have bits := carry_bounded q K admissible.2.2.1
  have cuts := folded_carry_transition q K j room admissible.2.2.2.1
  have delayed := folded_delay_update q K j room admissible.2.2.2.1
  have emitted := folded_emission_overflow q K j room growing
  have index : K-1-j=K-(j+1) := by omega
  rw [index] at cuts delayed
  rw [map] at emitted
  exact ⟨admissible.2.2.1 j room,bits j (by omega),
    bits (K-j) (by omega),bits (j+1) (by omega),
    bits (K-(j+1)) (by omega),cuts.1,cuts.2,delayed,emitted⟩

private theorem seed_canonical : Canonical 196 SeedDigits 3 := by
  have hb : ∀ i : Fin 3, SeedDigits i.val ≤ 9 := by decide
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  exact hb ⟨i,hi⟩

private theorem actual_admissible (t : Nat) :
    Admissible (ActualWidth t) (ActualColumns t) := by
  exact CarryHistory.iterPairs_admissible (columnSum SeedDigits 3) 3 t
    (NormalizationBridge.canonical_admissible 196 SeedDigits 3 seed_canonical)

private theorem actual_previous (u : Nat) (positive : 0<u) :
    u=(u-1)+1 ∧
    Admissible (ActualWidth (u-1)) (ActualColumns (u-1)) ∧
    (∀ j : Nat,
      nextColumns (ActualColumns (u-1)) (ActualWidth (u-1)) j=
        ActualColumns u j) ∧
    ActualWidth u=
      nextWidth (ActualColumns (u-1)) (ActualWidth (u-1)) := by
  have clock : u=(u-1)+1 := by omega
  refine ⟨clock,actual_admissible (u-1),?_,?_⟩
  · intro j
    have actual :
        nextColumns (ActualColumns (u-1)) (ActualWidth (u-1)) j=
          ActualColumns ((u-1)+1) j := rfl
    exact actual.trans (congrArg (fun v => ActualColumns v j) clock.symm)
  · have actual :
        ActualWidth ((u-1)+1)=
          nextWidth (ActualColumns (u-1)) (ActualWidth (u-1)) := rfl
    exact (congrArg ActualWidth clock).trans actual

private theorem actual_representation (t : Nat) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 t) e (ActualWidth t) ∧
      (∀ i, i < ActualWidth t →
        columnSum e (ActualWidth t) i = ActualColumns t i) := by
  exact iterPairs_representation 196 SeedDigits (columnSum SeedDigits 3) 3 t
    seed_canonical (fun _ _ => rfl)

private theorem actual_fourteen_flat_previous
    (r : Nat) (positive : 0<r) (head : ActualHead r=14) :
    ActualWidth (r-1)=ActualWidth r ∧ ActualGrowth (r-1)=0 ∧
    ActualHead (r-1)=7 ∧
    carry (ActualColumns (r-1)) (ActualWidth (r-1)-1)=0 := by
  obtain ⟨w,before,beforeColumns⟩ := actual_representation (r-1)
  obtain ⟨z,after,afterColumns⟩ := actual_representation r
  have targetHead : columnSum z (ActualWidth r) 0=14 := by
    rw [afterColumns 0 after.1]
    exact head
  have clock : r-1+1=r := by omega
  have stepEquation : step (orbit 196 (r-1))=orbit 196 r := by
    calc
      step (orbit 196 (r-1))=orbit 196 (r-1+1) := rfl
      _=orbit 196 r := by rw [clock]
  obtain ⟨_edge,width,flat,seven,reflected,_units,_leading⟩ :=
    canonical_fourteen_image (orbit 196 (r-1)) (orbit 196 r)
      (ActualWidth (r-1)) (ActualWidth r) w z
      before after stepEquation targetHead
  have endSame := carry_congr_upto
    (columnSum w (ActualWidth (r-1))) (ActualColumns (r-1))
    (ActualWidth (r-1)) beforeColumns (ActualWidth (r-1)) (Nat.le_refl _)
  have reflectedSame := carry_congr_upto
    (columnSum w (ActualWidth (r-1))) (ActualColumns (r-1))
    (ActualWidth (r-1)) beforeColumns (ActualWidth (r-1)-1) (by omega)
  exact ⟨width,endSame.symm.trans flat,
    (beforeColumns 0 before.1).symm.trans seven,
    reflectedSame.symm.trans reflected⟩

private theorem actual_one_second_upper
    (r : Nat) (room : 2≤ActualWidth r) (head : ActualHead r=1) :
    ActualColumns r 1≤10 := by
  obtain ⟨d,canonical,columns⟩ := actual_representation r
  have headOne : columnSum d (ActualWidth r) 0=1 := by
    rw [columns 0 canonical.1]
    exact head
  have bound :=
    (P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
      r d (ActualWidth r) canonical headOne).1
  rw [columns 1 (by omega)] at bound
  exact bound

private theorem actual_one_positive_second_lower
    (r : Nat) (room : 3≤ActualWidth r) (head : ActualHead r=1)
    (positive : 0<ActualColumns r 1) :
    ActualColumns r 1≤ActualColumns r 2+2 := by
  obtain ⟨d,canonical,columns⟩ := actual_representation r
  have headOne : columnSum d (ActualWidth r) 0=1 := by
    rw [columns 0 canonical.1]
    exact head
  have positiveColumn : 0<columnSum d (ActualWidth r) 1 := by
    rw [columns 1 (by omega)]
    exact positive
  have bound :=
    ((P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
      r d (ActualWidth r) canonical headOne).2.2.2 positiveColumn).1
  rw [columns 1 (by omega),columns 2 (by omega)] at bound
  exact bound

private theorem actual_two_twelve_four_impossible
    (r : Nat) (time : 1≤r) (room : 4≤ActualWidth r)
    (head : ActualHead r=2) (second : ActualColumns r 1=12)
    (third : ActualColumns r 2=4) : False := by
  let q := ActualColumns (r-1)
  let K := ActualWidth (r-1)
  obtain ⟨_clock,ad,map,width⟩ := actual_previous r (by omega)
  change Admissible K q at ad
  change (∀ j, nextColumns q K j=ActualColumns r j) at map
  change ActualWidth r=nextWidth q K at width
  have initial : carry q 0=0 := rfl
  by_cases flat : carry q K=0
  · have same : ActualWidth r=K := by
      simpa only [nextWidth,flat,if_true] using width
    have zero := actual_flat_cell q K 0 2 ad (by omega) flat
      ((map 0).trans head)
    have one := actual_flat_cell q K 1 12 ad (by omega) flat
      ((map 1).trans second)
    have two := actual_flat_cell q K 2 4 ad (by omega) flat
      ((map 2).trans third)
    have first : q 0=1 ∧ carry q 1=0 ∧ carry q (K-1)=0 := by
      have a := zero.aBound
      have next := zero.hiNextBound
      have ordinary := zero.ordinary
      have reflected := zero.reflected
      have emitted := zero.emitted
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial]
        at ordinary reflected emitted
      omega
    have middle : q 1=6 ∧ carry q 2=0 ∧ carry q (K-2)=0 := by
      have a := one.aBound
      have next := one.hiNextBound
      have ordinary := one.ordinary
      have reflected := one.reflected
      have emitted := one.emitted
      omega
    have final : q 2=2 := by
      have a := two.aBound
      have next := two.hiNextBound
      have reflected := two.reflected
      have emitted := two.emitted
      omega
    have bound := actual_one_positive_second_lower (r-1) (by omega)
      first.1 (by omega)
    change q 1≤q 2+2 at bound
    omega
  · have bit : carry q K≤1 :=
      carry_bounded q K ad.2.2.1 K (Nat.le_refl _)
    have grow : carry q K=1 := by omega
    have same : ActualWidth r=K+1 := by
      simpa only [nextWidth,flat,if_false] using width
    have zero := actual_grow_cell q K 0 2 ad (by omega) grow
      ((map 0).trans head)
    have one := actual_grow_cell q K 1 12 ad (by omega) grow
      ((map 1).trans second)
    have terminal : extended q K K=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,grow]
    have first : q 0=11 ∧ carry q 1=1 ∧
        extended q K (K-1)=1+carry q (K-1) := by
      have a := zero.aBound
      have next := zero.hiNextBound
      have ordinary := zero.ordinary
      have reflected := zero.reflected
      have delayed := zero.delayed
      have emitted := zero.emitted
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial]
        at ordinary reflected delayed emitted
      omega
    have next := zero.hiNextBound
    have emitted := one.emitted
    omega

private theorem actual_three_twelve_four_impossible
    (r : Nat) (time : 1≤r) (room : 4≤ActualWidth r)
    (head : ActualHead r=3) (second : ActualColumns r 1=12)
    (third : ActualColumns r 2=4) : False := by
  let q := ActualColumns (r-1)
  let K := ActualWidth (r-1)
  obtain ⟨_clock,ad,map,width⟩ := actual_previous r (by omega)
  change Admissible K q at ad
  change (∀ j, nextColumns q K j=ActualColumns r j) at map
  change ActualWidth r=nextWidth q K at width
  have initial : carry q 0=0 := rfl
  by_cases flat : carry q K=0
  · have same : ActualWidth r=K := by
      simpa only [nextWidth,flat,if_true] using width
    have zero := actual_flat_cell q K 0 3 ad (by omega) flat
      ((map 0).trans head)
    have one := actual_flat_cell q K 1 12 ad (by omega) flat
      ((map 1).trans second)
    have first : q 0=1 ∧ carry q 1=0 ∧ carry q (K-1)=1 := by
      have a := zero.aBound
      have next := zero.hiNextBound
      have ordinary := zero.ordinary
      have reflected := zero.reflected
      have emitted := zero.emitted
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial]
        at ordinary reflected emitted
      omega
    have middle : q 1=16 := by
      have a := one.aBound
      have next := one.hiNextBound
      have reflected := one.reflected
      have emitted := one.emitted
      omega
    have bound := actual_one_second_upper (r-1) (by omega) first.1
    change q 1≤10 at bound
    omega
  · have bit : carry q K≤1 :=
      carry_bounded q K ad.2.2.1 K (Nat.le_refl _)
    have grow : carry q K=1 := by omega
    have same : ActualWidth r=K+1 := by
      simpa only [nextWidth,flat,if_false] using width
    have zero := actual_grow_cell q K 0 3 ad (by omega) grow
      ((map 0).trans head)
    have one := actual_grow_cell q K 1 12 ad (by omega) grow
      ((map 1).trans second)
    have two := actual_grow_cell q K 2 4 ad (by omega) grow
      ((map 2).trans third)
    have terminal : extended q K K=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,grow]
    have first : q 0=12 ∧ carry q 1=1 ∧
        extended q K (K-1)=2+carry q (K-1) := by
      have a := zero.aBound
      have next := zero.hiNextBound
      have ordinary := zero.ordinary
      have reflected := zero.reflected
      have delayed := zero.delayed
      have emitted := zero.emitted
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial]
        at ordinary reflected delayed emitted
      omega
    have middle : q 1=18 ∧ carry q (K-1)=1 ∧
        carry q 2=1 ∧
        extended q K (K-2)=8+carry q (K-2) := by
      have a := one.aBound
      have prior := one.hiBound
      have next := one.hiNextBound
      have ordinary := one.ordinary
      have reflected := one.reflected
      have delayed := one.delayed
      have emitted := one.emitted
      omega
    have emitted := two.emitted
    omega

private theorem actual_five_four_ten_impossible
    (r : Nat) (time : 4≤r) (room : 5≤ActualWidth r)
    (head : ActualHead r=5) (second : ActualColumns r 1=4)
    (third : ActualColumns r 2=10) : False := by
  let H := ActualColumns (r-1)
  let K := ActualWidth (r-1)
  obtain ⟨_hClock,hAd,hMap,hWidth⟩ := actual_previous r (by omega)
  change Admissible K H at hAd
  change (∀ j, nextColumns H K j=ActualColumns r j) at hMap
  change ActualWidth r=nextWidth H K at hWidth
  have hInitial : carry H 0=0 := rfl
  by_cases hFlat : carry H K=0
  · have width : ActualWidth r=K := by
      simpa only [nextWidth,hFlat,if_true] using hWidth
    have zero := actual_flat_cell H K 0 5 hAd (by omega) hFlat
      ((hMap 0).trans head)
    have one := actual_flat_cell H K 1 4 hAd (by omega) hFlat
      ((hMap 1).trans second)
    have two := actual_flat_cell H K 2 10 hAd (by omega) hFlat
      ((hMap 2).trans third)
    have first : H 0=2 ∧ carry H 1=0 ∧ carry H (K-1)=1 := by
      have a := zero.aBound
      have next := zero.hiNextBound
      have ordinary := zero.ordinary
      have reflected := zero.reflected
      have emitted := zero.emitted
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,hInitial]
        at ordinary reflected emitted
      omega
    have middle : H 1=12 ∧ carry H 2=1 ∧ carry H (K-2)=0 := by
      have a := one.aBound
      have next := one.hiNextBound
      have ordinary := one.ordinary
      have reflected := one.reflected
      have emitted := one.emitted
      omega
    have final : H 2=4 := by
      have a := two.aBound
      have next := two.hiNextBound
      have reflected := two.reflected
      have emitted := two.emitted
      omega
    exact actual_two_twelve_four_impossible (r-1) (by omega)
      (by omega) first.1 middle.1 final
  · have hBit : carry H K≤1 :=
      carry_bounded H K hAd.2.2.1 K (Nat.le_refl _)
    have hGrow : carry H K=1 := by omega
    have width : ActualWidth r=K+1 := by
      simpa only [nextWidth,hFlat,if_false] using hWidth
    have hRoom : 4≤K := by omega
    have zero := actual_grow_cell H K 0 5 hAd (by omega) hGrow
      ((hMap 0).trans head)
    have one := actual_grow_cell H K 1 4 hAd (by omega) hGrow
      ((hMap 1).trans second)
    have two := actual_grow_cell H K 2 10 hAd (by omega) hGrow
      ((hMap 2).trans third)
    have hTerminal : extended H K K=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,hGrow]
    have hFirst : H 0=14 ∧ carry H 1=1 ∧
        extended H K (K-1)=4+carry H (K-1) := by
      have a := zero.aBound
      have next := zero.hiNextBound
      have ordinary := zero.ordinary
      have reflected := zero.reflected
      have delayed := zero.delayed
      have emitted := zero.emitted
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,hInitial]
        at ordinary reflected delayed emitted
      omega
    have hMiddle : H 1=9 ∧ carry H (K-1)=0 ∧
        carry H 2=1 ∧ carry H (K-2)=0 ∧
        extended H K (K-2)=9 := by
      have a := one.aBound
      have prior := one.hiBound
      have next := one.hiNextBound
      have ordinary := one.ordinary
      have reflected := one.reflected
      have delayed := one.delayed
      have emitted := one.emitted
      omega
    have hFinal : H 2=0 := by
      have a := two.aBound
      have next := two.hiNextBound
      have reflected := two.reflected
      have emitted := two.emitted
      omega

    /- The original canonical head14 image is applied to this H.
       The returned width and cuts belong to the SAME actual r-2 row. -/
    let Z := ActualColumns (r-2)
    have zIndex : (r-1)-1=r-2 := by omega
    obtain ⟨zWidth,zFlat,zHead,zReflected⟩ :=
      actual_fourteen_flat_previous (r-1) (by omega) hFirst.1
    rw [zIndex] at zWidth zFlat zHead zReflected
    change ActualWidth (r-2)=K at zWidth
    change carry Z (ActualWidth (r-2))=0 at zFlat
    change Z 0=7 at zHead
    change carry Z (ActualWidth (r-2)-1)=0 at zReflected
    rw [zWidth] at zFlat zReflected
    obtain ⟨_zClock,zAd,zMap,_zWidthRaw⟩ :=
      actual_previous (r-1) (by omega)
    rw [zIndex,zWidth] at zAd zMap
    change Admissible K Z at zAd
    change (∀ j, nextColumns Z K j=H j) at zMap
    have zZero := actual_flat_cell Z K 0 14 zAd (by omega) zFlat
      ((zMap 0).trans hFirst.1)
    have zOne := actual_flat_cell Z K 1 9 zAd (by omega) zFlat
      ((zMap 1).trans hMiddle.1)
    have zTwo := actual_flat_cell Z K 2 0 zAd (by omega) zFlat
      ((zMap 2).trans hFinal)
    have zInitial : carry Z 0=0 := rfl
    have zOrdOne : carry Z 1=0 := by
      have ordinary := zZero.ordinary
      simp only [Nat.zero_add,Nat.add_zero,zInitial] at ordinary
      omega
    have zMiddle : Z 1=4 ∧ carry Z 2=0 ∧ carry Z (K-2)=1 := by
      have a := zOne.aBound
      have next := zOne.hiNextBound
      have ordinary := zOne.ordinary
      have reflected := zOne.reflected
      have emitted := zOne.emitted
      omega
    have zFinal : Z 2=10 := by
      have a := zTwo.aBound
      have next := zTwo.hiNextBound
      have reflected := zTwo.reflected
      have emitted := zTwo.emitted
      omega

    /- Both genuine width modes into Z are retained until its
       second4 excludes growing head16. -/
    let V := ActualColumns (r-3)
    let J := ActualWidth (r-3)
    have vIndex : (r-2)-1=r-3 := by omega
    obtain ⟨_vClock,vAd,vMap,vWidth⟩ :=
      actual_previous (r-2) (by omega)
    rw [vIndex] at vAd vMap vWidth
    rw [zWidth] at vWidth
    change Admissible J V at vAd
    change (∀ j, nextColumns V J j=Z j) at vMap
    change K=nextWidth V J at vWidth
    have vInitial : carry V 0=0 := rfl
    have vFlat : carry V J=0 := by
      apply Classical.byContradiction
      intro nonzero
      have bit : carry V J≤1 :=
        carry_bounded V J vAd.2.2.1 J (Nat.le_refl _)
      have grow : carry V J=1 := by omega
      have same : K=J+1 := by
        simpa only [nextWidth,nonzero,if_false] using vWidth
      have zero := actual_grow_cell V J 0 7 vAd (by omega) grow
        ((vMap 0).trans zHead)
      have one := actual_grow_cell V J 1 4 vAd (by omega) grow
        ((vMap 1).trans zMiddle.1)
      have terminal : extended V J J=1 := by
        simp only [extended,Nat.lt_irrefl,if_false,grow]
      have a := zero.aBound
      have next := zero.hiNextBound
      have reflected := zero.reflected
      have delayed := zero.delayed
      have emitted := zero.emitted
      have following := one.emitted
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,vInitial]
        at reflected delayed emitted
      omega
    have vSame : J=K := by
      have equal : K=J := by
        simpa only [nextWidth,vFlat,if_true] using vWidth
      exact equal.symm
    have vZero := actual_flat_cell V J 0 7 vAd (by omega) vFlat
      ((vMap 0).trans zHead)
    have vOne := actual_flat_cell V J 1 4 vAd (by omega) vFlat
      ((vMap 1).trans zMiddle.1)
    have vTwo := actual_flat_cell V J 2 10 vAd (by omega) vFlat
      ((vMap 2).trans zFinal)
    have vFirst : V 0=3 ∧ carry V 1=0 ∧ carry V (J-1)=1 := by
      have a := vZero.aBound
      have next := vZero.hiNextBound
      have ordinary := vZero.ordinary
      have reflected := vZero.reflected
      have emitted := vZero.emitted
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,vInitial]
        at ordinary reflected emitted
      omega
    have vMiddle : V 1=12 ∧ carry V 2=1 ∧ carry V (J-2)=0 := by
      have a := vOne.aBound
      have next := vOne.hiNextBound
      have ordinary := vOne.ordinary
      have reflected := vOne.reflected
      have emitted := vOne.emitted
      omega
    have vFinal : V 2=4 := by
      have a := vTwo.aBound
      have next := vTwo.hiNextBound
      have reflected := vTwo.reflected
      have emitted := vTwo.emitted
      omega
    exact actual_three_twelve_four_impossible (r-3) (by omega)
      (by omega) vFirst.1 vMiddle.1 vFinal

private theorem actual_ten_nine_zero_previous
    (r : Nat) (time : 5≤r) (room : 5≤ActualWidth r)
    (head : ActualHead r=10) (second : ActualColumns r 1=9)
    (third : ActualColumns r 2=0) :
    let P := ActualColumns (r-1)
    let N := ActualWidth (r-1)
    4≤N ∧ N+1=ActualWidth r ∧ Admissible N P ∧
    carry P N=1 ∧ (∀ j, nextColumns P N j=ActualColumns r j) ∧
    P 0=9 ∧ P 1=9 ∧ P 2=10 ∧
    carry P 1=0 ∧ carry P 2=0 ∧ carry P 3=1 ∧
    carry P (N-1)=1 ∧ carry P (N-2)=1 ∧
    extended P N (N-1)=0 ∧ extended P N (N-2)=0 ∧
    extended P N (N-3)=carry P (N-3) ∧
    ActualColumns r 3=(P 3+1)%10+carry P (N-3) ∧
    ActualColumns r 3≤10 ∧
    carry P 4=(P 3+1)/10 ∧
    carry P (N-3)=(P 3+carry P (N-4))/10 ∧
    extended P N (N-4)=(P 3+carry P (N-4))%10 := by
  let P := ActualColumns (r-1)
  let N := ActualWidth (r-1)
  obtain ⟨_clock,ad,map,width⟩ := actual_previous r (by omega)
  change Admissible N P at ad
  change (∀ j, nextColumns P N j=ActualColumns r j) at map
  change ActualWidth r=nextWidth P N at width
  have initial : carry P 0=0 := rfl
  have nonzero : carry P N≠0 := by
    intro flat
    have same : ActualWidth r=N := by
      simpa only [nextWidth,flat,if_true] using width
    have zero := actual_flat_cell P N 0 10 ad (by omega) flat
      ((map 0).trans head)
    have one := actual_flat_cell P N 1 9 ad (by omega) flat
      ((map 1).trans second)
    have two := actual_flat_cell P N 2 0 ad (by omega) flat
      ((map 2).trans third)
    have first : P 0=5 ∧ carry P 1=0 ∧ carry P (N-1)=0 := by
      have a := zero.aBound
      have next := zero.hiNextBound
      have ordinary := zero.ordinary
      have reflected := zero.reflected
      have emitted := zero.emitted
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial]
        at ordinary reflected emitted
      omega
    have middle : P 1=4 ∧ carry P 2=0 ∧ carry P (N-2)=1 := by
      have a := one.aBound
      have next := one.hiNextBound
      have ordinary := one.ordinary
      have reflected := one.reflected
      have emitted := one.emitted
      omega
    have final : P 2=10 := by
      have a := two.aBound
      have next := two.hiNextBound
      have reflected := two.reflected
      have emitted := two.emitted
      omega
    exact actual_five_four_ten_impossible (r-1) (by omega)
      (by omega) first.1 middle.1 final
  have bit : carry P N≤1 :=
    carry_bounded P N ad.2.2.1 N (Nat.le_refl _)
  have grow : carry P N=1 := by omega
  have same : N+1=ActualWidth r := by
    have equal : ActualWidth r=N+1 := by
      simpa only [nextWidth,nonzero,if_false] using width
    exact equal.symm
  have sourceRoom : 4≤N := by omega
  have zero := actual_grow_cell P N 0 10 ad (by omega) grow
    ((map 0).trans head)
  have one := actual_grow_cell P N 1 9 ad (by omega) grow
    ((map 1).trans second)
  have two := actual_grow_cell P N 2 0 ad (by omega) grow
    ((map 2).trans third)
  have three := actual_grow_cell P N 3 (ActualColumns r 3)
    ad (by omega) grow (map 3)
  have terminal : extended P N N=1 := by
    simp only [extended,Nat.lt_irrefl,if_false,grow]
  have first : P 0=9 ∧ carry P 1=0 ∧ carry P (N-1)=1 ∧
      extended P N (N-1)=0 := by
    have a := zero.aBound
    have next := zero.hiNextBound
    have ordinary := zero.ordinary
    have reflected := zero.reflected
    have delayed := zero.delayed
    have emitted := zero.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial]
      at ordinary reflected delayed emitted
    omega
  have middle : P 1=9 ∧ carry P 2=0 ∧ carry P (N-2)=1 ∧
      extended P N (N-2)=0 := by
    have a := one.aBound
    have next := one.hiNextBound
    have ordinary := one.ordinary
    have reflected := one.reflected
    have delayed := one.delayed
    have emitted := one.emitted
    omega
  have final : P 2=10 ∧ carry P 3=1 ∧
      extended P N (N-3)=carry P (N-3) := by
    have a := two.aBound
    have next := two.hiNextBound
    have ordinary := two.ordinary
    have reflected := two.reflected
    have delayed := two.delayed
    have emitted := two.emitted
    omega
  have fourth : ActualColumns r 3=(P 3+1)%10+carry P (N-3) := by
    have emitted := three.emitted
    rw [final.2.1,final.2.2] at emitted
    exact emitted
  have bound : ActualColumns r 3≤10 := by
    have bitThree := two.hiNextBound
    omega
  have ordinary : carry P 4=(P 3+1)/10 := by
    simpa only [final.2.1] using three.ordinary
  change 4≤N ∧ N+1=ActualWidth r ∧ Admissible N P ∧
    carry P N=1 ∧ (∀ j, nextColumns P N j=ActualColumns r j) ∧
    P 0=9 ∧ P 1=9 ∧ P 2=10 ∧
    carry P 1=0 ∧ carry P 2=0 ∧ carry P 3=1 ∧
    carry P (N-1)=1 ∧ carry P (N-2)=1 ∧
    extended P N (N-1)=0 ∧ extended P N (N-2)=0 ∧
    extended P N (N-3)=carry P (N-3) ∧
    ActualColumns r 3=(P 3+1)%10+carry P (N-3) ∧
    ActualColumns r 3≤10 ∧
    carry P 4=(P 3+1)/10 ∧
    carry P (N-3)=(P 3+carry P (N-4))/10 ∧
    extended P N (N-4)=(P 3+carry P (N-4))%10
  exact ⟨sourceRoom,same,ad,grow,map,first.1,middle.1,final.1,
    first.2.1,middle.2.1,final.2.1,first.2.2.1,middle.2.2.1,
    first.2.2.2,middle.2.2.2,final.2.2,fourth,bound,ordinary,
    three.reflected,three.delayed⟩

def EightZeroNinePortsAt (u : Nat) : Prop :=
  let F := ActualColumns (u-13)
  let G := ActualColumns (u-14)
  let P := ActualColumns (u-15)
  let J := ActualWidth (u-14)
  let N := ActualWidth (u-15)
  4≤N ∧ N+1=J ∧ Admissible N P ∧ carry P N=1 ∧
  (∀ j, nextColumns P N j=G j) ∧
  P 0=9 ∧ P 1=9 ∧ P 2=10 ∧
  carry P 1=0 ∧ carry P 2=0 ∧ carry P 3=1 ∧
  carry P (N-1)=1 ∧ carry P (N-2)=1 ∧
  extended P N (N-1)=0 ∧ extended P N (N-2)=0 ∧
  extended P N (N-3)=carry P (N-3) ∧
  G 3=(P 3+1)%10+carry P (N-3) ∧
  carry P 4=(P 3+1)/10 ∧
  carry P (N-3)=(P 3+carry P (N-4))/10 ∧
  extended P N (N-4)=(P 3+carry P (N-4))%10 ∧
  3≤F 3 ∧ F 3≤9 ∧ G 3=F 3 ∧
  carry G 4=0 ∧ carry G (J-3)=0 ∧
  F 3+carry G (J-4)≤9 ∧
  carry P 4=carry P (N-3) ∧
  P 3+1=F 3+9*carry P (N-3)

def FourteenEightZeroNineAt (u : Nat) : Prop :=
  FourteenEightZeroAt u ∧
  (ActualColumns (u-2) 1=1 → GrowingFifteenPreviousAt u →
    carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0 →
    EightZeroNinePortsAt u)

theorem same_growing_fifteen_eight_zero_nine
    (u : Nat) (time : 19≤u) (held : FourteenEightZeroAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (supplied : GrowingFifteenPreviousAt u)
    (epsilonZero :
      carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0) :
    FourteenEightZeroAt u ∧ GrowingFifteenPreviousAt u ∧
      EightZeroNinePortsAt u := by
  have original := held
  have oldPorts := supplied
  have ports := held.2 secondOne supplied epsilonZero
  let H := ActualColumns (u-7)
  let B := ActualColumns (u-9)
  let C := ActualColumns (u-10)
  let D := ActualColumns (u-11)
  let E := ActualColumns (u-12)
  let F := ActualColumns (u-13)
  let G := ActualColumns (u-14)
  let P := ActualColumns (u-15)
  let K := ActualWidth (u-7)
  let M := ActualWidth (u-9)
  let J := ActualWidth (u-14)
  let N := ActualWidth (u-15)
  let beta := carry H (K-2)
  let gamma := carry H (K-3)
  let xi := carry B (M-3)
  have hAd : Admissible K H := supplied.2.1
  have betaBit : beta≤1 :=
    carry_bounded H K hAd.2.2.1 (K-2) (by omega)
  obtain ⟨room,_zeta,_dWidth,_dAd,_dFlat,_dMap,
    _dHead,_dSecond,_dOrdOne,_dOrdTwo,_dRefOne,_dRefTwo,
    _dThird,_dOrdThree,_dRefThree,
    _eWidth,eAd,_eFlat,_eMap,_eHead,_eSecond,_eOrdOne,_eOrdTwo,
    _eRefOne,_eRefTwo,_eThird,_eOrdThree,eRefThree,
    _fWidth,fAd,_fFlat,_fMap,_fHead,_fSecond,_fOrdOne,_fOrdTwo,
    _fRefOne,_fRefTwo,_fThird,_fOrdThree,fRefThree,
    gRoom,_gWidth,gAd,gGrow,gMap,gHead,gSecond,_gOrdOne,_gOrdTwo,
    _gRefOne,_gRefTwo,gThird,gOrdThree,_gDelayThree,
    fFourth,_fFourthUpper,_dFourth,eFourth,fFourthCell,
    betaZero,_gammaZero⟩ := ports
  change 6≤M at room
  change Admissible M E at eAd
  change Admissible M F at fAd
  change carry E (M-3)=beta at eRefThree
  change carry F (M-3)=0 at fRefThree
  change 5≤J at gRoom
  change Admissible J G at gAd
  change carry G J=1 at gGrow
  change (∀ j, nextColumns G J j=F j) at gMap
  change G 0=10 at gHead
  change G 1=9 at gSecond
  change G 2=0 at gThird
  change carry G 3=0 at gOrdThree
  change F 3=G 3%10+carry G (J-3) at fFourth
  change
    (D 3=E 3%10+(E 3+carry E (M-4))%10 ∧
      carry E 4=E 3/10 ∧
      carry E (M-3)=(E 3+carry E (M-4))/10)
    at eFourth
  change
    (E 3=(F 3+1)%10+(F 3+carry F (M-4))%10 ∧
      carry F 4=(F 3+1)/10 ∧
      carry F (M-3)=(F 3+carry F (M-4))/10)
    at fFourthCell
  change
    (beta=0 → gamma=1 ∧ C 3=12+4*xi ∧ D 3=16+2*xi ∧
      E 3=8+xi ∧
      ((xi=0 ∧ F 3=3 ∧ carry F 4=0 ∧ carry F (M-4)=1) ∨
       (xi=1 ∧ (F 3=4 ∨ F 3=9) ∧ carry F (M-4)=0)))
    at betaZero

  /- These are actual E/F reflected fourth cuts, not assigned bits. -/
  have eNext : carry E (M-4)≤1 :=
    carry_bounded E M eAd.2.2.1 (M-4) (by omega)
  have fNext : carry F (M-4)≤1 :=
    carry_bounded F M fAd.2.2.1 (M-4) (by omega)
  have eLower : 8≤E 3 := by
    by_cases zero : beta=0
    · have profile := betaZero zero
      have actualThird := profile.2.2.2.1
      omega
    · have one : beta=1 := by omega
      have reflected := eFourth.2.2
      omega
  have fBounds : 3≤F 3 ∧ F 3≤9 := by
    have emitted := fFourthCell.1
    have reflected := fFourthCell.2.2
    omega

  /- The finite original-image argument ends at the existing actual
     head-one inequalities. It returns the predecessor of this G. -/
  have incoming := actual_ten_nine_zero_previous (u-14) (by omega)
    gRoom gHead gSecond gThird
  have pIndex : (u-14)-1=u-15 := by omega
  rw [pIndex] at incoming
  obtain ⟨pRoom,pWidth,pAd,pGrow,pMap,pHead,pSecond,pThird,
    pOrdOne,pOrdTwo,pOrdThree,pRefOne,pRefTwo,pDelayOne,pDelayTwo,
    pDelayThree,pFourth,gUpper,pOrdFourth,pRefFourth,pDelayFourth⟩ :=
      incoming
  change 4≤N at pRoom
  change N+1=J at pWidth
  change Admissible N P at pAd
  change carry P N=1 at pGrow
  change (∀ j, nextColumns P N j=G j) at pMap
  change G 3=(P 3+1)%10+carry P (N-3) at pFourth
  change G 3≤10 at gUpper
  change carry P 4=(P 3+1)/10 at pOrdFourth
  change carry P (N-3)=(P 3+carry P (N-4))/10 at pRefFourth

  /- Both adjacent reflected cuts of G are the genuine grow-cell
     ports. The coefficient9 alias remains until this comparison. -/
  have fLower := fBounds.1
  have fUpper := fBounds.2
  have gThree := actual_grow_cell G J 3 (F 3) gAd (by omega)
    gGrow (gMap 3)
  have gRefZero : carry G (J-3)=0 := by
    have current := gThree.hiBound
    have next := gThree.hiNextBound
    have reflected := gThree.reflected
    omega
  have sameFourth : G 3=F 3 := by omega
  have gOrdZero : carry G 4=0 := by
    have ordinary := gThree.ordinary
    omega
  have gNextBound : F 3+carry G (J-4)≤9 := by
    have reflected := gThree.reflected
    omega
  have pAlias :
      carry P 4=carry P (N-3) ∧
      P 3+1=F 3+9*carry P (N-3) := by
    have a := pAd.2.2.1 3 (by omega)
    have current := carry_bounded P N pAd.2.2.1 (N-3) (by omega)
    have next := carry_bounded P N pAd.2.2.1 (N-4) (by omega)
    omega
  refine ⟨original,oldPorts,?_⟩
  change 4≤N ∧ N+1=J ∧ Admissible N P ∧ carry P N=1 ∧
    (∀ j, nextColumns P N j=G j) ∧
    P 0=9 ∧ P 1=9 ∧ P 2=10 ∧
    carry P 1=0 ∧ carry P 2=0 ∧ carry P 3=1 ∧
    carry P (N-1)=1 ∧ carry P (N-2)=1 ∧
    extended P N (N-1)=0 ∧ extended P N (N-2)=0 ∧
    extended P N (N-3)=carry P (N-3) ∧
    G 3=(P 3+1)%10+carry P (N-3) ∧
    carry P 4=(P 3+1)/10 ∧
    carry P (N-3)=(P 3+carry P (N-4))/10 ∧
    extended P N (N-4)=(P 3+carry P (N-4))%10 ∧
    3≤F 3 ∧ F 3≤9 ∧ G 3=F 3 ∧
    carry G 4=0 ∧ carry G (J-3)=0 ∧
    F 3+carry G (J-4)≤9 ∧
    carry P 4=carry P (N-3) ∧
    P 3+1=F 3+9*carry P (N-3)
  exact ⟨pRoom,pWidth,pAd,pGrow,pMap,pHead,pSecond,pThird,
    pOrdOne,pOrdTwo,pOrdThree,pRefOne,pRefTwo,pDelayOne,pDelayTwo,
    pDelayThree,pFourth,pOrdFourth,pRefFourth,pDelayFourth,
    fBounds.1,fBounds.2,sameFourth,gOrdZero,gRefZero,gNextBound,
    pAlias.1,pAlias.2⟩

theorem same_growing_fourteen_eight_zero_nine
    (u : Nat) (time : 19≤u) (held : FourteenEightZeroAt u) :
    FourteenEightZeroNineAt u := by
  refine ⟨held,?_⟩
  intro secondOne supplied epsilonZero
  exact (same_growing_fifteen_eight_zero_nine u time held secondOne
    supplied epsilonZero).2.2

open Direct196Nongrowth.TwoEntry1191ZeroNinePredecessor
open Direct196Nongrowth.TwoEntry1191ZeroTenOrigins
open Direct196Nongrowth.TwoEntry1191ZeroTenFourth
open Direct196Nongrowth.TwoEntry1191ZeroTenReturn
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196History100
open Direct196Nongrowth.TwoEntry1191Deviation
open Direct196Nongrowth.TwoEntry1191ZeroEarlier
open Direct196Nongrowth.TwoEntry1191ZeroFlatReturn
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntry1191ZeroFlatOneExcluded
open Direct196Nongrowth.TwoEntry1191ZeroFlatSeven
open Direct196Nongrowth.TwoEntry1191ZeroTenLate

def SuppliedEightZeroNineAt (t : Nat) : Prop :=
  ∀ (r count s b : Nat),
    t-6=r+4*count → count=0 → r=s+1 → b+1=s →
    FiveStepPreviousAt b s →
    FiveStepPreviousAt b s ∧ b-3=t-11 ∧
      (UGrowingFourteenAt (b-3) → FourteenEightZeroNineAt (b-3))

theorem same_supplied_eight_zero_nine
    (t : Nat) (time : 110≤t) (previous : SuppliedEightZeroAt t) :
    SuppliedEightZeroNineAt t := by
  intro r count s b clock zero origin earlier held
  have joined := previous r count s b clock zero origin earlier held
  have actualClock : b-3=t-11 := joined.2.1
  have earlierRoom : 19≤b-3 := by omega
  refine ⟨joined.1,actualClock,?_⟩
  intro growing
  exact same_growing_fourteen_eight_zero_nine (b-3) earlierRoom
    (joined.2.2 growing)

theorem same_supplied_k2_1191_zero_eight_zero_nine
    (t L : Nat) (d : Nat → Nat)
    (time : 110≤t) (canonical : Canonical (orbit 196 t) d L)
    (minimal : ∀ u, u≤t → ¬ Palindrome (orbit 196 u))
    (palindrome : Palindrome (orbit 196 (t+1)))
    (W : Nat) (e g : Nat → Nat)
    (flat : carry (columnSum d L) L=0)
    (low : ∀ i, i<L → columnSum d L i≤9)
    (incoming : Canonical (orbit 196 (t-2)) g W)
    (growing : carry (columnSum g W) W=1)
    (later : ∀ u, t-2<u → u≤t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K=0)
    (profile : IncomingEntryProfiledRun t L 2 W d e g)
    (prefix1191 : columnSum g W 0=11 ∧ columnSum g W 1=9 ∧
      columnSum g W 2=1) :
    ((((((((((IncomingEntryProfiledRun t L 2 W d e g ∧
    6≤W ∧ W+1=L ∧ SourceGuard (columnSum g W) W ∧
    ∃ w : Nat → Nat,
      Canonical (orbit 196 (t-3)) w W ∧
      SameIncomingDigits w g W W ∧ carry (columnSum w W) W=0 ∧
      Predecessor1191Ports (columnSum w W) W ∧
      (∀ i, 3≤i → i<W →
        AlternatingBefore (columnSum g W) i →
        columnSum g W i≠(if i%2=0 then 1 else 8) →
        DeviationPorts (columnSum w W) (columnSum g W) W i) ∧
      (columnSum g W 3=0 →
        columnSum w W 1=9 ∧ columnSum w W 3=9 ∧
        carry (columnSum w W) 4=1 ∧
        carry (columnSum w W) (W-4)=1 ∧
        carry (columnSum w W) (W-3)=1) ∧
      (∀ c, W=2*c →
        (∀ j, 2≤j → 2*j<W →
          columnSum g W j=(if j%2=0 then 1 else 8)) →
        EvenCenterPorts (columnSum w W) (columnSum g W) W c ∧
        columnSum e L c=2 ∧ columnSum d L c=6) ∧
      (columnSum g W 3=0 → ActualEarlierFiveNineTenNineAt t W w) ∧
      (columnSum g W 3=0 → ActualEarlierFlatReturnAt t W w g) ∧
      (columnSum g W 3=0 → ActualEarlierFlatNoFourAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenLateAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenReturnAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenNoPositiveAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenOriginsAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierNinePredecessorAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFiveStepAt t W w g)
      ∧ (columnSum g W 3=0 → ActualUPreviousAt t W w g)) ∧ SuppliedFourteenFirstAt t) ∧ SuppliedFourteenTenAt t) ∧ SuppliedFourteenOneSurvivorAt t) ∧ SuppliedFourteenSevenExcludedAt t) ∧ SuppliedFourteenSixteenImageAt t) ∧ SuppliedSixteenAncestorAt t) ∧ SuppliedFifteenElevenAt t) ∧ SuppliedEightAncestorAt t) ∧ SuppliedEightZeroAt t) ∧ SuppliedEightZeroNineAt t := by
  have whole := same_supplied_k2_1191_zero_eight_zero
    t L d time canonical minimal palindrome W e g flat low incoming
    growing later profile prefix1191
  exact ⟨whole,same_supplied_eight_zero_nine t time whole.2⟩

end Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine
