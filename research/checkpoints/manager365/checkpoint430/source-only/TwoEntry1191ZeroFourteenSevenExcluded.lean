import P196.Direct196Nongrowth.TwoEntry1191ZeroFourteenOneSurvivor

/-!
SOURCE_ONLY_UNCOMPILED.
The SAME earlier P1=7 arm is excluded by a genuine fourth-cell mismatch.
Its proposed nine-step head10 recurrence does not survive the full actual
third/fourth ports: the earlier head1 row has fourth coefficient at most6,
while its actual growing head10 predecessor forces that SAME coefficient
at least7. The whole preceding result and original17 caller remain first.
The P1=16/reflected-second1 branch remains. Its growing-head15 second2
and second11 ancestry has not been excluded; no unconditional return or
iteration is asserted.
-/
namespace Direct196Nongrowth.TwoEntry1191ZeroFourteenSevenExcluded

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStep
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStepPrevious
open Direct196Nongrowth.ThreeEntryElevenCountZeroCanonicalEntry
open Direct196Nongrowth.TwoEntry1191ZeroFourteenFirst
open Direct196Nongrowth.TwoEntry1191ZeroFourteenTen
open Direct196Nongrowth.TwoEntry1191ZeroFourteenOneSurvivor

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

private theorem actual_twelve_flat_previous
    (r : Nat) (positive : 0<r) (head : ActualHead r=12) :
    Admissible (ActualWidth (r-1)) (ActualColumns (r-1)) ∧
    ActualWidth (r-1)=ActualWidth r ∧ ActualGrowth (r-1)=0 ∧
    (∀ j, nextColumns (ActualColumns (r-1)) (ActualWidth (r-1)) j=
      ActualColumns r j) ∧
    ActualHead (r-1)=6 ∧ carry (ActualColumns (r-1)) 1=0 ∧
    carry (ActualColumns (r-1)) (ActualWidth (r-1)-1)=0 := by
  obtain ⟨_clock,ad,map,widthRaw⟩ := actual_previous r positive
  let q := ActualColumns (r-1)
  let K := ActualWidth (r-1)
  have flat : carry q K=0 := by
    apply Classical.byContradiction
    intro nonzero
    have bit : carry q K≤1 :=
      carry_bounded q K ad.2.2.1 K (Nat.le_refl K)
    have growing : carry q K=1 := by omega
    have zero := actual_grow_cell q K 0 12 ad ad.1 growing
      ((map 0).trans head)
    have initial : carry q 0=0 := rfl
    have terminal : extended q K K=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    have emitted := zero.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at emitted
    have residue : q 0%10<10 := Nat.mod_lt _ (by decide)
    omega
  have width : K=ActualWidth r := by
    have equal : ActualWidth r=K := by
      simpa only [nextWidth,flat,if_true] using widthRaw
    exact equal.symm
  have zero := actual_flat_cell q K 0 12 ad ad.1 flat
    ((map 0).trans head)
  have initial : carry q 0=0 := rfl
  have ports : q 0=6 ∧ carry q 1=0 ∧ carry q (K-1)=0 := by
    have a := zero.aBound
    have b := zero.hiNextBound
    have ordinary := zero.ordinary
    have reflected := zero.reflected
    have emitted := zero.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial]
      at ordinary reflected emitted
    omega
  exact ⟨ad,width,flat,map,ports.1,ports.2.1,ports.2.2⟩

private theorem actual_twelve_seven_fourth_impossible
    (u : Nat) (time : 9≤u) (held : TwelveOneEarlierAt u)
    (second : ActualColumns (u-5) 1=7) : False := by
  let P := ActualColumns (u-5)
  let Q := ActualColumns (u-6)
  let H := ActualColumns (u-7)
  let I := ActualColumns (u-8)
  let Z := ActualColumns (u-9)
  let J := ActualWidth (u-5)
  let K := ActualWidth (u-9)
  let b := carry P (J-2)
  change P 1=7 at second
  have pAd : Admissible J P := held.source_admissible
  have room : 6≤J := by
    have target := held.target_room
    have width := held.source_width
    omega
  have bit : b≤1 :=
    carry_bounded P J pAd.2.2.1 (J-2) (by omega)
  have pThird : P 2=1+9*b := held.third
  have pFourth :
      (b=0 ∧ (P 3=9 ∨ P 3=18)) ∨ (b=1 ∧ P 3=18) := by
    have modes := held.fourth_modes
    have reflectedBit : carry P (J-3)≤1 :=
      carry_bounded P J pAd.2.2.1 (J-3) (by omega)
    omega

  /- Q(u-6) -> P(u-5), both width J. Its three correlated fourth
     alternatives retain both P3 values until the actual cuts decide. -/
  obtain ⟨qAd,qWidth,qFlat,qMap,qHead,qLowOne,qHighOne⟩ :=
    actual_twelve_flat_previous (u-5) (by omega) held.source_head
  have qIndex : (u-5)-1=u-6 := by omega
  rw [qIndex] at qAd qWidth qFlat qMap qHead qLowOne qHighOne
  change Admissible (ActualWidth (u-6)) Q at qAd
  change ActualWidth (u-6)=J at qWidth
  change carry Q (ActualWidth (u-6))=0 at qFlat
  change (∀ j, nextColumns Q (ActualWidth (u-6)) j=P j) at qMap
  change Q 0=6 at qHead
  change carry Q 1=0 at qLowOne
  change carry Q (ActualWidth (u-6)-1)=0 at qHighOne
  rw [qWidth] at qAd qFlat qMap qHighOne
  have qOne := actual_flat_cell Q J 1 7 qAd (by omega) qFlat
    ((qMap 1).trans second)
  have qTwo := actual_flat_cell Q J 2 (P 2) qAd (by omega) qFlat (qMap 2)
  have qThree := actual_flat_cell Q J 3 (P 3) qAd (by omega) qFlat (qMap 3)
  have qSecond :
      Q 1=3 ∧ carry Q 2=0 ∧ carry Q (J-2)=1 := by
    have a := qOne.aBound
    have next := qOne.hiNextBound
    have ordinary := qOne.ordinary
    have reflected := qOne.reflected
    have emitted := qOne.emitted
    omega
  have qThird :
      Q 2=10+5*b ∧ carry Q 3=1 ∧ carry Q (J-3)+b=1 := by
    have a := qTwo.aBound
    have next := qTwo.hiNextBound
    have ordinary := qTwo.ordinary
    have reflected := qTwo.reflected
    have emitted := qTwo.emitted
    omega
  have qFourth :
      (b=0 ∧ P 3=9 ∧ Q 3=14 ∧ carry Q 4=1 ∧ carry Q (J-4)=0) ∨
      (b=0 ∧ P 3=18 ∧ Q 3=18 ∧ carry Q 4=1 ∧ carry Q (J-4)=1) ∨
      (b=1 ∧ P 3=18 ∧ Q 3=8 ∧ carry Q 4=0 ∧ carry Q (J-4)=1) := by
    have a := qThree.aBound
    have next := qThree.hiNextBound
    have ordinary := qThree.ordinary
    have reflected := qThree.reflected
    have emitted := qThree.emitted
    omega

  /- H(u-7) -> Q(u-6). A growing head15 source has first delay
     at least5, so it cannot supply the actual Q1=3. -/
  obtain ⟨_hClock,hAd,hMap,hWidthRaw⟩ :=
    actual_previous (u-6) (by omega)
  have hIndex : (u-6)-1=u-7 := by omega
  rw [hIndex] at hAd hMap hWidthRaw
  rw [qWidth] at hWidthRaw
  change Admissible (ActualWidth (u-7)) H at hAd
  change (∀ j, nextColumns H (ActualWidth (u-7)) j=Q j) at hMap
  have hFlat : carry H (ActualWidth (u-7))=0 := by
    apply Classical.byContradiction
    intro nonzero
    have endBit : carry H (ActualWidth (u-7))≤1 :=
      carry_bounded H (ActualWidth (u-7)) hAd.2.2.1
        (ActualWidth (u-7)) (Nat.le_refl _)
    have growing : carry H (ActualWidth (u-7))=1 := by omega
    have width : J=ActualWidth (u-7)+1 := by
      simpa only [nextWidth,nonzero,if_false] using hWidthRaw
    have zero := actual_grow_cell H (ActualWidth (u-7)) 0 6
      hAd (by omega) growing ((hMap 0).trans qHead)
    have one := actual_grow_cell H (ActualWidth (u-7)) 1 3
      hAd (by omega) growing ((hMap 1).trans qSecond.1)
    have initial : carry H 0=0 := rfl
    have terminal :
        extended H (ActualWidth (u-7)) (ActualWidth (u-7))=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    have a := zero.aBound
    have next := zero.hiNextBound
    have ordinary := zero.ordinary
    have reflected := zero.reflected
    have delayed := zero.delayed
    have emitted := zero.emitted
    have following := one.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial]
      at ordinary reflected delayed emitted
    omega
  have hWidth : ActualWidth (u-7)=J := by
    have equal : J=ActualWidth (u-7) := by
      simpa only [nextWidth,hFlat,if_true] using hWidthRaw
    exact equal.symm
  rw [hWidth] at hAd hMap hFlat
  have hZero := actual_flat_cell H J 0 6 hAd (by omega) hFlat
    ((hMap 0).trans qHead)
  have hOne := actual_flat_cell H J 1 3 hAd (by omega) hFlat
    ((hMap 1).trans qSecond.1)
  have hTwo := actual_flat_cell H J 2 (Q 2) hAd (by omega) hFlat (hMap 2)
  have hThree := actual_flat_cell H J 3 (Q 3) hAd (by omega) hFlat (hMap 3)
  have hInitial : carry H 0=0 := rfl
  have hHead :
      H 0=3 ∧ carry H 1=0 ∧ carry H (J-1)=0 := by
    have a := hZero.aBound
    have next := hZero.hiNextBound
    have ordinary := hZero.ordinary
    have reflected := hZero.reflected
    have emitted := hZero.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,hInitial]
      at ordinary reflected emitted
    omega
  have hSecond :
      H 1=1 ∧ carry H 2=0 ∧ carry H (J-2)=1 := by
    have a := hOne.aBound
    have next := hOne.hiNextBound
    have ordinary := hOne.ordinary
    have reflected := hOne.reflected
    have emitted := hOne.emitted
    omega
  have hThird :
      H 2=15+2*b ∧ carry H 3=1 ∧ carry H (J-3)=b := by
    have a := hTwo.aBound
    have next := hTwo.hiNextBound
    have ordinary := hTwo.ordinary
    have reflected := hTwo.reflected
    have emitted := hTwo.emitted
    omega
  have hFourth :
      carry H 4=b ∧ carry H (J-4)=1 ∧
      ((b=0 ∧ P 3=9 ∧ H 3=6) ∨
       (b=0 ∧ P 3=18 ∧ H 3=8) ∨
       (b=1 ∧ P 3=18 ∧ H 3=13)) := by
    have a := hThree.aBound
    have next := hThree.hiNextBound
    have ordinary := hThree.ordinary
    have reflected := hThree.reflected
    have emitted := hThree.emitted
    omega

  /- I(u-8) -> H(u-7). Its growing head12 alternative has first
     delay at least2 and cannot emit H1=1. The flat head1/second10
     route is kept with the genuine adjacent reflected cuts. -/
  obtain ⟨_iClock,iAd,iMap,iWidthRaw⟩ :=
    actual_previous (u-7) (by omega)
  have iIndex : (u-7)-1=u-8 := by omega
  rw [iIndex] at iAd iMap iWidthRaw
  rw [hWidth] at iWidthRaw
  change Admissible (ActualWidth (u-8)) I at iAd
  change (∀ j, nextColumns I (ActualWidth (u-8)) j=H j) at iMap
  have iFlat : carry I (ActualWidth (u-8))=0 := by
    apply Classical.byContradiction
    intro nonzero
    have endBit : carry I (ActualWidth (u-8))≤1 :=
      carry_bounded I (ActualWidth (u-8)) iAd.2.2.1
        (ActualWidth (u-8)) (Nat.le_refl _)
    have growing : carry I (ActualWidth (u-8))=1 := by omega
    have width : J=ActualWidth (u-8)+1 := by
      simpa only [nextWidth,nonzero,if_false] using iWidthRaw
    have zero := actual_grow_cell I (ActualWidth (u-8)) 0 3
      iAd (by omega) growing ((iMap 0).trans hHead.1)
    have one := actual_grow_cell I (ActualWidth (u-8)) 1 1
      iAd (by omega) growing ((iMap 1).trans hSecond.1)
    have initial : carry I 0=0 := rfl
    have terminal :
        extended I (ActualWidth (u-8)) (ActualWidth (u-8))=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    have a := zero.aBound
    have next := zero.hiNextBound
    have ordinary := zero.ordinary
    have reflected := zero.reflected
    have delayed := zero.delayed
    have emitted := zero.emitted
    have following := one.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial]
      at ordinary reflected delayed emitted
    omega
  have iWidth : ActualWidth (u-8)=J := by
    have equal : J=ActualWidth (u-8) := by
      simpa only [nextWidth,iFlat,if_true] using iWidthRaw
    exact equal.symm
  rw [iWidth] at iAd iMap iFlat
  have iZero := actual_flat_cell I J 0 3 iAd (by omega) iFlat
    ((iMap 0).trans hHead.1)
  have iOne := actual_flat_cell I J 1 1 iAd (by omega) iFlat
    ((iMap 1).trans hSecond.1)
  have iTwo := actual_flat_cell I J 2 (H 2) iAd (by omega) iFlat (iMap 2)
  have iThree := actual_flat_cell I J 3 (H 3) iAd (by omega) iFlat (iMap 3)
  have iInitial : carry I 0=0 := rfl
  have iHead :
      I 0=1 ∧ carry I 1=0 ∧ carry I (J-1)=1 := by
    have a := iZero.aBound
    have next := iZero.hiNextBound
    have ordinary := iZero.ordinary
    have reflected := iZero.reflected
    have emitted := iZero.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,iInitial]
      at ordinary reflected emitted
    omega
  have iSecond :
      I 1=10 ∧ carry I 2=1 ∧ carry I (J-2)=1 := by
    have a := iOne.aBound
    have next := iOne.hiNextBound
    have ordinary := iOne.ordinary
    have reflected := iOne.reflected
    have emitted := iOne.emitted
    omega
  have iThird :
      I 2=17+b ∧ carry I 3=1 ∧ carry I (J-3)=0 := by
    have a := iTwo.aBound
    have next := iTwo.hiNextBound
    have ordinary := iTwo.ordinary
    have reflected := iTwo.reflected
    have emitted := iTwo.emitted
    omega
  have iFourth :
      carry I 4=0 ∧ carry I (J-4)+b=1 ∧
      ((b=0 ∧ P 3=9 ∧ I 3=2) ∨
       (b=0 ∧ P 3=18 ∧ I 3=3) ∨
       (b=1 ∧ P 3=18 ∧ I 3=6)) := by
    have a := iThree.aBound
    have next := iThree.hiNextBound
    have ordinary := iThree.ordinary
    have reflected := iThree.reflected
    have emitted := iThree.emitted
    omega

  /- Z(u-9) -> I(u-8), genuine growing width K+1=J.
     A flat image with target head1 would require source head0,
     contrary to the original source admissibility. -/
  obtain ⟨_zClock,zAd,zMap,zWidthRaw⟩ :=
    actual_previous (u-8) (by omega)
  have zIndex : (u-8)-1=u-9 := by omega
  rw [zIndex] at zAd zMap zWidthRaw
  rw [iWidth] at zWidthRaw
  change Admissible K Z at zAd
  change (∀ j, nextColumns Z K j=I j) at zMap
  have zInitial : carry Z 0=0 := rfl
  have zGrowing : carry Z K=1 := by
    have endBit : carry Z K≤1 :=
      carry_bounded Z K zAd.2.2.1 K (Nat.le_refl K)
    by_cases flat : carry Z K=0
    · have width : J=K := by
        simpa only [nextWidth,flat,if_true] using zWidthRaw
      have zero := actual_flat_cell Z K 0 1 zAd (by omega) flat
        ((zMap 0).trans iHead.1)
      have positive := zAd.2.1
      have a := zero.aBound
      have next := zero.hiNextBound
      have reflected := zero.reflected
      have emitted := zero.emitted
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,zInitial]
        at reflected emitted
      omega
    · omega
  have zWidth : K+1=J := by
    have equal : J=K+1 := by
      simpa only [nextWidth,zGrowing,Nat.one_ne_zero,if_false] using zWidthRaw
    exact equal.symm
  have zRoom : 5≤K := by omega
  have zZero := actual_grow_cell Z K 0 1 zAd (by omega) zGrowing
    ((zMap 0).trans iHead.1)
  have zOne := actual_grow_cell Z K 1 10 zAd (by omega) zGrowing
    ((zMap 1).trans iSecond.1)
  have zTwo := actual_grow_cell Z K 2 (I 2) zAd (by omega) zGrowing (zMap 2)
  have zThree := actual_grow_cell Z K 3 (I 3) zAd (by omega) zGrowing (zMap 3)
  have zTerminal : extended Z K K=1 := by
    simp only [extended,Nat.lt_irrefl,if_false,zGrowing]
  have zHead :
      Z 0=10 ∧ carry Z 1=1 ∧
      extended Z K (K-1)=carry Z (K-1) := by
    have a := zZero.aBound
    have next := zZero.hiNextBound
    have ordinary := zZero.ordinary
    have reflected := zZero.reflected
    have delayed := zZero.delayed
    have emitted := zZero.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,zInitial]
      at ordinary reflected delayed emitted
    omega
  have zSecond :
      Z 1=18 ∧ carry Z 2=1 ∧ carry Z (K-1)=1 ∧
      extended Z K (K-2)=8+carry Z (K-2) := by
    have a := zOne.aBound
    have inlet := zOne.hiBound
    have next := zOne.hiNextBound
    have ordinary := zOne.ordinary
    have reflected := zOne.reflected
    have delayed := zOne.delayed
    have emitted := zOne.emitted
    omega
  have zThird :
      b≤carry Z (K-2) ∧
      Z 2=8+9*carry Z (K-2)+b ∧
      carry Z 3=carry Z (K-2) ∧
      extended Z K (K-3)+carry Z (K-2)=8+b+carry Z (K-3) := by
    have a := zTwo.aBound
    have inlet := zTwo.hiBound
    have next := zTwo.hiNextBound
    have ordinary := zTwo.ordinary
    have reflected := zTwo.reflected
    have delayed := zTwo.delayed
    have emitted := zTwo.emitted
    omega
  have iLower : 7≤I 3 := by
    have inlet := zTwo.hiBound
    have emitted := zThree.emitted
    omega
  omega

def FourteenOneSixteenAt (u : Nat) : Prop :=
  FourteenOneSurvivorAt u ∧
  (ActualColumns (u-2) 1=1 →
    ActualColumns (u-5) 1=16 ∧
    carry (ActualColumns (u-5)) (ActualWidth (u-5)-2)=1 ∧
    carry (ActualColumns (u-5)) (ActualWidth (u-5)-3)=1 ∧
    ActualColumns (u-5) 2=10 ∧ ActualColumns (u-5) 3=18 ∧
    carry (ActualColumns (u-5)) 4=1 ∧
    (ActualColumns (u-2) 3=2 ∨ ActualColumns (u-2) 3=3))

theorem same_growing_fourteen_seven_excluded
    (u : Nat) (time : 9≤u) (held : FourteenOneSurvivorAt u) :
    FourteenOneSixteenAt u := by
  refine ⟨held,?_⟩
  intro secondOne
  have ports := held.2 secondOne
  have sixteen : ActualColumns (u-5) 1=16 := by
    rcases ports.second_modes with seven | sixteen
    · exact False.elim
        (actual_twelve_seven_fourth_impossible u time ports seven.1)
    · exact sixteen.1
  exact ⟨sixteen,ports.sixteen_survivor sixteen⟩


open P196.Research.Actual196OuterTenReturnSecondColumns
open Direct196Nongrowth.TwoEntry1191ZeroTenOrigins
open Direct196Nongrowth.TwoEntry1191ZeroNinePredecessor
open Direct196Nongrowth.TwoEntry1191ZeroTenReturn
open Direct196Nongrowth.TwoEntry1191ZeroTenFourth
open Direct196Nongrowth.TwoEntry1191ZeroTenLate
open Direct196Nongrowth.TwoEntry1191ZeroFlatSeven
open Direct196History100 Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntry1191Deviation
open Direct196Nongrowth.TwoEntry1191ZeroEarlier
open Direct196Nongrowth.TwoEntry1191ZeroGrowingImage
open Direct196Nongrowth.TwoEntry1191ZeroPairExcluded
open Direct196Nongrowth.TwoEntry1191ZeroFlatReturn
open Direct196Nongrowth.TwoEntry1191ZeroFlatOneExcluded
open SevenColumn.Certificate SevenColumnProjection Agent124.CodeCert Agent124.Forward


def SuppliedFourteenSevenExcludedAt (t : Nat) : Prop :=
  ∀ (r count s b : Nat),
    t-6=r+4*count → count=0 → r=s+1 → b+1=s →
    FiveStepPreviousAt b s →
    FiveStepPreviousAt b s ∧ b-3=t-11 ∧
      (UGrowingFourteenAt (b-3) → FourteenOneSixteenAt (b-3))

theorem same_supplied_fourteen_seven_excluded
    (t : Nat) (time : 110≤t) (previous : SuppliedFourteenOneSurvivorAt t) :
    SuppliedFourteenSevenExcludedAt t := by
  intro r count s b clock zero origin earlier held
  have joined := previous r count s b clock zero origin earlier held
  have actualClock : b-3=t-11 := joined.2.1
  have earlierRoom : 9≤b-3 := by omega
  refine ⟨joined.1,actualClock,?_⟩
  intro growing
  exact same_growing_fourteen_seven_excluded (b-3) earlierRoom
    (joined.2.2 growing)

theorem same_supplied_k2_1191_zero_fourteen_seven_excluded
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
    ((((IncomingEntryProfiledRun t L 2 W d e g ∧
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
      ∧ (columnSum g W 3=0 → ActualUPreviousAt t W w g)) ∧ SuppliedFourteenFirstAt t) ∧ SuppliedFourteenTenAt t) ∧ SuppliedFourteenOneSurvivorAt t) ∧ SuppliedFourteenSevenExcludedAt t := by
  have whole := same_supplied_k2_1191_zero_fourteen_one_survivor
    t L d time canonical minimal palindrome W e g flat low incoming
    growing later profile prefix1191
  exact ⟨whole,same_supplied_fourteen_seven_excluded t time whole.2⟩

end Direct196Nongrowth.TwoEntry1191ZeroFourteenSevenExcluded
