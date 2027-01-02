import P196.Direct196Nongrowth.TwoEntry1191ZeroFourteenSevenExcluded

/-!
SOURCE_ONLY_UNCOMPILED.
The SAME surviving earlier P12/16/10/18 row is retained with the whole
preceding result. Its actual Q6/8/5/9 image has two genuine predecessor
width modes. The growing-head15 mode keeps both second2/second11 aliases
and the complete correlated third/fourth and incoming-head7 ports.
The fifth equation retains the actual reflected fourth/fifth outlets;
no return, occurrence, uniform iteration or branch exclusion is asserted.
-/
namespace Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStep
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStepPrevious
open Direct196Nongrowth.ThreeEntryElevenCountZeroCanonicalEntry
open Direct196Nongrowth.TwoEntry1191ZeroFourteenFirst
open Direct196Nongrowth.TwoEntry1191ZeroFourteenTen
open Direct196Nongrowth.TwoEntry1191ZeroFourteenOneSurvivor
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSevenExcluded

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

private theorem actual_fifteen_flat_previous
    (r : Nat) (positive : 0<r) (head : ActualHead r=15) :
    Admissible (ActualWidth (r-1)) (ActualColumns (r-1)) ∧
    ActualWidth (r-1)=ActualWidth r ∧ ActualGrowth (r-1)=0 ∧
    (∀ j, nextColumns (ActualColumns (r-1)) (ActualWidth (r-1)) j=
      ActualColumns r j) ∧
    ActualHead (r-1)=7 ∧ carry (ActualColumns (r-1)) 1=0 ∧
    carry (ActualColumns (r-1)) (ActualWidth (r-1)-1)=1 := by
  obtain ⟨_clock,ad,map,widthRaw⟩ := actual_previous r positive
  let q := ActualColumns (r-1)
  let K := ActualWidth (r-1)
  have flat : carry q K=0 := by
    apply Classical.byContradiction
    intro nonzero
    have bit : carry q K≤1 :=
      carry_bounded q K ad.2.2.1 K (Nat.le_refl K)
    have growing : carry q K=1 := by omega
    have zero := actual_grow_cell q K 0 15 ad ad.1 growing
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
  have zero := actual_flat_cell q K 0 15 ad ad.1 flat
    ((map 0).trans head)
  have initial : carry q 0=0 := rfl
  have ports : q 0=7 ∧ carry q 1=0 ∧ carry q (K-1)=1 := by
    have a := zero.aBound
    have b := zero.hiNextBound
    have ordinary := zero.ordinary
    have reflected := zero.reflected
    have emitted := zero.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial]
      at ordinary reflected emitted
    omega
  exact ⟨ad,width,flat,map,ports.1,ports.2.1,ports.2.2⟩

def GrowingFifteenPreviousAt (u : Nat) : Prop :=
  let H := ActualColumns (u-7)
  let A := ActualColumns (u-8)
  let K := ActualWidth (u-7)
  let alpha := carry H (K-1)
  let beta := carry H (K-2)
  let gamma := carry H (K-3)
  let delta := carry H (K-4)
  7≤K ∧ Admissible K H ∧
  K+1=ActualWidth (u-5) ∧ carry H K=1 ∧
  (∀ j, nextColumns H K j=ActualColumns (u-6) j) ∧
  H 0=15 ∧ H 1=2+9*alpha ∧ carry H 2=alpha ∧
  H 2=3+9*beta ∧ carry H 3=beta ∧
  H 3=6+9*gamma ∧ carry H 4=gamma ∧
  (ActualColumns (u-6) 4+gamma=(H 4+gamma)%10+6+delta ∧
    delta=(H 4+carry H (K-5))/10 ∧
    carry H 5=(H 4+gamma)/10) ∧
  ActualWidth (u-8)=K ∧ Admissible K A ∧ carry A K=0 ∧
  (∀ j, nextColumns A K j=H j) ∧
  A 0=7 ∧ carry A 1=0 ∧ carry A (K-1)=1 ∧
  A 1=11+4*alpha ∧ carry A 2=1 ∧ carry A (K-2)=alpha ∧
  A 2=1+10*alpha+4*beta ∧ carry A 3=alpha ∧
  carry A (K-3)=beta ∧ carry A 4=beta ∧
  ((alpha=0 ∧ A 3=3+10*beta+4*gamma ∧ carry A (K-4)=gamma) ∨
   (alpha=1 ∧ A 3=2+10*beta+5*gamma ∧ carry A (K-4)+gamma=1))

def TwelveSixteenHistoryAt (u : Nat) : Prop :=
  let P := ActualColumns (u-5)
  let Q := ActualColumns (u-6)
  let H := ActualColumns (u-7)
  let J := ActualWidth (u-5)
  let K := ActualWidth (u-7)
  6≤J ∧ ActualWidth (u-6)=J ∧ Admissible J Q ∧ carry Q J=0 ∧
  (∀ j, nextColumns Q J j=P j) ∧
  Q 0=6 ∧ Q 1=8 ∧ Q 2=5 ∧ Q 3=9 ∧
  carry Q 1=0 ∧ carry Q 2=0 ∧ carry Q 3=0 ∧ carry Q 4=0 ∧
  carry Q (J-1)=0 ∧ carry Q (J-2)=0 ∧
  carry Q (J-3)=0 ∧ carry Q (J-4)=0 ∧
  Q 4≤9 ∧ carry Q 5=0 ∧ P 4=2*Q 4+carry Q (J-5) ∧
  ((K=J ∧ Admissible K H ∧ carry H K=0 ∧
      (∀ j, nextColumns H K j=Q j) ∧
      H 0=3 ∧ H 1=4 ∧ H 2=2 ∧
      carry H 1=0 ∧ carry H 2=0 ∧ carry H 3=0 ∧
      carry H (K-1)=0 ∧ carry H (K-2)=0 ∧
      carry H (K-3)=1 ∧ carry H (K-4)=1 ∧
      ((H 3=9 ∧ carry H 4=0) ∨ (H 3=14 ∧ carry H 4=1))) ∨
    GrowingFifteenPreviousAt u)

def FourteenSixteenImageAt (u : Nat) : Prop :=
  FourteenOneSixteenAt u ∧
  (ActualColumns (u-2) 1=1 → TwelveSixteenHistoryAt u)

private theorem actual_twelve_sixteen_history
    (u : Nat) (time : 9≤u) (held : TwelveOneEarlierAt u)
    (second : ActualColumns (u-5) 1=16) :
    TwelveSixteenHistoryAt u := by
  let P := ActualColumns (u-5)
  let Q := ActualColumns (u-6)
  let H := ActualColumns (u-7)
  let A := ActualColumns (u-8)
  let J := ActualWidth (u-5)
  let K := ActualWidth (u-7)
  let alpha := carry H (K-1)
  let beta := carry H (K-2)
  let gamma := carry H (K-3)
  let delta := carry H (K-4)
  change P 1=16 at second
  have selected := held.sixteen_survivor second
  have pThird : P 2=10 := selected.2.2.1
  have pFourth : P 3=18 := selected.2.2.2.1
  have room : 6≤J := by
    have target := held.target_room
    have width := held.source_width
    omega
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
  have qOne := actual_flat_cell Q J 1 16 qAd (by omega) qFlat
    ((qMap 1).trans second)
  have qTwo := actual_flat_cell Q J 2 10 qAd (by omega) qFlat
    ((qMap 2).trans pThird)
  have qThree := actual_flat_cell Q J 3 18 qAd (by omega) qFlat
    ((qMap 3).trans pFourth)
  have qFour := actual_flat_cell Q J 4 (P 4) qAd (by omega) qFlat (qMap 4)
  have qSecond :
      Q 1=8 ∧ carry Q 2=0 ∧ carry Q (J-2)=0 := by
    have a := qOne.aBound
    have next := qOne.hiNextBound
    have ordinary := qOne.ordinary
    have reflected := qOne.reflected
    have emitted := qOne.emitted
    omega
  have qThird :
      Q 2=5 ∧ carry Q 3=0 ∧ carry Q (J-3)=0 := by
    have a := qTwo.aBound
    have next := qTwo.hiNextBound
    have ordinary := qTwo.ordinary
    have reflected := qTwo.reflected
    have emitted := qTwo.emitted
    omega
  have qFourth :
      Q 3=9 ∧ carry Q 4=0 ∧ carry Q (J-4)=0 := by
    have a := qThree.aBound
    have next := qThree.hiNextBound
    have ordinary := qThree.ordinary
    have reflected := qThree.reflected
    have emitted := qThree.emitted
    omega
  have qFifth :
      Q 4≤9 ∧ carry Q 5=0 ∧ P 4=2*Q 4+carry Q (J-5) := by
    have a := qFour.aBound
    have next := qFour.hiNextBound
    have ordinary := qFour.ordinary
    have reflected := qFour.reflected
    have emitted := qFour.emitted
    omega
  refine ⟨room,qWidth,qAd,qFlat,qMap,qHead,qSecond.1,qThird.1,qFourth.1,
    qLowOne,qSecond.2.1,qThird.2.1,qFourth.2.1,qHighOne,
    qSecond.2.2,qThird.2.2,qFourth.2.2,qFifth.1,qFifth.2.1,
    qFifth.2.2,?_⟩

  obtain ⟨_hClock,hAd,hMap,hWidthRaw⟩ :=
    actual_previous (u-6) (by omega)
  have hIndex : (u-6)-1=u-7 := by omega
  rw [hIndex] at hAd hMap hWidthRaw
  rw [qWidth] at hWidthRaw
  change Admissible K H at hAd
  change (∀ j, nextColumns H K j=Q j) at hMap
  have hInitial : carry H 0=0 := rfl
  by_cases hFlat : carry H K=0
  · have hWidth : K=J := by
      have equal : J=K := by
        simpa only [nextWidth,hFlat,if_true] using hWidthRaw
      exact equal.symm
    have zero := actual_flat_cell H K 0 6 hAd (by omega) hFlat
      ((hMap 0).trans qHead)
    have one := actual_flat_cell H K 1 8 hAd (by omega) hFlat
      ((hMap 1).trans qSecond.1)
    have two := actual_flat_cell H K 2 5 hAd (by omega) hFlat
      ((hMap 2).trans qThird.1)
    have three := actual_flat_cell H K 3 9 hAd (by omega) hFlat
      ((hMap 3).trans qFourth.1)
    have headPorts :
        H 0=3 ∧ carry H 1=0 ∧ carry H (K-1)=0 := by
      have a := zero.aBound
      have next := zero.hiNextBound
      have ordinary := zero.ordinary
      have reflected := zero.reflected
      have emitted := zero.emitted
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,hInitial]
        at ordinary reflected emitted
      omega
    have secondPorts :
        H 1=4 ∧ carry H 2=0 ∧ carry H (K-2)=0 := by
      have a := one.aBound
      have next := one.hiNextBound
      have ordinary := one.ordinary
      have reflected := one.reflected
      have emitted := one.emitted
      omega
    have thirdPorts :
        H 2=2 ∧ carry H 3=0 ∧ carry H (K-3)=1 := by
      have a := two.aBound
      have next := two.hiNextBound
      have ordinary := two.ordinary
      have reflected := two.reflected
      have emitted := two.emitted
      omega
    have fourthPorts :
        carry H (K-4)=1 ∧
        ((H 3=9 ∧ carry H 4=0) ∨ (H 3=14 ∧ carry H 4=1)) := by
      have a := three.aBound
      have next := three.hiNextBound
      have ordinary := three.ordinary
      have reflected := three.reflected
      have emitted := three.emitted
      omega
    exact Or.inl ⟨hWidth,hAd,hFlat,hMap,headPorts.1,secondPorts.1,
      thirdPorts.1,headPorts.2.1,secondPorts.2.1,thirdPorts.2.1,
      headPorts.2.2,secondPorts.2.2,thirdPorts.2.2,
      fourthPorts.1,fourthPorts.2⟩
  · have endBit : carry H K≤1 :=
      carry_bounded H K hAd.2.2.1 K (Nat.le_refl K)
    have hGrowing : carry H K=1 := by omega
    have hWidth : K+1=J := by
      have equal : J=K+1 := by
        simpa only [nextWidth,hFlat,if_false] using hWidthRaw
      exact equal.symm
    have initialRoom : 5≤K := by omega
    have zero := actual_grow_cell H K 0 6 hAd (by omega) hGrowing
      ((hMap 0).trans qHead)
    have one := actual_grow_cell H K 1 8 hAd (by omega) hGrowing
      ((hMap 1).trans qSecond.1)
    have two := actual_grow_cell H K 2 5 hAd (by omega) hGrowing
      ((hMap 2).trans qThird.1)
    have three := actual_grow_cell H K 3 9 hAd (by omega) hGrowing
      ((hMap 3).trans qFourth.1)
    have terminal : extended H K K=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,hGrowing]
    have hHead :
        H 0=15 ∧ carry H 1=1 ∧ extended H K (K-1)=5+alpha := by
      have a := zero.aBound
      have next := zero.hiNextBound
      have ordinary := zero.ordinary
      have reflected := zero.reflected
      have delayed := zero.delayed
      have emitted := zero.emitted
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,hInitial]
        at ordinary reflected delayed emitted
      omega
    have hSecond :
        H 1=2+9*alpha ∧ carry H 2=alpha ∧
        extended H K (K-2)+alpha=2+beta := by
      have a := one.aBound
      have inlet := one.hiBound
      have next := one.hiNextBound
      have ordinary := one.ordinary
      have reflected := one.reflected
      have delayed := one.delayed
      have emitted := one.emitted
      omega
    have hThird :
        H 2=3+9*beta ∧ carry H 3=beta ∧
        extended H K (K-3)+beta=3+gamma := by
      have a := two.aBound
      have inlet := two.hiBound
      have next := two.hiNextBound
      have ordinary := two.ordinary
      have reflected := two.reflected
      have delayed := two.delayed
      have emitted := two.emitted
      omega
    have hFourth :
        H 3=6+9*gamma ∧ carry H 4=gamma ∧
        extended H K (K-4)+gamma=6+delta := by
      have a := three.aBound
      have inlet := three.hiBound
      have next := three.hiNextBound
      have ordinary := three.ordinary
      have reflected := three.reflected
      have delayed := three.delayed
      have emitted := three.emitted
      omega
    have alphaBit : alpha≤1 := one.hiBound
    have betaBit : beta≤1 := two.hiBound
    have gammaBit : gamma≤1 := three.hiBound
    have hRoom : 7≤K := by
      apply Classical.byContradiction
      intro small
      have widths : K=5 ∨ K=6 := by omega
      rcases widths with five | six
      · have mirror := hAd.2.2.2.1 1 (by omega)
        have index : K-1-1=3 := by omega
        rw [index] at mirror
        omega
      · have mirror := hAd.2.2.2.1 2 (by omega)
        have index : K-1-2=3 := by omega
        rw [index] at mirror
        omega
    have four := actual_grow_cell H K 4 (Q 4) hAd (by omega) hGrowing
      (hMap 4)
    have hFifth :
        Q 4+gamma=(H 4+gamma)%10+6+delta ∧
        delta=(H 4+carry H (K-5))/10 ∧
        carry H 5=(H 4+gamma)/10 := by
      have ordinary := four.ordinary
      have reflected := four.reflected
      have emitted := four.emitted
      rw [hFourth.2.1] at ordinary emitted
      omega

    /- A(u-8) is the actual incoming flat head7 row of H(u-7).
       Its complete Admissible record retains every true-center condition. -/
    obtain ⟨aAd,aWidth,aFlat,aMap,aHead,aLowOne,aHighOne⟩ :=
      actual_fifteen_flat_previous (u-7) (by omega) hHead.1
    have aIndex : (u-7)-1=u-8 := by omega
    rw [aIndex] at aAd aWidth aFlat aMap aHead aLowOne aHighOne
    change Admissible (ActualWidth (u-8)) A at aAd
    change ActualWidth (u-8)=K at aWidth
    change carry A (ActualWidth (u-8))=0 at aFlat
    change (∀ j, nextColumns A (ActualWidth (u-8)) j=H j) at aMap
    change A 0=7 at aHead
    change carry A 1=0 at aLowOne
    change carry A (ActualWidth (u-8)-1)=1 at aHighOne
    rw [aWidth] at aAd aFlat aMap aHighOne
    have aOne := actual_flat_cell A K 1 (H 1) aAd (by omega) aFlat (aMap 1)
    have aTwo := actual_flat_cell A K 2 (H 2) aAd (by omega) aFlat (aMap 2)
    have aThree := actual_flat_cell A K 3 (H 3) aAd (by omega) aFlat (aMap 3)
    have aSecond :
        A 1=11+4*alpha ∧ carry A 2=1 ∧ carry A (K-2)=alpha := by
      have a := aOne.aBound
      have next := aOne.hiNextBound
      have ordinary := aOne.ordinary
      have reflected := aOne.reflected
      have emitted := aOne.emitted
      omega
    have aThird :
        A 2=1+10*alpha+4*beta ∧ carry A 3=alpha ∧
        carry A (K-3)=beta := by
      have a := aTwo.aBound
      have next := aTwo.hiNextBound
      have ordinary := aTwo.ordinary
      have reflected := aTwo.reflected
      have emitted := aTwo.emitted
      omega
    have aFourth :
        carry A 4=beta ∧
        ((alpha=0 ∧ A 3=3+10*beta+4*gamma ∧ carry A (K-4)=gamma) ∨
         (alpha=1 ∧ A 3=2+10*beta+5*gamma ∧ carry A (K-4)+gamma=1)) := by
      have a := aThree.aBound
      have next := aThree.hiNextBound
      have ordinary := aThree.ordinary
      have reflected := aThree.reflected
      have emitted := aThree.emitted
      omega
    exact Or.inr ⟨hRoom,hAd,hWidth,hGrowing,hMap,hHead.1,
      hSecond.1,hSecond.2.1,hThird.1,hThird.2.1,
      hFourth.1,hFourth.2.1,hFifth,
      aWidth,aAd,aFlat,aMap,aHead,aLowOne,aHighOne,
      aSecond.1,aSecond.2.1,aSecond.2.2,
      aThird.1,aThird.2.1,aThird.2.2,aFourth.1,aFourth.2⟩

theorem same_growing_fourteen_sixteen_image
    (u : Nat) (time : 9≤u) (held : FourteenOneSixteenAt u) :
    FourteenSixteenImageAt u := by
  refine ⟨held,?_⟩
  intro secondOne
  have ports := held.1.2 secondOne
  have sixteen := (held.2 secondOne).1
  exact actual_twelve_sixteen_history u time ports sixteen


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


def SuppliedFourteenSixteenImageAt (t : Nat) : Prop :=
  ∀ (r count s b : Nat),
    t-6=r+4*count → count=0 → r=s+1 → b+1=s →
    FiveStepPreviousAt b s →
    FiveStepPreviousAt b s ∧ b-3=t-11 ∧
      (UGrowingFourteenAt (b-3) → FourteenSixteenImageAt (b-3))

theorem same_supplied_fourteen_sixteen_image
    (t : Nat) (time : 110≤t) (previous : SuppliedFourteenSevenExcludedAt t) :
    SuppliedFourteenSixteenImageAt t := by
  intro r count s b clock zero origin earlier held
  have joined := previous r count s b clock zero origin earlier held
  have actualClock : b-3=t-11 := joined.2.1
  have earlierRoom : 9≤b-3 := by omega
  refine ⟨joined.1,actualClock,?_⟩
  intro growing
  exact same_growing_fourteen_sixteen_image (b-3) earlierRoom
    (joined.2.2 growing)

theorem same_supplied_k2_1191_zero_fourteen_sixteen_image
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
    (((((IncomingEntryProfiledRun t L 2 W d e g ∧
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
      ∧ (columnSum g W 3=0 → ActualUPreviousAt t W w g)) ∧ SuppliedFourteenFirstAt t) ∧ SuppliedFourteenTenAt t) ∧ SuppliedFourteenOneSurvivorAt t) ∧ SuppliedFourteenSevenExcludedAt t) ∧ SuppliedFourteenSixteenImageAt t := by
  have whole := same_supplied_k2_1191_zero_fourteen_seven_excluded
    t L d time canonical minimal palindrome W e g flat low incoming
    growing later profile prefix1191
  exact ⟨whole,same_supplied_fourteen_sixteen_image t time whole.2⟩

end Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage
