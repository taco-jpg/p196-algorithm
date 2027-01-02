import P196.Direct196Nongrowth.TwoEntry1191ZeroFourteenTen

/-!
SOURCE_ONLY_UNCOMPILED.
The SAME second1 arm retains the whole preceding result first.
The earlier actual head12/second16/reflected-second0 configuration is
excluded by its three genuine incoming maps. Both growing-head15
second2/second11 alternatives are rejected using their actual third-cell
delays before the flat-head3 route is selected. No unconditional earlier
three-step return or uniform iteration is asserted.
-/
namespace Direct196Nongrowth.TwoEntry1191ZeroFourteenOneSurvivor

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStep
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStepPrevious
open Direct196Nongrowth.ThreeEntryElevenCountZeroCanonicalEntry
open Direct196Nongrowth.TwoEntry1191ZeroFourteenFirst
open Direct196Nongrowth.TwoEntry1191ZeroFourteenTen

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

private theorem actual_twelve_sixteen_one_impossible
    (r : Nat) (time : 3≤r) (room : 6≤ActualWidth r)
    (head : ActualHead r=12)
    (second : ActualColumns r 1=16)
    (third : ActualColumns r 2=1)
    (fourth : ActualColumns r 3=9 ∨ ActualColumns r 3=18) : False := by
  let P := ActualColumns r
  let Q := ActualColumns (r-1)
  let H := ActualColumns (r-2)
  let G := ActualColumns (r-3)
  let J := ActualWidth r
  change P 1=16 at second
  change P 2=1 at third
  change P 3=9 ∨ P 3=18 at fourth
  change 6≤J at room

  /- Q(r-1) -> P(r), equal width J, is the actual flat image.
     The coefficient9 mode at Q3 is retained in the resulting upper bound. -/
  obtain ⟨qAd,qWidth,qFlat,qMap,qHead,qLowOne,qHighOne⟩ :=
    actual_twelve_flat_previous r (by omega) head
  change Admissible (ActualWidth (r-1)) Q at qAd
  change ActualWidth (r-1)=J at qWidth
  change carry Q (ActualWidth (r-1))=0 at qFlat
  change (∀ j, nextColumns Q (ActualWidth (r-1)) j=P j) at qMap
  change Q 0=6 at qHead
  change carry Q 1=0 at qLowOne
  change carry Q (ActualWidth (r-1)-1)=0 at qHighOne
  rw [qWidth] at qAd qFlat qMap qHighOne
  have qOne := actual_flat_cell Q J 1 16 qAd (by omega) qFlat
    ((qMap 1).trans second)
  have qTwo := actual_flat_cell Q J 2 1 qAd (by omega) qFlat
    ((qMap 2).trans third)
  have qThree := actual_flat_cell Q J 3 (P 3) qAd (by omega) qFlat
    (qMap 3)
  have qSecond :
      Q 1=8 ∧ carry Q 2=0 ∧ carry Q (J-2)=0 := by
    have a := qOne.aBound
    have next := qOne.hiNextBound
    have ordinary := qOne.ordinary
    have reflected := qOne.reflected
    have emitted := qOne.emitted
    omega
  have qThird :
      Q 2=0 ∧ carry Q 3=0 ∧ carry Q (J-3)=1 := by
    have a := qTwo.aBound
    have next := qTwo.hiNextBound
    have ordinary := qTwo.ordinary
    have reflected := qTwo.reflected
    have emitted := qTwo.emitted
    omega
  have qFourth :
      P 3=9 ∧ (Q 3=9 ∨ Q 3=14) ∧ carry Q (J-4)=1 := by
    have a := qThree.aBound
    have next := qThree.hiNextBound
    have ordinary := qThree.ordinary
    have reflected := qThree.reflected
    have emitted := qThree.emitted
    omega

  /- H(r-2) -> Q(r-1). A growing source has head15. Its second2
     and second11 modes have genuine third delays at least2 and at least1,
     respectively. Each is incompatible with this SAME Q2=0. -/
  obtain ⟨_hClock,hAd,hMap,hWidthRaw⟩ :=
    actual_previous (r-1) (by omega)
  have hIndex : (r-1)-1=r-2 := by omega
  rw [hIndex] at hAd hMap hWidthRaw
  rw [qWidth] at hWidthRaw
  change Admissible (ActualWidth (r-2)) H at hAd
  change (∀ j, nextColumns H (ActualWidth (r-2)) j=Q j) at hMap
  have hFlat : carry H (ActualWidth (r-2))=0 := by
    apply Classical.byContradiction
    intro nonzero
    have bit : carry H (ActualWidth (r-2))≤1 :=
      carry_bounded H (ActualWidth (r-2)) hAd.2.2.1
        (ActualWidth (r-2)) (Nat.le_refl _)
    have growing : carry H (ActualWidth (r-2))=1 := by omega
    have width : J=ActualWidth (r-2)+1 := by
      simpa only [nextWidth,nonzero,if_false] using hWidthRaw
    have zero := actual_grow_cell H (ActualWidth (r-2)) 0 6
      hAd (by omega) growing ((hMap 0).trans qHead)
    have one := actual_grow_cell H (ActualWidth (r-2)) 1 8
      hAd (by omega) growing ((hMap 1).trans qSecond.1)
    have two := actual_grow_cell H (ActualWidth (r-2)) 2 0
      hAd (by omega) growing ((hMap 2).trans qThird.1)
    have initial : carry H 0=0 := rfl
    have terminal :
        extended H (ActualWidth (r-2)) (ActualWidth (r-2))=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    have headPorts :
        H 0=15 ∧ carry H 1=1 ∧
        extended H (ActualWidth (r-2)) (ActualWidth (r-2)-1)=
          5+carry H (ActualWidth (r-2)-1) := by
      have a := zero.aBound
      have next := zero.hiNextBound
      have ordinary := zero.ordinary
      have reflected := zero.reflected
      have delayed := zero.delayed
      have emitted := zero.emitted
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial]
        at ordinary reflected delayed emitted
      omega
    have secondModes :
        (H 1=2 ∧ carry H 2=0 ∧
          carry H (ActualWidth (r-2)-1)=0 ∧
          extended H (ActualWidth (r-2)) (ActualWidth (r-2)-2)=
            2+carry H (ActualWidth (r-2)-2)) ∨
        (H 1=11 ∧ carry H 2=1 ∧
          carry H (ActualWidth (r-2)-1)=1 ∧
          extended H (ActualWidth (r-2)) (ActualWidth (r-2)-2)=
            1+carry H (ActualWidth (r-2)-2)) := by
      have a := one.aBound
      have inlet := one.hiBound
      have next := one.hiNextBound
      have ordinary := one.ordinary
      have reflected := one.reflected
      have delayed := one.delayed
      have emitted := one.emitted
      omega
    have emitted := two.emitted
    rcases secondModes with atTwo | atEleven
    · omega
    · omega
  have hWidth : ActualWidth (r-2)=J := by
    have equal : J=ActualWidth (r-2) := by
      simpa only [nextWidth,hFlat,if_true] using hWidthRaw
    exact equal.symm
  rw [hWidth] at hAd hMap hFlat
  have hZero := actual_flat_cell H J 0 6 hAd (by omega) hFlat
    ((hMap 0).trans qHead)
  have hOne := actual_flat_cell H J 1 8 hAd (by omega) hFlat
    ((hMap 1).trans qSecond.1)
  have hTwo := actual_flat_cell H J 2 0 hAd (by omega) hFlat
    ((hMap 2).trans qThird.1)
  have hThree := actual_flat_cell H J 3 (Q 3) hAd (by omega) hFlat
    (hMap 3)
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
      H 1=4 ∧ carry H 2=0 ∧ carry H (J-2)=0 := by
    have a := hOne.aBound
    have next := hOne.hiNextBound
    have ordinary := hOne.ordinary
    have reflected := hOne.reflected
    have emitted := hOne.emitted
    omega
  have hThird :
      H 2=0 ∧ carry H 3=0 ∧ carry H (J-3)=0 := by
    have a := hTwo.aBound
    have next := hTwo.hiNextBound
    have ordinary := hTwo.ordinary
    have reflected := hTwo.reflected
    have emitted := hTwo.emitted
    omega

  /- G(r-3) -> H(r-2). The flat route would require the actual
     head1/second12 profile, contrary to the existing public head1 bound.
     The growing head12 route retains the true third coefficient9 alias. -/
  obtain ⟨_gClock,gAd,gMap,gWidthRaw⟩ :=
    actual_previous (r-2) (by omega)
  have gIndex : (r-2)-1=r-3 := by omega
  rw [gIndex] at gAd gMap gWidthRaw
  rw [hWidth] at gWidthRaw
  change Admissible (ActualWidth (r-3)) G at gAd
  change (∀ j, nextColumns G (ActualWidth (r-3)) j=H j) at gMap
  have gNotFlat : carry G (ActualWidth (r-3))≠0 := by
    intro flat
    have width : ActualWidth (r-3)=J := by
      have equal : J=ActualWidth (r-3) := by
        simpa only [nextWidth,flat,if_true] using gWidthRaw
      exact equal.symm
    have zero := actual_flat_cell G (ActualWidth (r-3)) 0 3
      gAd (by omega) flat ((gMap 0).trans hHead.1)
    have one := actual_flat_cell G (ActualWidth (r-3)) 1 4
      gAd (by omega) flat ((gMap 1).trans hSecond.1)
    have initial : carry G 0=0 := rfl
    have headPorts :
        G 0=1 ∧ carry G 1=0 ∧
        carry G (ActualWidth (r-3)-1)=1 := by
      have a := zero.aBound
      have next := zero.hiNextBound
      have ordinary := zero.ordinary
      have reflected := zero.reflected
      have emitted := zero.emitted
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial]
        at ordinary reflected emitted
      omega
    have upper : G 1≤10 :=
      actual_one_second_upper (r-3) (by omega) headPorts.1
    have a := one.aBound
    have next := one.hiNextBound
    have ordinary := one.ordinary
    have reflected := one.reflected
    have emitted := one.emitted
    omega
  have gBit : carry G (ActualWidth (r-3))≤1 :=
    carry_bounded G (ActualWidth (r-3)) gAd.2.2.1
      (ActualWidth (r-3)) (Nat.le_refl _)
  have gGrowing : carry G (ActualWidth (r-3))=1 := by omega
  have gWidth : ActualWidth (r-3)+1=J := by
    have equal : J=ActualWidth (r-3)+1 := by
      simpa only [nextWidth,gNotFlat,if_false] using gWidthRaw
    exact equal.symm
  have gZero := actual_grow_cell G (ActualWidth (r-3)) 0 3
    gAd (by omega) gGrowing ((gMap 0).trans hHead.1)
  have gOne := actual_grow_cell G (ActualWidth (r-3)) 1 4
    gAd (by omega) gGrowing ((gMap 1).trans hSecond.1)
  have gTwo := actual_grow_cell G (ActualWidth (r-3)) 2 0
    gAd (by omega) gGrowing ((gMap 2).trans hThird.1)
  have gThree := actual_grow_cell G (ActualWidth (r-3)) 3 (H 3)
    gAd (by omega) gGrowing (gMap 3)
  have gInitial : carry G 0=0 := rfl
  have gTerminal :
      extended G (ActualWidth (r-3)) (ActualWidth (r-3))=1 := by
    simp only [extended,Nat.lt_irrefl,if_false,gGrowing]
  have gHead :
      G 0=12 ∧ carry G 1=1 ∧
      extended G (ActualWidth (r-3)) (ActualWidth (r-3)-1)=
        2+carry G (ActualWidth (r-3)-1) := by
    have a := gZero.aBound
    have next := gZero.hiNextBound
    have ordinary := gZero.ordinary
    have reflected := gZero.reflected
    have delayed := gZero.delayed
    have emitted := gZero.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,gInitial]
      at ordinary reflected delayed emitted
    omega
  have gSecond :
      (G 1=1 ∧ carry G 2=0 ∧
        carry G (ActualWidth (r-3)-1)=0 ∧
        extended G (ActualWidth (r-3)) (ActualWidth (r-3)-2)=
          1+carry G (ActualWidth (r-3)-2)) ∨
      (G 1=10 ∧ carry G 2=1 ∧
        carry G (ActualWidth (r-3)-1)=1 ∧
        extended G (ActualWidth (r-3)) (ActualWidth (r-3)-2)=
          carry G (ActualWidth (r-3)-2)) := by
    have a := gOne.aBound
    have inlet := gOne.hiBound
    have next := gOne.hiNextBound
    have ordinary := gOne.ordinary
    have reflected := gOne.reflected
    have delayed := gOne.delayed
    have emitted := gOne.emitted
    omega
  have gThird :
      G 1=10 ∧ carry G (ActualWidth (r-3)-2)=0 ∧
      G 2=9 ∧ carry G 3=1 ∧
      carry G (ActualWidth (r-3)-3)=0 ∧
      extended G (ActualWidth (r-3)) (ActualWidth (r-3)-3)=9 := by
    have a := gTwo.aBound
    have next := gTwo.hiNextBound
    have ordinary := gTwo.ordinary
    have reflected := gTwo.reflected
    have delayed := gTwo.delayed
    have emitted := gTwo.emitted
    omega
  have hLower : 9≤H 3 := by
    have emitted := gThree.emitted
    omega
  have qEighteen : Q 3=18 := by
    have a := hThree.aBound
    have next := hThree.hiNextBound
    have ordinary := hThree.ordinary
    have reflected := hThree.reflected
    have emitted := hThree.emitted
    omega
  omega

structure TwelveOneEarlierAt (u : Nat) : Prop where
  target_room : 7≤ActualWidth (u-2)
  source_admissible :
    Admissible (ActualWidth (u-5)) (ActualColumns (u-5))
  source_width : ActualWidth (u-5)+1=ActualWidth (u-2)
  source_growing : ActualGrowth (u-5)=1
  source_map : ∀ j,
    nextColumns (ActualColumns (u-5)) (ActualWidth (u-5)) j=
      ActualColumns (u-4) j
  source_head : ActualHead (u-5)=12
  second_modes :
    (ActualColumns (u-5) 1=7 ∧ carry (ActualColumns (u-5)) 2=0 ∧
      carry (ActualColumns (u-5)) (ActualWidth (u-5)-1)=0) ∨
    (ActualColumns (u-5) 1=16 ∧ carry (ActualColumns (u-5)) 2=1 ∧
      carry (ActualColumns (u-5)) (ActualWidth (u-5)-1)=1)
  third :
    ActualColumns (u-5) 2=
      1+9*carry (ActualColumns (u-5)) (ActualWidth (u-5)-2)
  ordinary_third :
    carry (ActualColumns (u-5)) 3=
      carry (ActualColumns (u-5)) (ActualWidth (u-5)-2)
  fourth_modes :
    (ActualColumns (u-4) 3=10 ∧
      carry (ActualColumns (u-5)) (ActualWidth (u-5)-2)≤
        carry (ActualColumns (u-5)) (ActualWidth (u-5)-3) ∧
      ActualColumns (u-5) 3=
        9+9*carry (ActualColumns (u-5)) (ActualWidth (u-5)-3) ∧
      carry (ActualColumns (u-5)) 4=
        carry (ActualColumns (u-5)) (ActualWidth (u-5)-3) ∧
      (carry (ActualColumns (u-5)) (ActualWidth (u-5)-3)=0 →
        carry (ActualColumns (u-5)) (ActualWidth (u-5)-4)=0)) ∨
    (ActualColumns (u-4) 3=11 ∧
      carry (ActualColumns (u-5)) (ActualWidth (u-5)-2)=0 ∧
      carry (ActualColumns (u-5)) (ActualWidth (u-5)-3)=1 ∧
      ActualColumns (u-5) 3=9 ∧ carry (ActualColumns (u-5)) 4=0 ∧
      carry (ActualColumns (u-5)) (ActualWidth (u-5)-4)=1)
  sixteen_survivor :
    ActualColumns (u-5) 1=16 →
      carry (ActualColumns (u-5)) (ActualWidth (u-5)-2)=1 ∧
      carry (ActualColumns (u-5)) (ActualWidth (u-5)-3)=1 ∧
      ActualColumns (u-5) 2=10 ∧ ActualColumns (u-5) 3=18 ∧
      carry (ActualColumns (u-5)) 4=1 ∧
      (ActualColumns (u-2) 3=2 ∨ ActualColumns (u-2) 3=3)

def FourteenOneSurvivorAt (u : Nat) : Prop :=
  FourteenTenRestrictionAt u ∧
  (ActualColumns (u-2) 1=1 → TwelveOneEarlierAt u)

theorem same_growing_fourteen_one_survivor
    (u : Nat) (time : 8≤u) (held : FourteenTenRestrictionAt u) :
    FourteenOneSurvivorAt u := by
  refine ⟨held,?_⟩
  intro secondOne
  have already := held.1.2 secondOne
  obtain ⟨_oldTime,nRoom,rAd,_uWidth,_rGrowing,_rMap,rHead,_rLowOne,
    _uSecond,_uThird,_rSecond,_rThird,_rOrdinaryThree,_rOrdinaryFour,
    _betaBound,_gammaBound,_etaBound,rFourth⟩ := held.1.1
  let R := ActualColumns (u-2)
  let S := ActualColumns (u-3)
  let V := ActualColumns (u-4)
  let P := ActualColumns (u-5)
  let N := ActualWidth (u-2)
  let J := ActualWidth (u-5)
  change R 1=1 at secondOne
  have rSixteen : R 2=16 := already.1
  have gammaZero : carry R (N-3)=0 := already.2
  have fourthCases : R 3=2 ∨ R 3=3 ∨ R 3=7 := by
    rcases rFourth with zero | nine
    · omega
    · rcases nine.2 with first | second <;> omega
  have nRoomSeven : 7≤N := by
    apply Classical.byContradiction
    intro small
    have widths : N=4 ∨ N=5 ∨ N=6 := by omega
    rcases widths with four | five | six
    · have mirror := rAd.2.2.2.1 1 (by omega)
      have index : N-1-1=2 := by omega
      change R 1=R (N-1-1) at mirror
      rw [index] at mirror
      omega
    · have mirror := rAd.2.2.2.1 1 (by omega)
      have index : N-1-1=3 := by omega
      change R 1=R (N-1-1) at mirror
      rw [index] at mirror
      omega
    · have mirror := rAd.2.2.2.1 2 (by omega)
      have index : N-1-2=3 := by omega
      change R 2=R (N-1-2) at mirror
      rw [index] at mirror
      omega

  /- S at u-3 has width N. Its complete incoming image is supplied
     through canonical_fourteen_image, with bounded carry transport. -/
  obtain ⟨sWidth,sFlat,sHead,sHighOne⟩ :=
    actual_fourteen_flat_previous (u-2) (by omega) rHead
  have sIndex : (u-2)-1=u-3 := by omega
  rw [sIndex] at sWidth sFlat sHead sHighOne
  obtain ⟨_sClock,sAd,sMap,_sWidthRaw⟩ :=
    actual_previous (u-2) (by omega)
  rw [sIndex] at sAd sMap
  change ActualWidth (u-3)=N at sWidth
  change Admissible (ActualWidth (u-3)) S at sAd
  change (∀ j, nextColumns S (ActualWidth (u-3)) j=R j) at sMap
  change carry S (ActualWidth (u-3))=0 at sFlat
  change S 0=7 at sHead
  change carry S (ActualWidth (u-3)-1)=0 at sHighOne
  rw [sWidth] at sAd sMap sFlat sHighOne
  have sLowOne : carry S 1=0 := by
    change (S 0+carry S 0)/10=0
    rw [sHead]
    rfl
  have sOne := actual_flat_cell S N 1 1 sAd (by omega) sFlat
    ((sMap 1).trans secondOne)
  have sTwo := actual_flat_cell S N 2 (R 2) sAd (by omega) sFlat (sMap 2)
  have sThree := actual_flat_cell S N 3 (R 3) sAd (by omega) sFlat (sMap 3)
  have sSecond :
      S 1=0 ∧ carry S 2=0 ∧ carry S (N-2)=1 := by
    have a := sOne.aBound
    have b := sOne.hiNextBound
    have ordinary := sOne.ordinary
    have reflected := sOne.reflected
    have emitted := sOne.emitted
    omega
  have sThird :
      carry S 3=1 ∧
      ((R 2=7 ∧ S 2=13 ∧ carry S (N-3)=1) ∨
       (R 2=16 ∧ S 2=18 ∧ carry S (N-3)=0)) := by
    have a := sTwo.aBound
    have b := sTwo.hiNextBound
    have ordinary := sTwo.ordinary
    have reflected := sTwo.reflected
    have emitted := sTwo.emitted
    omega

  /- V at u-4 must be flat of the SAME width N.
     A growing predecessor of head7 has first delay at least6,
     incompatible with the actual S1=0. -/
  obtain ⟨_vClock,vAd,vMap,vWidthRaw⟩ :=
    actual_previous (u-3) (by omega)
  have vIndex : (u-3)-1=u-4 := by omega
  rw [vIndex] at vAd vMap vWidthRaw
  rw [sWidth] at vWidthRaw
  have vFlat : carry V (ActualWidth (u-4))=0 := by
    apply Classical.byContradiction
    intro notFlat
    have bit : carry V (ActualWidth (u-4))≤1 :=
      carry_bounded V (ActualWidth (u-4)) vAd.2.2.1
        (ActualWidth (u-4)) (Nat.le_refl _)
    have growing : carry V (ActualWidth (u-4))=1 := by omega
    have width : N=ActualWidth (u-4)+1 := by
      simpa only [nextWidth,notFlat,if_false] using vWidthRaw
    have zero := actual_grow_cell V (ActualWidth (u-4)) 0 7
      vAd (by omega) growing ((vMap 0).trans sHead)
    have one := actual_grow_cell V (ActualWidth (u-4)) 1 0
      vAd (by omega) growing ((vMap 1).trans sSecond.1)
    have initial : carry V 0=0 := rfl
    have terminal : extended V (ActualWidth (u-4)) (ActualWidth (u-4))=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    have a := zero.aBound
    have b := zero.hiNextBound
    have ordinary := zero.ordinary
    have reflected := zero.reflected
    have delayed := zero.delayed
    have emitted := zero.emitted
    have following := one.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial]
      at ordinary reflected delayed emitted
    omega
  have vWidth : ActualWidth (u-4)=N := by
    have equal : N=ActualWidth (u-4) := by
      simpa only [nextWidth,vFlat,if_true] using vWidthRaw
    exact equal.symm
  change Admissible (ActualWidth (u-4)) V at vAd
  change (∀ j, nextColumns V (ActualWidth (u-4)) j=S j) at vMap
  rw [vWidth] at vAd vMap vFlat
  have vZero := actual_flat_cell V N 0 7 vAd (by omega) vFlat
    ((vMap 0).trans sHead)
  have vOne := actual_flat_cell V N 1 0 vAd (by omega) vFlat
    ((vMap 1).trans sSecond.1)
  have vTwo := actual_flat_cell V N 2 (S 2) vAd (by omega) vFlat (vMap 2)
  have vThree := actual_flat_cell V N 3 (S 3) vAd (by omega) vFlat (vMap 3)
  have vInitial : carry V 0=0 := rfl
  have vHead :
      V 0=3 ∧ carry V 1=0 ∧ carry V (N-1)=1 := by
    have a := vZero.aBound
    have b := vZero.hiNextBound
    have ordinary := vZero.ordinary
    have reflected := vZero.reflected
    have emitted := vZero.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,vInitial]
      at ordinary reflected emitted
    omega
  have vSecond :
      V 1=10 ∧ carry V 2=1 ∧ carry V (N-2)=0 := by
    have a := vOne.aBound
    have b := vOne.hiNextBound
    have ordinary := vOne.ordinary
    have reflected := vOne.reflected
    have emitted := vOne.emitted
    omega
  have vThird :
      carry V 3=0 ∧
      ((R 2=7 ∧ V 2=6 ∧ carry V (N-3)=0) ∨
       (R 2=16 ∧ V 2=8 ∧ carry V (N-3)=1)) := by
    have a := vTwo.aBound
    have b := vTwo.hiNextBound
    have ordinary := vTwo.ordinary
    have reflected := vTwo.reflected
    have emitted := vTwo.emitted
    omega

  /- P at u-5 has width J. Its flat mode would be actual head1/second15,
     excluded by the original generic actual196_outer_one_tail theorem.
     Consequently J+1=N and all four growing cells have source room. -/
  obtain ⟨_pClock,pAd,pMap,pWidthRaw⟩ :=
    actual_previous (u-4) (by omega)
  have pIndex : (u-4)-1=u-5 := by omega
  rw [pIndex] at pAd pMap pWidthRaw
  rw [vWidth] at pWidthRaw
  change Admissible J P at pAd
  change (∀ j, nextColumns P J j=V j) at pMap
  have pNotFlat : carry P J≠0 := by
    intro flat
    have width : J=N := by
      have equal : N=J := by
        simpa only [nextWidth,flat,if_true] using pWidthRaw
      exact equal.symm
    have zero := actual_flat_cell P J 0 3 pAd (by omega) flat
      ((pMap 0).trans vHead.1)
    have one := actual_flat_cell P J 1 10 pAd (by omega) flat
      ((pMap 1).trans vSecond.1)
    have initial : carry P 0=0 := rfl
    have headPorts : P 0=1 ∧ carry P 1=0 ∧ carry P (J-1)=1 := by
      have a := zero.aBound
      have b := zero.hiNextBound
      have ordinary := zero.ordinary
      have reflected := zero.reflected
      have emitted := zero.emitted
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial]
        at ordinary reflected emitted
      omega
    have upper : P 1≤10 :=
      actual_one_second_upper (u-5) (by change 2≤J; omega) headPorts.1
    have a := one.aBound
    have b := one.hiNextBound
    have ordinary := one.ordinary
    have reflected := one.reflected
    have emitted := one.emitted
    omega
  have pBit : carry P J≤1 :=
    carry_bounded P J pAd.2.2.1 J (Nat.le_refl J)
  have pGrowing : carry P J=1 := by omega
  have pWidth : J+1=N := by
    have equal : N=J+1 := by
      simpa only [nextWidth,pNotFlat,if_false] using pWidthRaw
    exact equal.symm
  have pRoom : 6≤J := by omega
  have pZero := actual_grow_cell P J 0 3 pAd (by omega) pGrowing
    ((pMap 0).trans vHead.1)
  have pOne := actual_grow_cell P J 1 10 pAd (by omega) pGrowing
    ((pMap 1).trans vSecond.1)
  have pTwo := actual_grow_cell P J 2 (V 2) pAd (by omega) pGrowing (pMap 2)
  have pThree := actual_grow_cell P J 3 (V 3) pAd (by omega) pGrowing (pMap 3)
  have pInitial : carry P 0=0 := rfl
  have pTerminal : extended P J J=1 := by
    simp only [extended,Nat.lt_irrefl,if_false,pGrowing]
  have pHead :
      P 0=12 ∧ carry P 1=1 ∧
      extended P J (J-1)=2+carry P (J-1) := by
    have a := pZero.aBound
    have b := pZero.hiNextBound
    have ordinary := pZero.ordinary
    have reflected := pZero.reflected
    have delayed := pZero.delayed
    have emitted := pZero.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,pInitial]
      at ordinary reflected delayed emitted
    omega
  have pSecond :
      ((P 1=7 ∧ carry P 2=0 ∧ carry P (J-1)=0 ∧
          extended P J (J-2)=7+carry P (J-2)) ∨
       (P 1=16 ∧ carry P 2=1 ∧ carry P (J-1)=1 ∧
          extended P J (J-2)=6+carry P (J-2))) := by
    have a := pOne.aBound
    have inlet := pOne.hiBound
    have next := pOne.hiNextBound
    have ordinary := pOne.ordinary
    have reflected := pOne.reflected
    have delayed := pOne.delayed
    have emitted := pOne.emitted
    omega

  have sEighteen : S 2=18 ∧ carry S (N-3)=0 := by omega
  have vEight : V 2=8 ∧ carry V (N-3)=1 := by omega
  have sFourthModes :
      (R 3=2 ∧ S 3=0 ∧ carry S (N-4)=1) ∨
      (R 3=3 ∧ S 3=1 ∧ carry S (N-4)=0) ∨
      (R 3=7 ∧ S 3=3 ∧ carry S (N-4)=0) := by
    have a := sThree.aBound
    have next := sThree.hiNextBound
    have ordinary := sThree.ordinary
    have reflected := sThree.reflected
    have emitted := sThree.emitted
    omega
  have vFourthModes :
      (R 3=2 ∧ V 3=10 ∧ carry V (N-4)=0) ∨
      (R 3=3 ∧ V 3=10 ∧ carry V (N-4)=1) ∨
      (R 3=7 ∧ V 3=11 ∧ carry V (N-4)=1) := by
    have a := vThree.aBound
    have next := vThree.hiNextBound
    have ordinary := vThree.ordinary
    have reflected := vThree.reflected
    have emitted := vThree.emitted
    omega
  have pThird :
      P 2=1+9*carry P (J-2) ∧
      carry P 3=carry P (J-2) ∧
      extended P J (J-3)+carry P (J-2)=1+carry P (J-3) := by
    have a := pTwo.aBound
    have inlet := pTwo.hiBound
    have next := pTwo.hiNextBound
    have ordinary := pTwo.ordinary
    have reflected := pTwo.reflected
    have delayed := pTwo.delayed
    have emitted := pTwo.emitted
    omega
  /- Ordinary P4 and reflected P(J-3) are distinct in the real P3=9,
     V3=11 alias. The full correlated alternative is retained here. -/
  have pFourthModes :
      (V 3=10 ∧ carry P (J-2)≤carry P (J-3) ∧
        P 3=9+9*carry P (J-3) ∧ carry P 4=carry P (J-3) ∧
        (carry P (J-3)=0 → carry P (J-4)=0)) ∨
      (V 3=11 ∧ carry P (J-2)=0 ∧ carry P (J-3)=1 ∧
        P 3=9 ∧ carry P 4=0 ∧ carry P (J-4)=1) := by
    have a := pThree.aBound
    have inlet := pThree.hiBound
    have next := pThree.hiNextBound
    have ordinary := pThree.ordinary
    have reflected := pThree.reflected
    have emitted := pThree.emitted
    have secondBit := pTwo.hiBound
    omega
  have sixteenCut : P 1=16 → carry P (J-2)=1 := by
    intro atSixteen
    apply Classical.byContradiction
    intro notOne
    have bit := pTwo.hiBound
    have zero : carry P (J-2)=0 := by omega
    have thirdOne : P 2=1 := by omega
    have fourthCases : P 3=9 ∨ P 3=18 := by
      have reflectedBit := pThree.hiBound
      omega
    exact actual_twelve_sixteen_one_impossible (u-5) (by omega)
      pRoom pHead.1 atSixteen thirdOne fourthCases
  refine ⟨nRoomSeven,pAd,pWidth,pGrowing,pMap,pHead.1,?_,
    pThird.1,pThird.2.1,pFourthModes,?_⟩
  · rcases pSecond with seven | sixteen
    · exact Or.inl ⟨seven.1,seven.2.1,seven.2.2.1⟩
    · exact Or.inr ⟨sixteen.1,sixteen.2.1,sixteen.2.2.1⟩
  · intro atSixteen
    have cutOne := sixteenCut atSixteen
    have reflectedBit := pThree.hiBound
    omega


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


def SuppliedFourteenOneSurvivorAt (t : Nat) : Prop :=
  ∀ (r count s b : Nat),
    t-6=r+4*count → count=0 → r=s+1 → b+1=s →
    FiveStepPreviousAt b s →
    FiveStepPreviousAt b s ∧ b-3=t-11 ∧
      (UGrowingFourteenAt (b-3) → FourteenOneSurvivorAt (b-3))

theorem same_supplied_fourteen_one_survivor
    (t : Nat) (time : 110≤t) (previous : SuppliedFourteenTenAt t) :
    SuppliedFourteenOneSurvivorAt t := by
  intro r count s b clock zero origin earlier held
  have joined := previous r count s b clock zero origin earlier held
  have actualClock : b-3=t-11 := joined.2.1
  have earlierRoom : 8≤b-3 := by omega
  refine ⟨joined.1,actualClock,?_⟩
  intro growing
  exact same_growing_fourteen_one_survivor (b-3) earlierRoom
    (joined.2.2 growing)

theorem same_supplied_k2_1191_zero_fourteen_one_survivor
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
    (((IncomingEntryProfiledRun t L 2 W d e g ∧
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
      ∧ (columnSum g W 3=0 → ActualUPreviousAt t W w g)) ∧ SuppliedFourteenFirstAt t) ∧ SuppliedFourteenTenAt t) ∧ SuppliedFourteenOneSurvivorAt t := by
  have whole := same_supplied_k2_1191_zero_fourteen_ten
    t L d time canonical minimal palindrome W e g flat low incoming
    growing later profile prefix1191
  exact ⟨whole,same_supplied_fourteen_one_survivor t time whole.2⟩

end Direct196Nongrowth.TwoEntry1191ZeroFourteenOneSurvivor
