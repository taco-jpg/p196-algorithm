import P196.Direct196Nongrowth.TwoEntry1191ZeroFourteenFirst

/-!
SOURCE_ONLY_UNCOMPILED.
This is the distinct second10 arm of the SAME supplied growing14 row.
The whole preceding second1 restriction is retained first. The actual
head1 upper bound excludes only the flat predecessor of the earlier
head3/second12 row. The surviving growing head12/second18 row keeps
its true adjacent reflected cuts. Its own actual flat head6 predecessor
then removes the specified maximum-fourth/second-cut1 configuration.
-/
namespace Direct196Nongrowth.TwoEntry1191ZeroFourteenTen

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStep
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStepPrevious
open Direct196Nongrowth.ThreeEntryElevenCountZeroCanonicalEntry
open Direct196Nongrowth.TwoEntry1191ZeroFourteenFirst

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

def GrowingTwelveEighteenAt (u : Nat) : Prop :=
  6≤u ∧ 4≤ActualWidth (u-5) ∧
  Admissible (ActualWidth (u-5)) (ActualColumns (u-5)) ∧
  ActualWidth (u-5)+1=ActualWidth (u-2) ∧ ActualGrowth (u-5)=1 ∧
  (∀ j, nextColumns (ActualColumns (u-5)) (ActualWidth (u-5)) j=
    ActualColumns (u-4) j) ∧
  ActualHead (u-5)=12 ∧ ActualColumns (u-5) 1=18 ∧
  carry (ActualColumns (u-5)) 2=1 ∧
  carry (ActualColumns (u-5)) (ActualWidth (u-5)-1)=1 ∧
  ActualColumns (u-5) 2=
    2+2*carry (ActualColumns (u-2)) (ActualWidth (u-2)-2)+
      9*carry (ActualColumns (u-5)) (ActualWidth (u-5)-2) ∧
  carry (ActualColumns (u-5)) 3=
    carry (ActualColumns (u-5)) (ActualWidth (u-5)-2) ∧
  extended (ActualColumns (u-5)) (ActualWidth (u-5)) (ActualWidth (u-5)-3)+
      carry (ActualColumns (u-5)) (ActualWidth (u-5)-2)=
    2+2*carry (ActualColumns (u-2)) (ActualWidth (u-2)-2)+
      carry (ActualColumns (u-5)) (ActualWidth (u-5)-3) ∧
  Admissible (ActualWidth (u-6)) (ActualColumns (u-6)) ∧
  ActualWidth (u-6)=ActualWidth (u-5) ∧ ActualGrowth (u-6)=0 ∧
  (∀ j, nextColumns (ActualColumns (u-6)) (ActualWidth (u-6)) j=
    ActualColumns (u-5) j) ∧
  ActualHead (u-6)=6 ∧ ActualColumns (u-6) 1=9 ∧
  carry (ActualColumns (u-6)) 2=0 ∧
  carry (ActualColumns (u-6)) (ActualWidth (u-6)-2)=0 ∧
  ActualColumns (u-6) 2=
    1+carry (ActualColumns (u-2)) (ActualWidth (u-2)-2)+
      4*carry (ActualColumns (u-5)) (ActualWidth (u-5)-2) ∧
  carry (ActualColumns (u-6)) 3=0 ∧
  carry (ActualColumns (u-6)) (ActualWidth (u-6)-3)=
    carry (ActualColumns (u-5)) (ActualWidth (u-5)-2) ∧
  (carry (ActualColumns (u-5)) (ActualWidth (u-5)-2)=1 →
    ActualColumns (u-5) 3≤17) ∧
  (ActualColumns (u-2) 2=16 ∧ ActualColumns (u-2) 3=16 →
    carry (ActualColumns (u-5)) (ActualWidth (u-5)-2)=0)

def FourteenTenRestrictionAt (u : Nat) : Prop :=
  FourteenFirstRestrictionAt u ∧
  (ActualColumns (u-2) 1=10 → GrowingTwelveEighteenAt u)

theorem same_growing_fourteen_ten
    (u : Nat) (time : 6≤u) (held : FourteenFirstRestrictionAt u) :
    FourteenTenRestrictionAt u := by
  refine ⟨held,?_⟩
  intro secondTen
  obtain ⟨_oldTime,nRoom,rAd,_uWidth,_rGrowing,_rMap,rHead,_rLowOne,
    _uSecond,_uThird,_rSecond,rThird,_rOrdinaryThree,_rOrdinaryFour,
    betaBound,_gammaBound,_etaBound,_rFourth⟩ := held.1
  let R := ActualColumns (u-2)
  let S := ActualColumns (u-3)
  let V := ActualColumns (u-4)
  let P := ActualColumns (u-5)
  let N := ActualWidth (u-2)
  let J := ActualWidth (u-5)
  change R 1=10 at secondTen
  have thirdCases : R 2=7 ∨ R 2=16 := by omega
  have nRoomFive : 5≤N := by
    apply Classical.byContradiction
    intro small
    have widthFour : N=4 := by omega
    have mirror := rAd.2.2.2.1 1 (by omega)
    have index : N-1-1=2 := by omega
    change R 1=R (N-1-1) at mirror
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
  have sOne := actual_flat_cell S N 1 10 sAd (by omega) sFlat
    ((sMap 1).trans secondTen)
  have sTwo := actual_flat_cell S N 2 (R 2) sAd (by omega) sFlat (sMap 2)
  have sThree := actual_flat_cell S N 3 (R 3) sAd (by omega) sFlat (sMap 3)
  have sSecond :
      S 1=5 ∧ carry S 2=0 ∧ carry S (N-2)=0 := by
    have a := sOne.aBound
    have b := sOne.hiNextBound
    have ordinary := sOne.ordinary
    have reflected := sOne.reflected
    have emitted := sOne.emitted
    omega
  have sThird :
      S 2=3+5*carry R (N-2) ∧ carry S 3=0 ∧
      carry S (N-3)+carry R (N-2)=1 := by
    have a := sTwo.aBound
    have b := sTwo.hiNextBound
    have ordinary := sTwo.ordinary
    have reflected := sTwo.reflected
    have emitted := sTwo.emitted
    omega

  /- V at u-4 must be flat of the SAME width N.
     A growing predecessor of head7 has first delay at least6,
     incompatible with the actual S1=5. -/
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
    have one := actual_grow_cell V (ActualWidth (u-4)) 1 5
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
  have vOne := actual_flat_cell V N 1 5 vAd (by omega) vFlat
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
      V 1=12 ∧ carry V 2=1 ∧ carry V (N-2)=1 := by
    have a := vOne.aBound
    have b := vOne.hiNextBound
    have ordinary := vOne.ordinary
    have reflected := vOne.reflected
    have emitted := vOne.emitted
    omega
  have vThird :
      V 2=11+2*carry R (N-2) ∧ carry V 3=1 ∧
      carry V (N-3)=carry R (N-2) := by
    have a := vTwo.aBound
    have b := vTwo.hiNextBound
    have ordinary := vTwo.ordinary
    have reflected := vTwo.reflected
    have emitted := vTwo.emitted
    omega

  /- P at u-5 has width J. Its flat mode would be actual head1/second16,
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
    have one := actual_flat_cell P J 1 12 pAd (by omega) flat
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
  have pRoom : 4≤J := by omega
  have pZero := actual_grow_cell P J 0 3 pAd (by omega) pGrowing
    ((pMap 0).trans vHead.1)
  have pOne := actual_grow_cell P J 1 12 pAd (by omega) pGrowing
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
      P 1=18 ∧ carry P 2=1 ∧ carry P (J-1)=1 ∧
        extended P J (J-2)=8+carry P (J-2) := by
    have a := pOne.aBound
    have inlet := pOne.hiBound
    have next := pOne.hiNextBound
    have ordinary := pOne.ordinary
    have reflected := pOne.reflected
    have delayed := pOne.delayed
    have emitted := pOne.emitted
    omega

  have pThird :
      P 2=2+2*carry R (N-2)+9*carry P (J-2) ∧
      carry P 3=carry P (J-2) ∧
      extended P J (J-3)+carry P (J-2)=
        2+2*carry R (N-2)+carry P (J-3) := by
    have a := pTwo.aBound
    have inlet := pTwo.hiBound
    have next := pTwo.hiNextBound
    have ordinary := pTwo.ordinary
    have reflected := pTwo.reflected
    have delayed := pTwo.delayed
    have emitted := pTwo.emitted
    omega

  /- Q at u-6 is the actual immediate predecessor of P.
     A growing source cannot emit head12. The flat head6 image then
     supplies the neutral second9 ports and the genuine third cut. -/
  let Q := ActualColumns (u-6)
  obtain ⟨_qClock,qAd,qMap,qWidthRaw⟩ :=
    actual_previous (u-5) (by omega)
  have qIndex : (u-5)-1=u-6 := by omega
  rw [qIndex] at qAd qMap qWidthRaw
  change (∀ j, nextColumns Q (ActualWidth (u-6)) j=P j) at qMap
  have qFlat : carry Q (ActualWidth (u-6))=0 := by
    apply Classical.byContradiction
    intro notFlat
    have bit : carry Q (ActualWidth (u-6))≤1 :=
      carry_bounded Q (ActualWidth (u-6)) qAd.2.2.1
        (ActualWidth (u-6)) (Nat.le_refl _)
    have growing : carry Q (ActualWidth (u-6))=1 := by omega
    have zero := actual_grow_cell Q (ActualWidth (u-6)) 0 12
      qAd qAd.1 growing ((qMap 0).trans pHead.1)
    have initial : carry Q 0=0 := rfl
    have terminal :
        extended Q (ActualWidth (u-6)) (ActualWidth (u-6))=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    have emitted := zero.emitted
    have residue : Q 0%10<10 := Nat.mod_lt _ (by decide)
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at emitted
    omega
  have qWidth : ActualWidth (u-6)=J := by
    have equal : J=ActualWidth (u-6) := by
      simpa only [nextWidth,qFlat,if_true] using qWidthRaw
    exact equal.symm
  have qAdJ : Admissible J Q := by simpa only [qWidth] using qAd
  have qMapJ : ∀ j, nextColumns Q J j=P j := by
    simpa only [qWidth] using qMap
  have qFlatJ : carry Q J=0 := by simpa only [qWidth] using qFlat
  have qZero := actual_flat_cell Q J 0 12 qAdJ (by omega) qFlatJ
    ((qMapJ 0).trans pHead.1)
  have qOne := actual_flat_cell Q J 1 18 qAdJ (by omega) qFlatJ
    ((qMapJ 1).trans pSecond.1)
  have qTwo := actual_flat_cell Q J 2 (P 2) qAdJ (by omega) qFlatJ (qMapJ 2)
  have qThree := actual_flat_cell Q J 3 (P 3) qAdJ (by omega) qFlatJ (qMapJ 3)
  have qInitial : carry Q 0=0 := rfl
  have qHead :
      Q 0=6 ∧ carry Q 1=0 ∧ carry Q (J-1)=0 := by
    have a := qZero.aBound
    have b := qZero.hiNextBound
    have ordinary := qZero.ordinary
    have reflected := qZero.reflected
    have emitted := qZero.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,qInitial]
      at ordinary reflected emitted
    omega
  have qSecond :
      Q 1=9 ∧ carry Q 2=0 ∧ carry Q (J-2)=0 := by
    have a := qOne.aBound
    have b := qOne.hiNextBound
    have ordinary := qOne.ordinary
    have reflected := qOne.reflected
    have emitted := qOne.emitted
    omega
  have qThird :
      Q 2=1+carry R (N-2)+4*carry P (J-2) ∧
      carry Q 3=0 ∧ carry Q (J-3)=carry P (J-2) := by
    have a := qTwo.aBound
    have b := qTwo.hiNextBound
    have pBit := pTwo.hiBound
    have ordinary := qTwo.ordinary
    have reflected := qTwo.reflected
    have emitted := qTwo.emitted
    omega
  have qFourthUpper : carry P (J-2)=1 → P 3≤17 := by
    intro one
    have a := qThree.aBound
    have b := qThree.hiNextBound
    have ordinary := qThree.ordinary
    have reflected := qThree.reflected
    have emitted := qThree.emitted
    omega

  /- The maximum original R third/fourth pair supplies the SAME S3=8
     and V3=13. If P's reflected second were1, its growing fourth cell
     would force P3=18, against the actual flat-Q bound17 above. -/
  have maxCut :
      R 2=16 ∧ R 3=16 → carry P (J-2)=0 := by
    intro maximum
    apply Classical.byContradiction
    intro nonzero
    have pBit := pTwo.hiBound
    have pOneCut : carry P (J-2)=1 := by omega
    have betaOne : carry R (N-2)=1 := by omega
    have sFourth : S 3=8 := by
      have a := sThree.aBound
      have b := sThree.hiNextBound
      have ordinary := sThree.ordinary
      have reflected := sThree.reflected
      have emitted := sThree.emitted
      omega
    have vFourth : V 3=13 := by
      have a := vThree.aBound
      have b := vThree.hiNextBound
      have ordinary := vThree.ordinary
      have reflected := vThree.reflected
      have emitted := vThree.emitted
      omega
    have pEighteen : P 3=18 := by
      have a := pThree.aBound
      have inlet := pThree.hiBound
      have next := pThree.hiNextBound
      have ordinary := pThree.ordinary
      have reflected := pThree.reflected
      have emitted := pThree.emitted
      have residue : (P 3+carry P 3)%10<10 := Nat.mod_lt _ (by decide)
      omega
    have upper := qFourthUpper pOneCut
    omega
  refine ⟨time,pRoom,pAd,pWidth,pGrowing,pMap,pHead.1,pSecond.1,
    pSecond.2.1,pSecond.2.2.1,pThird.1,pThird.2.1,pThird.2.2,
    qAd,qWidth,qFlat,qMap,qHead.1,qSecond.1,qSecond.2.1,?_,
    qThird.1,qThird.2.1,?_,qFourthUpper,maxCut⟩
  · simpa only [qWidth] using qSecond.2.2
  · simpa only [qWidth] using qThird.2.2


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


def SuppliedFourteenTenAt (t : Nat) : Prop :=
  ∀ (r count s b : Nat),
    t-6=r+4*count → count=0 → r=s+1 → b+1=s →
    FiveStepPreviousAt b s →
    FiveStepPreviousAt b s ∧ b-3=t-11 ∧
      (UGrowingFourteenAt (b-3) → FourteenTenRestrictionAt (b-3))

theorem same_supplied_fourteen_ten
    (t : Nat) (time : 110≤t) (previous : SuppliedFourteenFirstAt t) :
    SuppliedFourteenTenAt t := by
  intro r count s b clock zero origin earlier held
  have joined := previous r count s b clock zero origin earlier held
  have actualClock : b-3=t-11 := joined.2.1
  have earlierRoom : 6≤b-3 := by omega
  refine ⟨joined.1,actualClock,?_⟩
  intro growing
  exact same_growing_fourteen_ten (b-3) earlierRoom (joined.2.2 growing)

theorem same_supplied_k2_1191_zero_fourteen_ten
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
    ((IncomingEntryProfiledRun t L 2 W d e g ∧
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
      ∧ (columnSum g W 3=0 → ActualUPreviousAt t W w g)) ∧ SuppliedFourteenFirstAt t) ∧ SuppliedFourteenTenAt t := by
  have whole := same_supplied_k2_1191_zero_fourteen_first
    t L d time canonical minimal palindrome W e g flat low incoming
    growing later profile prefix1191
  exact ⟨whole,same_supplied_fourteen_ten t time whole.2⟩

end Direct196Nongrowth.TwoEntry1191ZeroFourteenTen
