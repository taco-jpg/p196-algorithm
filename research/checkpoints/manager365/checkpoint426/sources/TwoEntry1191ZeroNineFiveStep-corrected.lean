import P196.Direct196Nongrowth.TwoEntry1191ZeroNinePredecessor
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction
import P196.Actual196OneGrowthFirstHitSeventeenRestriction

/-!
SOURCE_ONLY_UNCOMPILED.
The SAME flat4/18 predecessor is extended through three genuine actual rows.
The five-step head history is 10,1,2,4,9,10 with growth pattern 1,0,0,0,1.
The joint fresh9 third/fourth pair (3,3) is excluded by the SAME fourth cell.
The other three pairs, all reflected carries, and the separate growing18
alternative remain. This is not a FourStepTenReturn.
-/
namespace Direct196Nongrowth.TwoEntry1191ZeroNineFiveStep

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open P196.Research.Actual196OuterTenReturnSecondColumns
open Direct196Nongrowth.TwoEntry1191ZeroTenOrigins
open Direct196Nongrowth.TwoEntry1191ZeroNinePredecessor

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

def FlatFourNineFiveStepAt (b s : Nat) : Prop :=
  NineTenSevenOriginAt s ∧ FlatNineSixteenPredecessorAt b s ∧
  3≤b ∧ s=(b-3)+4 ∧
  b=(b-1)+1 ∧ b-1=(b-2)+1 ∧ b-2=(b-3)+1 ∧
  5≤ActualWidth (b-3) ∧
  Admissible (ActualWidth b) (ActualColumns b) ∧
  Admissible (ActualWidth (b-1)) (ActualColumns (b-1)) ∧
  Admissible (ActualWidth (b-2)) (ActualColumns (b-2)) ∧
  Admissible (ActualWidth (b-3)) (ActualColumns (b-3)) ∧
  ActualGrowth (b-1)=0 ∧ ActualGrowth (b-2)=0 ∧
  ActualGrowth (b-3)=1 ∧
  ActualWidth b=ActualWidth (b-1) ∧
  ActualWidth (b-1)=ActualWidth (b-2) ∧
  ActualWidth (b-2)=ActualWidth (b-3)+1 ∧
  (∀ j : Nat,
    nextColumns (ActualColumns (b-1)) (ActualWidth (b-1)) j=
      ActualColumns b j) ∧
  (∀ j : Nat,
    nextColumns (ActualColumns (b-2)) (ActualWidth (b-2)) j=
      ActualColumns (b-1) j) ∧
  (∀ j : Nat,
    nextColumns (ActualColumns (b-3)) (ActualWidth (b-3)) j=
      ActualColumns (b-2) j) ∧
  ActualHead (b-1)=2 ∧ ActualColumns (b-1) 1=9 ∧
  carry (ActualColumns (b-1)) 1=0 ∧
  carry (ActualColumns (b-1)) 2=0 ∧
  carry (ActualColumns (b-1)) 3=0 ∧
  carry (ActualColumns (b-1)) 4=1 ∧
  carry (ActualColumns (b-1)) (ActualWidth (b-1)-1)=0 ∧
  carry (ActualColumns (b-1)) (ActualWidth (b-1)-2)=0 ∧
  carry (ActualColumns (b-1)) (ActualWidth (b-1)-3)=1 ∧
  ((ActualColumns s 2=3 ∧ ActualColumns (b-1) 2=0) ∨
   (ActualColumns s 2=12 ∧ ActualColumns (b-1) 2=2)) ∧
  ((ActualColumns s 2=3 ∧ ActualColumns s 3=3 ∧
      ActualColumns (b-1) 3=10 ∧
      carry (ActualColumns (b-1)) (ActualWidth (b-1)-4)=1) ∨
   (ActualColumns s 2=3 ∧ ActualColumns s 3=12 ∧
      ActualColumns (b-1) 3=13 ∧
      carry (ActualColumns (b-1)) (ActualWidth (b-1)-4)=0) ∨
   (ActualColumns s 2=12 ∧ ActualColumns s 3=3 ∧
      ActualColumns (b-1) 3=15 ∧
      carry (ActualColumns (b-1)) (ActualWidth (b-1)-4)=1) ∨
   (ActualColumns s 2=12 ∧ ActualColumns s 3=12 ∧
      ActualColumns (b-1) 3=18 ∧
      carry (ActualColumns (b-1)) (ActualWidth (b-1)-4)=0)) ∧
  ActualHead (b-2)=1 ∧ ActualColumns (b-2) 1=4 ∧
  carry (ActualColumns (b-2)) 1=0 ∧
  carry (ActualColumns (b-2)) 2=0 ∧
  carry (ActualColumns (b-2)) 3=1 ∧
  carry (ActualColumns (b-2)) 4=0 ∧
  carry (ActualColumns (b-2)) (ActualWidth (b-2)-1)=0 ∧
  carry (ActualColumns (b-2)) (ActualWidth (b-2)-2)=1 ∧
  carry (ActualColumns (b-2)) (ActualWidth (b-2)-3)=0 ∧
  ((ActualColumns s 2=3 ∧ ActualColumns (b-2) 2=10) ∨
   (ActualColumns s 2=12 ∧ ActualColumns (b-2) 2=11)) ∧
  ((ActualColumns s 2=3 ∧ ActualColumns s 3=3 ∧
      ActualColumns (b-2) 3=4 ∧
      carry (ActualColumns (b-2)) (ActualWidth (b-2)-4)=1) ∨
   (ActualColumns s 2=3 ∧ ActualColumns s 3=12 ∧
      ActualColumns (b-2) 3=6 ∧
      carry (ActualColumns (b-2)) (ActualWidth (b-2)-4)=0) ∨
   (ActualColumns s 2=12 ∧ ActualColumns s 3=3 ∧
      ActualColumns (b-2) 3=7 ∧
      carry (ActualColumns (b-2)) (ActualWidth (b-2)-4)=0) ∨
   (ActualColumns s 2=12 ∧ ActualColumns s 3=12 ∧
      ActualColumns (b-2) 3=8 ∧
      carry (ActualColumns (b-2)) (ActualWidth (b-2)-4)=1)) ∧
  ActualHead (b-3)=10 ∧ carry (ActualColumns (b-3)) 1=1 ∧
  ((ActualColumns (b-3) 1=3 ∧ carry (ActualColumns (b-3)) 2=0 ∧
      carry (ActualColumns (b-3)) (ActualWidth (b-3)-1)=0) ∨
   (ActualColumns (b-3) 1=12 ∧ carry (ActualColumns (b-3)) 2=1 ∧
      carry (ActualColumns (b-3)) (ActualWidth (b-3)-1)=1)) ∧
  carry (ActualColumns (b-3)) 3=
    carry (ActualColumns (b-3)) (ActualWidth (b-3)-2) ∧
  ((ActualColumns (b-3) 3=0 ∧ carry (ActualColumns (b-3)) 4=0) ∨
   (ActualColumns (b-3) 3=9 ∧ carry (ActualColumns (b-3)) 4=1)) ∧
  carry (ActualColumns (b-3)) (ActualWidth (b-3)-2)≤1 ∧
  carry (ActualColumns (b-3)) (ActualWidth (b-3)-3)≤1 ∧
  carry (ActualColumns (b-3)) (ActualWidth (b-3)-4)≤1 ∧
  ((ActualColumns s 2=3 ∧ ActualColumns s 3=12 ∧
      ActualColumns (b-3) 2=16 ∧ ActualColumns (b-3) 3=9 ∧
      carry (ActualColumns (b-3)) (ActualWidth (b-3)-2)=1 ∧
      carry (ActualColumns (b-3)) (ActualWidth (b-3)-3)=0 ∧
      carry (ActualColumns (b-3)) (ActualWidth (b-3)-4)=0) ∨
   (ActualColumns s 2=12 ∧ ActualColumns s 3=3 ∧
      ActualColumns (b-3) 2=17 ∧ ActualColumns (b-3) 3=9 ∧
      carry (ActualColumns (b-3)) (ActualWidth (b-3)-2)=1 ∧
      carry (ActualColumns (b-3)) (ActualWidth (b-3)-3)=0 ∧
      carry (ActualColumns (b-3)) (ActualWidth (b-3)-4)=0) ∨
   (ActualColumns s 2=12 ∧ ActualColumns s 3=12 ∧
      ((ActualColumns (b-3) 2=8 ∧ ActualColumns (b-3) 3=0 ∧
          carry (ActualColumns (b-3)) (ActualWidth (b-3)-2)=0 ∧
          carry (ActualColumns (b-3)) (ActualWidth (b-3)-3)=0) ∨
       (ActualColumns (b-3) 2=17 ∧ ActualColumns (b-3) 3=0 ∧
          carry (ActualColumns (b-3)) (ActualWidth (b-3)-2)=1 ∧
          carry (ActualColumns (b-3)) (ActualWidth (b-3)-3)=0) ∨
       (ActualColumns (b-3) 2=17 ∧ ActualColumns (b-3) 3=9 ∧
          carry (ActualColumns (b-3)) (ActualWidth (b-3)-2)=1 ∧
          carry (ActualColumns (b-3)) (ActualWidth (b-3)-3)=1 ∧
          carry (ActualColumns (b-3)) (ActualWidth (b-3)-4)=1)))) ∧
  ActualHead (s+1)=10 ∧
  ¬ (ActualColumns s 2=3 ∧ ActualColumns s 3=3)

theorem same_flat_four_nine_five_step
    (b s : Nat) (held : NineTenSevenOriginAt s)
    (flat : FlatNineSixteenPredecessorAt b s) :
    FlatFourNineFiveStepAt b s := by
  obtain ⟨time,_qFlat,_qWidth,qRoom,qHead,qSecond,
    _qLowOne,_qLowTwo,_qLowThree,_qLowFour,_qHighOne,_qHighTwo,
    qThirds,qFourths⟩ := flat
  let A := ActualColumns s
  let q := ActualColumns b
  let K := ActualWidth b
  have qAd : Admissible K q := actual_admissible b
  have bPositive : 0<b := by
    by_cases zero : b=0
    · subst b
      change (7 : Nat)=4 at qHead
      omega
    · omega
  let p := b-1
  let P := ActualColumns p
  let J := ActualWidth p
  have pTime : b=p+1 := by dsimp [p]; omega
  have pAd : Admissible J P := actual_admissible p
  have pInitial : carry P 0=0 := rfl
  have pMap : ∀ j : Nat,nextColumns P J j=q j := by
    intro j
    have actual : nextColumns (ActualColumns p) (ActualWidth p) j=
        ActualColumns (p+1) j := rfl
    exact actual.trans (congrArg (fun v => ActualColumns v j) pTime.symm)
  have pWidthRaw : K=nextWidth P J := by
    have actual : ActualWidth (p+1)=nextWidth P J := rfl
    exact (congrArg ActualWidth pTime).trans actual
  have pFlat : carry P J=0 := by
    by_cases nongrowing : carry P J=0
    · exact nongrowing
    · have bit : carry P J≤1 :=
        carry_bounded P J pAd.2.2.1 J (Nat.le_refl J)
      have growing : carry P J=1 := by omega
      have width : K=J+1 := by
        simpa only [nextWidth,nongrowing,if_false] using pWidthRaw
      have room : 5≤J := by omega
      have zero := actual_grow_cell P J 0 4 pAd (by omega) growing
        ((pMap 0).trans qHead)
      have one := actual_grow_cell P J 1 18 pAd (by omega) growing
        ((pMap 1).trans qSecond)
      have terminal : extended P J J=1 := by
        simp only [extended,Nat.lt_irrefl,if_false,growing]
      have priorHead : P 0=13 := by
        have bound := zero.aBound
        have highBound := zero.hiNextBound
        have reflected := zero.reflected
        have emitted := zero.emitted
        simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,pInitial]
          at reflected emitted
        omega
      have priorLow : carry P 1=1 := by
        have ordinary := zero.ordinary
        omega
      have nextBit : carry P (J-1)<2 := by
        have bound := zero.hiNextBound
        omega
      have publicReverse :
          SevenColumn.carry (4+9*1) (carry P (J-1))=1 := by
        change (13+carry P (J-1))/10=1
        have reflected := zero.reflected
        simp only [Nat.sub_zero,Nat.zero_add] at reflected
        omega
      have publicEmission :
          18=SevenColumn.lowDigit (P 1) 1+
            SevenColumn.lowDigit (4+9*1) (carry P (J-1)) := by
        change 18=(P 1+1)%10+(13+carry P (J-1))%10
        have emitted := one.emitted
        have delayed := zero.delayed
        simp only [Nat.zero_add] at delayed
        rw [priorHead] at delayed
        rw [priorLow,delayed] at emitted
        exact emitted
      have upper :=
        (Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
          4 1 18 (P 1) (carry P (J-1))
          (by decide) nextBit publicReverse publicEmission).2
      omega
  have pWidth : K=J := by
    simpa only [nextWidth,pFlat,if_true] using pWidthRaw
  have pRoom : 6≤J := by omega
  have pZero := actual_flat_cell P J 0 4 pAd (by omega) pFlat
    ((pMap 0).trans qHead)
  have pOne := actual_flat_cell P J 1 18 pAd (by omega) pFlat
    ((pMap 1).trans qSecond)
  have pTwo := actual_flat_cell P J 2 (q 2) pAd (by omega) pFlat (pMap 2)
  have pThree := actual_flat_cell P J 3 (q 3) pAd (by omega) pFlat (pMap 3)
  have pHeadPorts : P 0=2 ∧ carry P 1=0 ∧ carry P (J-1)=0 := by
    have bound := pZero.aBound
    have highBound := pZero.hiNextBound
    have ordinary := pZero.ordinary
    have reflected := pZero.reflected
    have emitted := pZero.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,pInitial]
      at ordinary reflected emitted
    omega
  have pSecondPorts : P 1=9 ∧ carry P 2=0 ∧ carry P (J-2)=0 := by
    have bound := pOne.aBound
    have highBound := pOne.hiNextBound
    have ordinary := pOne.ordinary
    have reflected := pOne.reflected
    have emitted := pOne.emitted
    omega
  have pThirds :
      (A 2=3 ∧ P 2=0) ∨ (A 2=12 ∧ P 2=2) := by
    have bound := pTwo.aBound
    have highBound := pTwo.hiNextBound
    have reflected := pTwo.reflected
    have emitted := pTwo.emitted
    omega
  have pLowThree : carry P 3=0 := by
    have ordinary := pTwo.ordinary
    omega
  have pHighThree : carry P (J-3)=1 := by
    have bound := pTwo.aBound
    have highBound := pTwo.hiNextBound
    have reflected := pTwo.reflected
    have emitted := pTwo.emitted
    omega
  have pFourths :
      (A 2=3 ∧ A 3=3 ∧ P 3=10 ∧ carry P (J-4)=1) ∨
      (A 2=3 ∧ A 3=12 ∧ P 3=13 ∧ carry P (J-4)=0) ∨
      (A 2=12 ∧ A 3=3 ∧ P 3=15 ∧ carry P (J-4)=1) ∨
      (A 2=12 ∧ A 3=12 ∧ P 3=18 ∧ carry P (J-4)=0) := by
    have bound := pThree.aBound
    have highBound := pThree.hiNextBound
    have reflected := pThree.reflected
    have emitted := pThree.emitted
    omega
  have pLowFour : carry P 4=1 := by
    have ordinary := pThree.ordinary
    omega
  have pPositive : 0<p := by
    by_cases zero : p=0
    · have impossible : ActualColumns 0 0=2 := by
        simpa only [P,zero] using pHeadPorts.1
      change (7 : Nat)=2 at impossible
      omega
    · omega
  let h := b-2
  let H := ActualColumns h
  let N := ActualWidth h
  have hTime : p=h+1 := by dsimp [p,h]; omega
  have hAd : Admissible N H := actual_admissible h
  have hInitial : carry H 0=0 := rfl
  have hMap : ∀ j : Nat,nextColumns H N j=P j := by
    intro j
    have actual : nextColumns (ActualColumns h) (ActualWidth h) j=
        ActualColumns (h+1) j := rfl
    exact actual.trans (congrArg (fun v => ActualColumns v j) hTime.symm)
  have hWidthRaw : J=nextWidth H N := by
    have actual : ActualWidth (h+1)=nextWidth H N := rfl
    exact (congrArg ActualWidth hTime).trans actual
  have hFlat : carry H N=0 := by
    by_cases nongrowing : carry H N=0
    · exact nongrowing
    · have bit : carry H N≤1 :=
        carry_bounded H N hAd.2.2.1 N (Nat.le_refl N)
      have growing : carry H N=1 := by omega
      have width : J=N+1 := by
        simpa only [nextWidth,nongrowing,if_false] using hWidthRaw
      have room : 5≤N := by omega
      have lower :=
        Actual196OneGrowthFirstHitSeventeenRestriction.growing_two_nine_third_lower
          H N hAd growing (by omega)
          ((hMap 0).trans pHeadPorts.1) ((hMap 1).trans pSecondPorts.1)
      rw [hMap 2] at lower
      omega
  have hWidth : J=N := by
    simpa only [nextWidth,hFlat,if_true] using hWidthRaw
  have hRoom : 6≤N := by omega
  have hZero := actual_flat_cell H N 0 2 hAd (by omega) hFlat
    ((hMap 0).trans pHeadPorts.1)
  have hOne := actual_flat_cell H N 1 9 hAd (by omega) hFlat
    ((hMap 1).trans pSecondPorts.1)
  have hTwo := actual_flat_cell H N 2 (P 2) hAd (by omega) hFlat (hMap 2)
  have hThree := actual_flat_cell H N 3 (P 3) hAd (by omega) hFlat (hMap 3)
  have hHeadPorts : H 0=1 ∧ carry H 1=0 ∧ carry H (N-1)=0 := by
    have bound := hZero.aBound
    have highBound := hZero.hiNextBound
    have ordinary := hZero.ordinary
    have reflected := hZero.reflected
    have emitted := hZero.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,hInitial]
      at ordinary reflected emitted
    omega
  have hSecondPorts : H 1=4 ∧ carry H 2=0 ∧ carry H (N-2)=1 := by
    have bound := hOne.aBound
    have highBound := hOne.hiNextBound
    have ordinary := hOne.ordinary
    have reflected := hOne.reflected
    have emitted := hOne.emitted
    omega
  have hThirds :
      (A 2=3 ∧ H 2=10) ∨ (A 2=12 ∧ H 2=11) := by
    have bound := hTwo.aBound
    have highBound := hTwo.hiNextBound
    have reflected := hTwo.reflected
    have emitted := hTwo.emitted
    omega
  have hLowThree : carry H 3=1 := by
    have ordinary := hTwo.ordinary
    omega
  have hHighThree : carry H (N-3)=0 := by
    have highBound := hTwo.hiNextBound
    have reflected := hTwo.reflected
    have emitted := hTwo.emitted
    omega
  have hFourths :
      (A 2=3 ∧ A 3=3 ∧ H 3=4 ∧ carry H (N-4)=1) ∨
      (A 2=3 ∧ A 3=12 ∧ H 3=6 ∧ carry H (N-4)=0) ∨
      (A 2=12 ∧ A 3=3 ∧ H 3=7 ∧ carry H (N-4)=0) ∨
      (A 2=12 ∧ A 3=12 ∧ H 3=8 ∧ carry H (N-4)=1) := by
    have bound := hThree.aBound
    have highBound := hThree.hiNextBound
    have reflected := hThree.reflected
    have emitted := hThree.emitted
    omega
  have hLowFour : carry H 4=0 := by
    have ordinary := hThree.ordinary
    omega
  have hPositive : 0<h := by
    by_cases zero : h=0
    · have impossible : ActualColumns 0 0=1 := by
        simpa only [H,zero] using hHeadPorts.1
      change (7 : Nat)=1 at impossible
      omega
    · omega
  let u := b-3
  let U := ActualColumns u
  let M := ActualWidth u
  have uTime : h=u+1 := by dsimp [h,u]; omega
  have uAd : Admissible M U := actual_admissible u
  have uInitial : carry U 0=0 := rfl
  have uMap : ∀ j : Nat,nextColumns U M j=H j := by
    intro j
    have actual : nextColumns (ActualColumns u) (ActualWidth u) j=
        ActualColumns (u+1) j := rfl
    exact actual.trans (congrArg (fun v => ActualColumns v j) uTime.symm)
  have uWidthRaw : N=nextWidth U M := by
    have actual : ActualWidth (u+1)=nextWidth U M := rfl
    exact (congrArg ActualWidth uTime).trans actual
  have uGrowing : carry U M=1 := by
    have bit : carry U M≤1 :=
      carry_bounded U M uAd.2.2.1 M (Nat.le_refl M)
    by_cases flatMode : carry U M=0
    · have width : N=M := by
        simpa only [nextWidth,flatMode,if_true] using uWidthRaw
      have room : 6≤M := by omega
      have zero := actual_flat_cell U M 0 1 uAd (by omega) flatMode
        ((uMap 0).trans hHeadPorts.1)
      have positive := uAd.2.1
      have bound := zero.aBound
      have highBound := zero.hiNextBound
      have reflected := zero.reflected
      have emitted := zero.emitted
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,uInitial]
        at reflected emitted
      omega
    · omega
  have uWidth : N=M+1 := by
    simpa only [nextWidth,uGrowing,Nat.one_ne_zero,if_false] using uWidthRaw
  have uRoom : 5≤M := by omega
  have uZero := actual_grow_cell U M 0 1 uAd (by omega) uGrowing
    ((uMap 0).trans hHeadPorts.1)
  have uOne := actual_grow_cell U M 1 4 uAd (by omega) uGrowing
    ((uMap 1).trans hSecondPorts.1)
  have uTwo := actual_grow_cell U M 2 (H 2) uAd (by omega) uGrowing (uMap 2)
  have uThree := actual_grow_cell U M 3 (H 3) uAd (by omega) uGrowing (uMap 3)
  have uTerminal : extended U M M=1 := by
    simp only [extended,Nat.lt_irrefl,if_false,uGrowing]
  have uHeadPorts : U 0=10 ∧ carry U 1=1 := by
    have positive := uAd.2.1
    have bound := uZero.aBound
    have highBound := uZero.hiNextBound
    have ordinary := uZero.ordinary
    have reflected := uZero.reflected
    have emitted := uZero.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,uInitial]
      at ordinary reflected emitted
    omega
  have uSecondPorts :
      (U 1=3 ∧ carry U 2=0 ∧ carry U (M-1)=0) ∨
      (U 1=12 ∧ carry U 2=1 ∧ carry U (M-1)=1) := by
    have bound := uOne.aBound
    have highBound := uOne.hiNextBound
    have ordinary := uOne.ordinary
    have reflected := uOne.reflected
    have emitted := uOne.emitted
    have delayed := uZero.delayed
    omega
  have alphaBound : carry U (M-2)≤1 := uOne.hiNextBound
  have deltaBound : carry U (M-3)≤1 := uTwo.hiNextBound
  have epsilonBound : carry U (M-4)≤1 := uThree.hiNextBound
  have uThirds :
      (A 2=3 ∧ U 2=7+9*carry U (M-2)) ∨
      (A 2=12 ∧ U 2=8+9*carry U (M-2)) := by
    have bound := uTwo.aBound
    have reflected := uTwo.reflected
    have emitted := uTwo.emitted
    have delayed := uOne.delayed
    rcases uSecondPorts with first | second <;> omega
  have uLowThree : carry U 3=carry U (M-2) := by
    have ordinary := uTwo.ordinary
    rcases uSecondPorts with first | second <;> omega
  have removed : ¬ (A 2=3 ∧ A 3=3) := by
    intro both
    have sameFourth : H 3=4 := by omega
    have sameThird : U 2=7+9*carry U (M-2) := by omega
    have delayLower : 6≤extended U M (M-3) := by
      have delayed := uTwo.delayed
      have alphaCases : carry U (M-2)=0 ∨ carry U (M-2)=1 := by omega
      rcases alphaCases with alphaZero | alphaOne <;> omega
    have emitted := uThree.emitted
    omega
  have uModes :
      (A 2=3 ∧ A 3=12 ∧ U 2=16 ∧ U 3=9 ∧
        carry U (M-2)=1 ∧ carry U (M-3)=0 ∧ carry U (M-4)=0) ∨
      (A 2=12 ∧ A 3=3 ∧ U 2=17 ∧ U 3=9 ∧
        carry U (M-2)=1 ∧ carry U (M-3)=0 ∧ carry U (M-4)=0) ∨
      (A 2=12 ∧ A 3=12 ∧
        ((U 2=8 ∧ U 3=0 ∧ carry U (M-2)=0 ∧ carry U (M-3)=0) ∨
         (U 2=17 ∧ U 3=0 ∧ carry U (M-2)=1 ∧ carry U (M-3)=0) ∨
         (U 2=17 ∧ U 3=9 ∧ carry U (M-2)=1 ∧
           carry U (M-3)=1 ∧ carry U (M-4)=1))) := by
    have bound := uThree.aBound
    have reflected := uThree.reflected
    have emitted := uThree.emitted
    have delayed := uTwo.delayed
    have alphaCases : carry U (M-2)=0 ∨ carry U (M-2)=1 := by omega
    have deltaCases : carry U (M-3)=0 ∨ carry U (M-3)=1 := by omega
    rcases hFourths with first | second | third | fourth
    · omega
    · apply Or.inl
      rcases alphaCases with alphaZero | alphaOne <;>
        rcases deltaCases with deltaZero | deltaOne <;> omega
    · apply Or.inr
      apply Or.inl
      rcases alphaCases with alphaZero | alphaOne <;>
        rcases deltaCases with deltaZero | deltaOne <;> omega
    · apply Or.inr
      apply Or.inr
      refine ⟨by omega,by omega,?_⟩
      rcases alphaCases with alphaZero | alphaOne
      · apply Or.inl
        rcases deltaCases with deltaZero | deltaOne <;> omega
      · apply Or.inr
        rcases deltaCases with deltaZero | deltaOne
        · apply Or.inl
          omega
        · apply Or.inr
          omega
  have uLowFour :
      (U 3=0 ∧ carry U 4=0) ∨ (U 3=9 ∧ carry U 4=1) := by
    have ordinary := uThree.ordinary
    have inletBound := uThree.loBound
    have fourthCases : U 3=0 ∨ U 3=9 := by omega
    rcases fourthCases with zeroFourth | nineFourth
    · apply Or.inl
      exact ⟨zeroFourth,by omega⟩
    · apply Or.inr
      have inletOne : carry U 3=1 := by omega
      exact ⟨nineFourth,by omega⟩
  have finalHead : ActualHead (s+1)=10 := by
    have aAd : Admissible (ActualWidth s) A := actual_admissible s
    have aGrowing : carry A (ActualWidth s)=1 := held.2.1
    have aRoom : 0<ActualWidth s := aAd.1
    have aInitial : carry A 0=0 := rfl
    have aTerminal : extended A (ActualWidth s) (ActualWidth s)=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,aGrowing]
    have aHead : A 0=9 := held.1
    have aMap :
        nextColumns A (ActualWidth s) 0=ActualColumns (s+1) 0 := rfl
    have zero := actual_grow_cell A (ActualWidth s) 0
      (ActualColumns (s+1) 0) aAd aRoom aGrowing aMap
    have emitted := zero.emitted
    simp only [Nat.sub_zero,Nat.add_zero,aInitial] at emitted
    change ActualColumns (s+1) 0=10
    omega
  refine ⟨held,flat,?_,?_,pTime,hTime,uTime,uRoom,
    qAd,pAd,hAd,uAd,pFlat,hFlat,uGrowing,pWidth,hWidth,uWidth,
    pMap,hMap,uMap,pHeadPorts.1,pSecondPorts.1,
    pHeadPorts.2.1,pSecondPorts.2.1,pLowThree,pLowFour,
    pHeadPorts.2.2,pSecondPorts.2.2,pHighThree,pThirds,pFourths,
    hHeadPorts.1,hSecondPorts.1,hHeadPorts.2.1,hSecondPorts.2.1,
    hLowThree,hLowFour,hHeadPorts.2.2,hSecondPorts.2.2,hHighThree,
    hThirds,hFourths,uHeadPorts.1,uHeadPorts.2,uSecondPorts,uLowThree,
    uLowFour,alphaBound,deltaBound,epsilonBound,uModes,finalHead,removed⟩
  · dsimp [h] at hPositive
    omega
  · dsimp [p,h,u] at pTime hTime uTime ⊢
    omega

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

theorem five_step_excludes_three_three
    (b s : Nat) (held : FlatFourNineFiveStepAt b s) :
    ¬ (ActualColumns s 2=3 ∧ ActualColumns s 3=3) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,excluded⟩ := held
  exact excluded

def NineSixteenFiveStepAt (s : Nat) : Prop :=
  NineSixteenPredecessorAt s ∧
  ((FlatNineSixteenPredecessorAt (s-1) s ∧
      FlatFourNineFiveStepAt (s-1) s) ∨
    GrowingNineSixteenPredecessorAt (s-1) s) ∧
  ¬ (ActualColumns s 2=3 ∧ ActualColumns s 3=3)

theorem same_nine_sixteen_five_step
    (s : Nat) (held : NineSixteenPredecessorAt s) :
    NineSixteenFiveStepAt s := by
  obtain ⟨origin,_positive,_clock,_ad,_width,_map,modes,_forcing⟩ := held
  rcases modes with flat | growing
  · have detailed := same_flat_four_nine_five_step (s-1) s origin flat
    exact ⟨held,Or.inl ⟨flat,detailed⟩,
      five_step_excludes_three_three (s-1) s detailed⟩
  · refine ⟨held,Or.inr growing,?_⟩
    obtain ⟨_clock,_growth,_width,_room,third,fourth,_rest⟩ := growing
    omega

def FiveStepFreshOriginsAt (r : Nat) : Prop :=
  NineSixteenFreshOriginsAt r ∧
  ((∃ s : Nat,
      r=s+1 ∧ ActualHead s=9 ∧ ActualGrowth s=1 ∧
      ActualWidth r=ActualWidth s+1 ∧ NineSixteenFiveStepAt s) ∨
   (∃ s : Nat,
      r=s+2 ∧ ActualHead s=14 ∧ ActualHead (s+1)=5 ∧
      ActualGrowth s=1 ∧ ActualGrowth (s+1)=0 ∧
      ActualWidth r=ActualWidth s+1 ∧ FourteenTenSevenOriginAt s))

theorem same_five_step_fresh_origins
    (r : Nat) (held : NineSixteenFreshOriginsAt r) :
    FiveStepFreshOriginsAt r := by
  refine ⟨held,?_⟩
  rcases held.2 with nine | fourteen
  · obtain ⟨s,time,head,growing,width,profile⟩ := nine
    exact Or.inl ⟨s,time,head,growing,width,
      same_nine_sixteen_five_step s profile⟩
  · exact Or.inr fourteen

def FiveStepTraceAt (t J : Nat) (p : Nat → Nat) : Prop :=
  NineSixteenTraceAt t J p ∧
  ((columnSum p J 1=6 ∧ columnSum p J 2=10 ∧ columnSum p J 3=6) ∨
   (columnSum p J 1=15 ∧ columnSum p J 2=1)) ∧
  ∃ r count : Nat,
    t-6=r+4*count ∧ OuterTenEntry r ∧
    (∀ j,j≤count → ActualHead (r+4*j)=10) ∧
    (∀ j,j<count → FourStepTenReturn (r+4*j)) ∧
    J=ActualWidth r+count ∧
    ((∀ u,u<t-6 → ActualHead u≠10) → r=t-6 ∧ count=0) ∧
    (0<count →
      (r+4*(count-1))+4=t-6 ∧ ReturnedTenSixOneAt (r+4*(count-1))) ∧
    ((columnSum p J 1=15 ∨ columnSum p J 2=10) →
      count=0 ∧ r=t-6 ∧ OuterTenEntry (t-6)) ∧
    count=0 ∧ r=t-6 ∧ FiveStepFreshOriginsAt r

theorem same_five_step_trace
    (t J : Nat) (p : Nat → Nat) (held : NineSixteenTraceAt t J p) :
    FiveStepTraceAt t J p := by
  obtain ⟨_old,endpoint,r,count,clock,entry,heads,edges,width,first,
    last,oldZero,countZero,same,origins⟩ := held
  exact ⟨held,endpoint,r,count,clock,entry,heads,edges,width,first,
    last,oldZero,countZero,same,same_five_step_fresh_origins r origins⟩

def FlatSevenFiveStepAt
    (t K : Nat) (v w g : Nat → Nat) : Prop :=
  FlatSevenNinePredecessorAt t K v w g ∧
  ∃ (h : Nat → Nat) (H : Nat),
    Canonical (orbit 196 (t-5)) h H ∧
    SameIncomingDigits h v H K ∧ 5≤H ∧
    ((H=K ∧ OneSevenPorts (columnSum h H) H ∧
        columnSum v K 1=14 ∧ columnSum v K 2=14 ∧
        columnSum v K 3=14 ∧ carry (columnSum v K) 4=1 ∧
        ∃ (p : Nat → Nat) (J : Nat),
          Canonical (orbit 196 (t-6)) p J ∧
          SameIncomingDigits p h J H ∧ H=J+1 ∧
          FiveStepTraceAt t J p ∧
          Direct196Nongrowth.FirstHitIncomingElevenTemporal.OuterElevenEntry (t-2) ∧
          ActualColumns (t-5) 1=7 ∧ ActualColumns (t-4) 1=14 ∧
          ActualColumns (t-3) 1=9 ∧ ActualColumns (t-2) 1=9) ∨
     GrowingFlatZeroReturnAt
       (columnSum h H) (columnSum v K) (columnSum w K) (columnSum g K) H K)

theorem same_flat_seven_five_step
    (t K : Nat) (v w g : Nat → Nat)
    (held : FlatSevenNinePredecessorAt t K v w g) :
    FlatSevenFiveStepAt t K v w g := by
  obtain ⟨_old,h,H,hCanonical,hv,hRoom,modes⟩ := held
  refine ⟨held,h,H,hCanonical,hv,hRoom,?_⟩
  rcases modes with flat | growing
  · obtain ⟨width,hPorts,vSecond,vThird,vFourth,vLowFour,
      p,J,pCanonical,ph,pWidth,trace,entry,hSeven,vFourteen,wNine,gNine⟩ := flat
    exact Or.inl ⟨width,hPorts,vSecond,vThird,vFourth,vLowFour,
      p,J,pCanonical,ph,pWidth,same_five_step_trace t J p trace,
      entry,hSeven,vFourteen,wNine,gNine⟩
  · exact Or.inr growing

def ActualEarlierFiveStepAt
    (t W : Nat) (w g : Nat → Nat) : Prop :=
  ActualEarlierNinePredecessorAt t W w g ∧
  Mem Agent124.FwdW3.fset (wordPrefix (columnSum w W) 3) ∧
  ∃ (v : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (t-4)) v K ∧
    SameIncomingDigits v w K W ∧ 5≤K ∧
    Mem Agent124.FwdW3.fset (wordPrefix (columnSum v K) 3) ∧
    ((K=W ∧ carry (columnSum v K) K=0 ∧
        FlatFiveNineTenNineAt (columnSum v K) K ∧
        FlatSevenFiveStepAt t K v w g) ∨
     (K+1=W ∧ carry (columnSum v K) K=1 ∧
        GrowingFiveNineTenNineAt (columnSum v K) K ∧
        SevenImageOfGrowingZeroAt t K v ∧
        1≤carry (columnSum v K) (K-1)+
          carry (columnSum v K) (K-2) ∧
        carry (columnSum v K) (K-1)=1))

theorem same_supplied_five_step
    (t W : Nat) (w g : Nat → Nat)
    (held : ActualEarlierNinePredecessorAt t W w g) :
    ActualEarlierFiveStepAt t W w g := by
  obtain ⟨_old,known,v,K,vCanonical,vw,vRoom,vKnown,modes⟩ := held
  refine ⟨held,known,v,K,vCanonical,vw,vRoom,vKnown,?_⟩
  rcases modes with flat | growing
  · obtain ⟨width,vFlat,ports,previous⟩ := flat
    exact Or.inl ⟨width,vFlat,ports,
      same_flat_seven_five_step t K v w g previous⟩
  · exact Or.inr growing

theorem same_supplied_k2_1191_zero_five_step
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
    IncomingEntryProfiledRun t L 2 W d e g ∧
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
      ∧ (columnSum g W 3=0 → ActualEarlierFiveStepAt t W w g) := by
  obtain ⟨whole,wide,width,guarded,w,before,edge,preFlat,initial,
    departures,zeroThird,centers,earlier,flatReturn,noFour,seven,late,returned,
    noPositive,origins,predecessor⟩ :=
    same_supplied_k2_1191_zero_nine_predecessor
      t L d time canonical minimal palindrome W e g flat low incoming
      growing later profile prefix1191
  refine ⟨whole,wide,width,guarded,w,before,edge,preFlat,initial,
    departures,zeroThird,centers,earlier,flatReturn,noFour,seven,late,returned,
    noPositive,origins,predecessor,?_⟩
  intro atZero
  exact same_supplied_five_step t W w g (predecessor atZero)

end Direct196Nongrowth.TwoEntry1191ZeroNineFiveStep
