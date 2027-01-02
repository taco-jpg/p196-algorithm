import P196.Direct196Nongrowth.TwoEntry1191ZeroNineFiveStep

/-!
SOURCE_ONLY_UNCOMPILED.
Selected parent source f427548fa899fff75815524c5143bece24298f3e.
The ordinary fourth U carry is the corrected 0/0 or 9/1 disjunction.
The earlier four-step segment constructed here ends at U=b-3; it is not
the selected original return trace ending at s+1, five clocks later.
-/
namespace Direct196Nongrowth.TwoEntry1191ZeroNineFiveStepPrevious

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStep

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

private structure UBoundary (u : Nat) : Prop where
  room : 5≤ActualWidth u
  head : ActualHead u=10
  second : ActualColumns u 1=3 ∨ ActualColumns u 1=12
  profile :
    (ActualColumns u 2=16 ∧ ActualColumns u 3=9) ∨
    (ActualColumns u 2=17 ∧ ActualColumns u 3=9) ∨
    (ActualColumns u 2=17 ∧ ActualColumns u 3=0) ∨
    (ActualColumns u 2=8 ∧ ActualColumns u 3=0)

private theorem same_u_boundary (b s : Nat)
    (held : FlatFourNineFiveStepAt b s) : UBoundary (b-3) := by
  obtain ⟨_origin,_flat,_bRoom,_sTime,_bTime,_pTime,_hTime,uRoom,
    _qAd,_pAd,_hAd,_uAd,_pFlat,_hFlat,_uGrow,
    _qWidth,_pWidth,_hWidth,_pMap,_hMap,_uMap,
    _pHead,_pSecond,_pLowOne,_pLowTwo,_pLowThree,_pLowFour,
    _pHighOne,_pHighTwo,_pHighThree,_pThirds,_pFourths,
    _hHead,_hSecond,_hLowOne,_hLowTwo,_hLowThree,_hLowFour,
    _hHighOne,_hHighTwo,_hHighThree,_hThirds,_hFourths,
    uHead,_uLowOne,uSeconds,_uLowThree,_uLowFour,
    _alphaBound,_deltaBound,_epsilonBound,uModes,_lastHead,_excluded⟩ := held
  refine ⟨uRoom,uHead,?_,?_⟩
  · omega
  · omega

/-- The immediate predecessor and every used ordinary/reflected port are
on the same actual row u-1.  Neutral coefficient9 alternatives are kept. -/
def UFlatFiveAt (u : Nat) : Prop :=
  2≤u ∧
  Admissible (ActualWidth (u-1)) (ActualColumns (u-1)) ∧
  ActualWidth (u-1)=ActualWidth u ∧ ActualGrowth (u-1)=0 ∧
  (∀ j : Nat,
    nextColumns (ActualColumns (u-1)) (ActualWidth (u-1)) j=
      ActualColumns u j) ∧
  ActualHead (u-1)=5 ∧
  carry (ActualColumns (u-1)) 1=0 ∧
  carry (ActualColumns (u-1)) (ActualWidth (u-1)-1)=0 ∧
  carry (ActualColumns (u-1)) 2=0 ∧
  ((ActualColumns u 1=3 ∧ ActualColumns (u-1) 1=1 ∧
      carry (ActualColumns (u-1)) (ActualWidth (u-1)-2)=1 ∧
      carry (ActualColumns (u-1)) 3=1 ∧
      ((ActualColumns u 2=16 ∧ ActualColumns u 3=9 ∧
          ActualColumns (u-1) 2=18 ∧
          carry (ActualColumns (u-1)) (ActualWidth (u-1)-3)=0 ∧
          ((ActualColumns (u-1) 3=4 ∧ carry (ActualColumns (u-1)) 4=0) ∨
           (ActualColumns (u-1) 3=9 ∧ carry (ActualColumns (u-1)) 4=1)) ∧
          carry (ActualColumns (u-1)) (ActualWidth (u-1)-4)=0) ∨
       (ActualColumns u 2=17 ∧ ActualColumns u 3=9 ∧
          ActualColumns (u-1) 2=18 ∧
          carry (ActualColumns (u-1)) (ActualWidth (u-1)-3)=1 ∧
          ActualColumns (u-1) 3=14 ∧ carry (ActualColumns (u-1)) 4=1 ∧
          carry (ActualColumns (u-1)) (ActualWidth (u-1)-4)=0) ∨
       (ActualColumns u 2=17 ∧ ActualColumns u 3=0 ∧
          ActualColumns (u-1) 2=18 ∧
          carry (ActualColumns (u-1)) (ActualWidth (u-1)-3)=1 ∧
          ActualColumns (u-1) 3=9 ∧ carry (ActualColumns (u-1)) 4=1 ∧
          carry (ActualColumns (u-1)) (ActualWidth (u-1)-4)=1))) ∨
   (ActualColumns u 1=12 ∧ ActualColumns (u-1) 1=6 ∧
      carry (ActualColumns (u-1)) (ActualWidth (u-1)-2)=0 ∧
      carry (ActualColumns (u-1)) 3=0 ∧
      ((ActualColumns u 2=16 ∧ ActualColumns u 3=9 ∧
          ActualColumns (u-1) 2=8 ∧
          carry (ActualColumns (u-1)) (ActualWidth (u-1)-3)=0 ∧
          ActualColumns (u-1) 3=4 ∧ carry (ActualColumns (u-1)) 4=0 ∧
          carry (ActualColumns (u-1)) (ActualWidth (u-1)-4)=1) ∨
       (ActualColumns u 2=17 ∧ ActualColumns u 3=9 ∧
          ActualColumns (u-1) 2=8 ∧
          carry (ActualColumns (u-1)) (ActualWidth (u-1)-3)=1 ∧
          ((ActualColumns (u-1) 3=9 ∧ carry (ActualColumns (u-1)) 4=0) ∨
           (ActualColumns (u-1) 3=14 ∧ carry (ActualColumns (u-1)) 4=1)) ∧
          carry (ActualColumns (u-1)) (ActualWidth (u-1)-4)=1) ∨
       (ActualColumns u 2=17 ∧ ActualColumns u 3=0 ∧
          ActualColumns (u-1) 2=8 ∧
          carry (ActualColumns (u-1)) (ActualWidth (u-1)-3)=1 ∧
          ActualColumns (u-1) 3=10 ∧ carry (ActualColumns (u-1)) 4=1 ∧
          carry (ActualColumns (u-1)) (ActualWidth (u-1)-4)=0) ∨
       (ActualColumns u 2=8 ∧ ActualColumns u 3=0 ∧
          ActualColumns (u-1) 2=4 ∧
          carry (ActualColumns (u-1)) (ActualWidth (u-1)-3)=0 ∧
          ActualColumns (u-1) 3=0 ∧ carry (ActualColumns (u-1)) 4=0 ∧
          carry (ActualColumns (u-1)) (ActualWidth (u-1)-4)=0))))

private theorem actual_u_flat_five (u : Nat) (held : UBoundary u) :
    UFlatFiveAt u := by
  let U := ActualColumns u
  let M := ActualWidth u
  have uPositive : 0<u := by
    by_cases zero : u=0
    · have impossible : ActualHead 0=10 := by simpa only [zero] using held.head
      change (7 : Nat)=10 at impossible
      omega
    · omega
  obtain ⟨tClock,tAd,tMap,tWidthRaw⟩ := actual_previous u uPositive
  let T := ActualColumns (u-1)
  let N := ActualWidth (u-1)
  have tInitial : carry T 0=0 := rfl
  have second : U 1=3 ∨ U 1=12 := held.second
  have profile :
      (U 2=16 ∧ U 3=9) ∨ (U 2=17 ∧ U 3=9) ∨
      (U 2=17 ∧ U 3=0) ∨ (U 2=8 ∧ U 3=0) := held.profile
  have tFlat : carry T N=0 := by
    by_cases flat : carry T N=0
    · exact flat
    · have bit : carry T N≤1 :=
        carry_bounded T N tAd.2.2.1 N (Nat.le_refl N)
      have growing : carry T N=1 := by omega
      have width : M=N+1 := by
        simpa only [nextWidth,flat,if_false] using tWidthRaw
      have room : 4≤N := by have bound := held.room; omega
      have zero := actual_grow_cell T N 0 10 tAd (by omega) growing
        ((tMap 0).trans held.head)
      have one := actual_grow_cell T N 1 (U 1) tAd (by omega) growing (tMap 1)
      have two := actual_grow_cell T N 2 (U 2) tAd (by omega) growing (tMap 2)
      have three := actual_grow_cell T N 3 (U 3) tAd (by omega) growing (tMap 3)
      have terminal : extended T N N=1 := by
        simp only [extended,Nat.lt_irrefl,if_false,growing]
      have headPorts :
          T 0=9 ∧ carry T 1=0 ∧ carry T (N-1)=1 ∧
          extended T N (N-1)=0 := by
        have bound := zero.aBound
        have nextBound := zero.hiNextBound
        have ordinary := zero.ordinary
        have reflected := zero.reflected
        have delayed := zero.delayed
        have emitted := zero.emitted
        simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,tInitial]
          at ordinary reflected delayed emitted
        omega
      have secondPorts :
          U 1=3 ∧ T 1=13 ∧ carry T 2=1 ∧
          extended T N (N-2)=3+carry T (N-2) := by
        have bound := one.aBound
        have nextBound := one.hiNextBound
        have ordinary := one.ordinary
        have reflected := one.reflected
        have delayed := one.delayed
        have emitted := one.emitted
        omega
      have thirdOutput : U 2=8 ∧ U 3=0 := by
        have nextBound := one.hiNextBound
        have emitted := two.emitted
        omega
      have thirdPorts :
          T 2=4+9*carry T (N-2) ∧
          extended T N (N-3)≥3 := by
        have bound := two.aBound
        have inletBound := two.hiBound
        have nextBound := two.hiNextBound
        have reflected := two.reflected
        have delayed := two.delayed
        have emitted := two.emitted
        omega
      have emitted := three.emitted
      omega
  have tWidth : N=M := by
    have equal : M=N := by
      simpa only [nextWidth,tFlat,if_true] using tWidthRaw
    exact equal.symm
  have tRoom : 5≤N := by have bound := held.room; omega
  have zero := actual_flat_cell T N 0 10 tAd (by omega) tFlat
    ((tMap 0).trans held.head)
  have one := actual_flat_cell T N 1 (U 1) tAd (by omega) tFlat (tMap 1)
  have two := actual_flat_cell T N 2 (U 2) tAd (by omega) tFlat (tMap 2)
  have three := actual_flat_cell T N 3 (U 3) tAd (by omega) tFlat (tMap 3)
  have headPorts :
      T 0=5 ∧ carry T 1=0 ∧ carry T (N-1)=0 := by
    have bound := zero.aBound
    have nextBound := zero.hiNextBound
    have ordinary := zero.ordinary
    have reflected := zero.reflected
    have emitted := zero.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,tInitial]
      at ordinary reflected emitted
    omega
  have secondPorts :
      carry T 2=0 ∧
      ((U 1=3 ∧ T 1=1 ∧ carry T (N-2)=1) ∨
       (U 1=12 ∧ T 1=6 ∧ carry T (N-2)=0)) := by
    have bound := one.aBound
    have nextBound := one.hiNextBound
    have ordinary := one.ordinary
    have reflected := one.reflected
    have emitted := one.emitted
    omega
  have tPositive : 0<u-1 := by
    by_cases zeroTime : u-1=0
    · have impossible : ActualColumns 0 0=5 := by
        simpa only [T,zeroTime] using headPorts.1
      change (7 : Nat)=5 at impossible
      omega
    · omega
  refine ⟨by omega,tAd,tWidth,tFlat,tMap,headPorts.1,
    headPorts.2.1,headPorts.2.2,secondPorts.1,?_⟩
  have twoBound := two.aBound
  have twoNextBound := two.hiNextBound
  have twoOrdinary := two.ordinary
  have twoReflected := two.reflected
  have twoEmitted := two.emitted
  have threeBound := three.aBound
  have threeNextBound := three.hiNextBound
  have threeOrdinary := three.ordinary
  have threeReflected := three.reflected
  have threeEmitted := three.emitted
  omega

theorem same_five_step_flat_five (b s : Nat)
    (held : FlatFourNineFiveStepAt b s) :
    FlatFourNineFiveStepAt b s ∧ UFlatFiveAt (b-3) ∧
    (ActualColumns (b-3) 2=8 → ActualColumns (b-3) 1=12) := by
  have prior := actual_u_flat_five (b-3) (same_u_boundary b s held)
  refine ⟨held,prior,?_⟩
  intro thirdEight
  obtain ⟨_time,_ad,_width,_flat,_map,_head,_lowOne,_highOne,
    _lowTwo,modes⟩ := prior
  omega

def UFlatTwoAt (u : Nat) : Prop :=
  3≤u ∧
  Admissible (ActualWidth (u-2)) (ActualColumns (u-2)) ∧
  ActualWidth (u-2)=ActualWidth u ∧ ActualGrowth (u-2)=0 ∧
  (∀ j : Nat,
    nextColumns (ActualColumns (u-2)) (ActualWidth (u-2)) j=
      ActualColumns (u-1) j) ∧
  ActualHead (u-2)=2 ∧ carry (ActualColumns (u-2)) 1=0 ∧
  carry (ActualColumns (u-2)) (ActualWidth (u-2)-1)=1 ∧
  carry (ActualColumns (u-2)) 2=1 ∧
  ((ActualColumns u 1=3 ∧ ActualColumns (u-2) 1=10 ∧
      carry (ActualColumns (u-2)) (ActualWidth (u-2)-2)=1 ∧
      ActualColumns (u-2) 2=18 ∧ carry (ActualColumns (u-2)) 3=1 ∧
      carry (ActualColumns (u-2)) (ActualWidth (u-2)-3)=1 ∧
      carry (ActualColumns (u-2)) 4=1 ∧
      ((ActualColumns (u-1) 3=4 ∧ ActualColumns (u-2) 3=11 ∧
          carry (ActualColumns (u-2)) (ActualWidth (u-2)-4)=1) ∨
       (ActualColumns (u-1) 3=9 ∧ ActualColumns (u-2) 3=14 ∧
          carry (ActualColumns (u-2)) (ActualWidth (u-2)-4)=0) ∨
       (ActualColumns (u-1) 3=14 ∧ ActualColumns (u-2) 3=16 ∧
          carry (ActualColumns (u-2)) (ActualWidth (u-2)-4)=1))) ∨
   (ActualColumns u 1=12 ∧ ActualColumns (u-2) 1=13 ∧
      carry (ActualColumns (u-2)) (ActualWidth (u-2)-2)=0 ∧
      carry (ActualColumns (u-2)) 3=0 ∧
      carry (ActualColumns (u-2)) (ActualWidth (u-2)-3)=1 ∧
      ((ActualColumns u 2=8 ∧ ActualColumns (u-2) 2=1) ∨
       ((ActualColumns u 2=16 ∨ ActualColumns u 2=17) ∧
          ActualColumns (u-2) 2=3)) ∧
      ((ActualColumns (u-1) 3=4 ∧ ActualColumns (u-2) 3=12 ∧
          carry (ActualColumns (u-2)) 4=1 ∧
          carry (ActualColumns (u-2)) (ActualWidth (u-2)-4)=0) ∨
       (ActualColumns (u-1) 3=9 ∧
          ((ActualColumns (u-2) 3=9 ∧ carry (ActualColumns (u-2)) 4=0) ∨
           (ActualColumns (u-2) 3=14 ∧ carry (ActualColumns (u-2)) 4=1)) ∧
          carry (ActualColumns (u-2)) (ActualWidth (u-2)-4)=1) ∨
       (ActualColumns (u-1) 3=14 ∧ ActualColumns (u-2) 3=17 ∧
          carry (ActualColumns (u-2)) 4=1 ∧
          carry (ActualColumns (u-2)) (ActualWidth (u-2)-4)=0) ∨
       (ActualColumns (u-1) 3=10 ∧ ActualColumns (u-2) 3=15 ∧
          carry (ActualColumns (u-2)) 4=1 ∧
          carry (ActualColumns (u-2)) (ActualWidth (u-2)-4)=0) ∨
       (ActualColumns (u-1) 3=0 ∧ ActualColumns (u-2) 3=10 ∧
          carry (ActualColumns (u-2)) 4=1 ∧
          carry (ActualColumns (u-2)) (ActualWidth (u-2)-4)=0))))

def UGrowingFourteenAt (u : Nat) : Prop :=
  3≤u ∧ 4≤ActualWidth (u-2) ∧
  Admissible (ActualWidth (u-2)) (ActualColumns (u-2)) ∧
  ActualWidth u=ActualWidth (u-2)+1 ∧ ActualGrowth (u-2)=1 ∧
  (∀ j : Nat,
    nextColumns (ActualColumns (u-2)) (ActualWidth (u-2)) j=
      ActualColumns (u-1) j) ∧
  ActualHead (u-2)=14 ∧ carry (ActualColumns (u-2)) 1=1 ∧
  ActualColumns u 1=12 ∧ ActualColumns u 2=17 ∧
  ((ActualColumns (u-2) 1=1 ∧ carry (ActualColumns (u-2)) 2=0 ∧
      carry (ActualColumns (u-2)) (ActualWidth (u-2)-1)=0) ∨
   (ActualColumns (u-2) 1=10 ∧ carry (ActualColumns (u-2)) 2=1 ∧
      carry (ActualColumns (u-2)) (ActualWidth (u-2)-1)=1)) ∧
  ActualColumns (u-2) 2=
    7+9*carry (ActualColumns (u-2)) (ActualWidth (u-2)-2) ∧
  carry (ActualColumns (u-2)) 3=
    carry (ActualColumns (u-2)) (ActualWidth (u-2)-2) ∧
  carry (ActualColumns (u-2)) 4=
    carry (ActualColumns (u-2)) (ActualWidth (u-2)-3) ∧
  carry (ActualColumns (u-2)) (ActualWidth (u-2)-2)≤1 ∧
  carry (ActualColumns (u-2)) (ActualWidth (u-2)-3)≤1 ∧
  carry (ActualColumns (u-2)) (ActualWidth (u-2)-4)≤1 ∧
  ((ActualColumns u 3=0 ∧ ActualColumns (u-1) 3=10 ∧
      ActualColumns (u-2) 3=
        3+9*carry (ActualColumns (u-2)) (ActualWidth (u-2)-3)) ∨
   (ActualColumns u 3=9 ∧
      ((ActualColumns (u-1) 3=9 ∧
          ActualColumns (u-2) 3=
            2+9*carry (ActualColumns (u-2)) (ActualWidth (u-2)-3)) ∨
       (ActualColumns (u-1) 3=14 ∧
          ActualColumns (u-2) 3=
            7+9*carry (ActualColumns (u-2)) (ActualWidth (u-2)-3)))))

private theorem actual_u_two_or_fourteen (u : Nat) (held : UBoundary u)
    (previous : UFlatFiveAt u) : UFlatTwoAt u ∨ UGrowingFourteenAt u := by
  obtain ⟨uTime,_tAd,tWidth,_tFlat,_tMap,tHead,_tLowOne,_tHighOne,_tLowTwo,tModes⟩ :=
    previous
  let U := ActualColumns u
  let T := ActualColumns (u-1)
  let R := ActualColumns (u-2)
  let M := ActualWidth u
  let N := ActualWidth (u-2)
  obtain ⟨rClock,rAd,rMap,rWidthRaw⟩ := actual_previous (u-1) (by omega)
  have rIndex : (u-1)-1=u-2 := by omega
  rw [rIndex] at rClock rAd rMap rWidthRaw
  have rInitial : carry R 0=0 := rfl
  have tSecond : T 1=1 ∨ T 1=6 := by omega
  by_cases rFlat : carry R N=0
  · have rWidth : N=M := by
      have equal : ActualWidth (u-1)=N := by
        simpa only [nextWidth,rFlat,if_true] using rWidthRaw
      omega
    have room : 5≤N := by have bound := held.room; omega
    have zero := actual_flat_cell R N 0 5 rAd (by omega) rFlat
      ((rMap 0).trans tHead)
    have one := actual_flat_cell R N 1 (T 1) rAd (by omega) rFlat (rMap 1)
    have two := actual_flat_cell R N 2 (T 2) rAd (by omega) rFlat (rMap 2)
    have three := actual_flat_cell R N 3 (T 3) rAd (by omega) rFlat (rMap 3)
    have headPorts :
        R 0=2 ∧ carry R 1=0 ∧ carry R (N-1)=1 := by
      have bound := zero.aBound
      have nextBound := zero.hiNextBound
      have ordinary := zero.ordinary
      have reflected := zero.reflected
      have emitted := zero.emitted
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,rInitial]
        at ordinary reflected emitted
      omega
    have secondPorts :
        carry R 2=1 ∧
        ((T 1=1 ∧ R 1=10 ∧ carry R (N-2)=1) ∨
         (T 1=6 ∧ R 1=13 ∧ carry R (N-2)=0)) := by
      have bound := one.aBound
      have nextBound := one.hiNextBound
      have ordinary := one.ordinary
      have reflected := one.reflected
      have emitted := one.emitted
      omega
    have rPositive : 0<u-2 := by
      by_cases zeroTime : u-2=0
      · have impossible : ActualColumns 0 0=2 := by
          simpa only [R,zeroTime] using headPorts.1
        change (7 : Nat)=2 at impossible
        omega
      · omega
    apply Or.inl
    refine ⟨by omega,rAd,rWidth,rFlat,rMap,headPorts.1,
      headPorts.2.1,headPorts.2.2,secondPorts.1,?_⟩
    have twoBound := two.aBound
    have twoNextBound := two.hiNextBound
    have twoOrdinary := two.ordinary
    have twoReflected := two.reflected
    have twoEmitted := two.emitted
    have threeBound := three.aBound
    have threeNextBound := three.hiNextBound
    have threeOrdinary := three.ordinary
    have threeReflected := three.reflected
    have threeEmitted := three.emitted
    omega
  · have bit : carry R N≤1 :=
      carry_bounded R N rAd.2.2.1 N (Nat.le_refl N)
    have growing : carry R N=1 := by omega
    have rWidth : M=N+1 := by
      have equal : ActualWidth (u-1)=N+1 := by
        simpa only [nextWidth,rFlat,if_false] using rWidthRaw
      omega
    have room : 4≤N := by have bound := held.room; omega
    have zero := actual_grow_cell R N 0 5 rAd (by omega) growing
      ((rMap 0).trans tHead)
    have one := actual_grow_cell R N 1 (T 1) rAd (by omega) growing (rMap 1)
    have two := actual_grow_cell R N 2 (T 2) rAd (by omega) growing (rMap 2)
    have three := actual_grow_cell R N 3 (T 3) rAd (by omega) growing (rMap 3)
    have terminal : extended R N N=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    have headPorts :
        R 0=14 ∧ carry R 1=1 ∧
        extended R N (N-1)=4+carry R (N-1) := by
      have bound := zero.aBound
      have nextBound := zero.hiNextBound
      have ordinary := zero.ordinary
      have reflected := zero.reflected
      have delayed := zero.delayed
      have emitted := zero.emitted
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,rInitial]
        at ordinary reflected delayed emitted
      omega
    have secondPorts :
        T 1=6 ∧ U 1=12 ∧
        ((R 1=1 ∧ carry R 2=0 ∧ carry R (N-1)=0) ∨
         (R 1=10 ∧ carry R 2=1 ∧ carry R (N-1)=1)) ∧
        extended R N (N-2)=1+carry R (N-2)-carry R 2 := by
      have bound := one.aBound
      have inletBound := one.hiBound
      have nextBound := one.hiNextBound
      have ordinary := one.ordinary
      have reflected := one.reflected
      have delayed := one.delayed
      have emitted := one.emitted
      omega
    have notEight : U 2≠8 := by
      intro thirdEight
      have target : T 2=4 ∧ T 3=0 := by omega
      have nextBound := two.hiNextBound
      have bound := two.aBound
      have inletBound := two.hiBound
      have reflected := two.reflected
      have delayed := two.delayed
      have emitted := two.emitted
      have fourth := three.emitted
      omega
    have notSixteen : U 2≠16 := by
      intro thirdSixteen
      have target : T 2=8 ∧ T 3=4 := by omega
      have nextBound := two.hiNextBound
      have bound := two.aBound
      have inletBound := two.hiBound
      have reflected := two.reflected
      have delayed := two.delayed
      have emitted := two.emitted
      have fourth := three.emitted
      omega
    have uThird : U 2=17 := by omega
    have tThird : T 2=8 := by omega
    have thirdPorts :
        R 2=7+9*carry R (N-2) ∧
        carry R 3=carry R (N-2) ∧
        extended R N (N-3)=7+carry R (N-3)-carry R (N-2) := by
      have bound := two.aBound
      have inletBound := two.hiBound
      have nextBound := two.hiNextBound
      have ordinary := two.ordinary
      have reflected := two.reflected
      have delayed := two.delayed
      have emitted := two.emitted
      omega
    have rPositive : 0<u-2 := by
      by_cases zeroTime : u-2=0
      · have impossible : ActualColumns 0 0=14 := by
          simpa only [R,zeroTime] using headPorts.1
        change (7 : Nat)=14 at impossible
        omega
      · omega
    apply Or.inr
    refine ⟨by omega,room,rAd,rWidth,growing,rMap,headPorts.1,
      headPorts.2.1,secondPorts.2.1,uThird,secondPorts.2.2.1,
      thirdPorts.1,thirdPorts.2.1,?_,two.hiBound,three.hiBound,
      three.hiNextBound,?_⟩
    · have bound := three.aBound
      have inletBound := three.hiBound
      have nextBound := three.hiNextBound
      have ordinary := three.ordinary
      have reflected := three.reflected
      have emitted := three.emitted
      omega
    · have bound := three.aBound
      have inletBound := three.hiBound
      have nextBound := three.hiNextBound
      have ordinary := three.ordinary
      have reflected := three.reflected
      have emitted := three.emitted
      omega

/-- This is an actual FourStepTenReturn ending at u, with the same four
predecessor rows, their real widths, and the surviving neutral9 ports. -/
def UFourStepAt (u : Nat) : Prop :=
  UFlatTwoAt u ∧ 4≤u ∧ FourStepTenReturn (u-4) ∧
  Admissible (ActualWidth (u-3)) (ActualColumns (u-3)) ∧
  Admissible (ActualWidth (u-4)) (ActualColumns (u-4)) ∧
  ActualWidth (u-3)=ActualWidth u ∧
  ActualWidth u=ActualWidth (u-4)+1 ∧
  ActualGrowth (u-3)=0 ∧ ActualGrowth (u-4)=1 ∧
  (∀ j : Nat,
    nextColumns (ActualColumns (u-3)) (ActualWidth (u-3)) j=
      ActualColumns (u-2) j) ∧
  (∀ j : Nat,
    nextColumns (ActualColumns (u-4)) (ActualWidth (u-4)) j=
      ActualColumns (u-3) j) ∧
  ActualHead (u-3)=1 ∧ ActualHead (u-4)=10 ∧
  carry (ActualColumns (u-3)) 1=0 ∧ carry (ActualColumns (u-3)) 2=0 ∧
  carry (ActualColumns (u-3)) (ActualWidth (u-3)-1)=0 ∧
  carry (ActualColumns (u-4)) 1=1 ∧
  carry (ActualColumns (u-4)) 3=
    carry (ActualColumns (u-4)) (ActualWidth (u-4)-2) ∧
  carry (ActualColumns (u-4)) (ActualWidth (u-4)-2)≤1 ∧
  carry (ActualColumns (u-4)) (ActualWidth (u-4)-3)≤1 ∧
  carry (ActualColumns (u-4)) (ActualWidth (u-4)-4)≤1 ∧
  ActualColumns (u-3) 3≤16 ∧
  ((ActualColumns u 1=3 ∧
      ((ActualColumns (u-4) 1=4 ∧ carry (ActualColumns (u-4)) 2=0 ∧
          carry (ActualColumns (u-4)) (ActualWidth (u-4)-1)=0) ∨
       (ActualColumns (u-4) 1=13 ∧ carry (ActualColumns (u-4)) 2=1 ∧
          carry (ActualColumns (u-4)) (ActualWidth (u-4)-1)=1))) ∨
   (ActualColumns u 1=12 ∧
      ((ActualColumns (u-4) 1=5 ∧ carry (ActualColumns (u-4)) 2=0 ∧
          carry (ActualColumns (u-4)) (ActualWidth (u-4)-1)=0) ∨
       (ActualColumns (u-4) 1=14 ∧ carry (ActualColumns (u-4)) 2=1 ∧
          carry (ActualColumns (u-4)) (ActualWidth (u-4)-1)=1)))) ∧
  ((ActualColumns u 1=3 ∧ ActualColumns (u-3) 1=5 ∧
      ActualColumns (u-3) 2=9 ∧ carry (ActualColumns (u-3)) 3=0 ∧
      carry (ActualColumns (u-3)) 4=0 ∧
      carry (ActualColumns (u-3)) (ActualWidth (u-3)-2)=0 ∧
      carry (ActualColumns (u-3)) (ActualWidth (u-3)-3)=0 ∧
      ActualColumns (u-4) 2=
        5+9*carry (ActualColumns (u-4)) (ActualWidth (u-4)-2) ∧
      ((ActualColumns (u-2) 3=11 ∧ ActualColumns (u-3) 3=5 ∧
          carry (ActualColumns (u-3)) (ActualWidth (u-3)-4)=1) ∨
       (ActualColumns (u-2) 3=14 ∧ ActualColumns (u-3) 3=7 ∧
          carry (ActualColumns (u-3)) (ActualWidth (u-3)-4)=0) ∨
       (ActualColumns (u-2) 3=16 ∧ ActualColumns (u-3) 3=8 ∧
          carry (ActualColumns (u-3)) (ActualWidth (u-3)-4)=0))) ∨
   (ActualColumns u 1=12 ∧ ActualColumns (u-3) 1=6 ∧
      carry (ActualColumns (u-3)) 3=1 ∧ carry (ActualColumns (u-3)) 4=1 ∧
      carry (ActualColumns (u-3)) (ActualWidth (u-3)-2)=1 ∧
      carry (ActualColumns (u-3)) (ActualWidth (u-3)-3)=1 ∧
      ((ActualColumns u 2=16 ∧ ActualColumns u 3=9 ∧
          ActualColumns (u-3) 2=11 ∧ ActualColumns (u-1) 3=4 ∧
          ActualColumns (u-2) 3=12 ∧ ActualColumns (u-3) 3=15 ∧
          carry (ActualColumns (u-3)) (ActualWidth (u-3)-4)=1 ∧
          ActualColumns (u-4) 2=
            6+9*carry (ActualColumns (u-4)) (ActualWidth (u-4)-2)) ∨
       (ActualColumns u 2=17 ∧ ActualColumns u 3=9 ∧
          ActualColumns (u-3) 2=11 ∧ ActualColumns (u-1) 3=9 ∧
          ActualColumns (u-4) 2=
            6+9*carry (ActualColumns (u-4)) (ActualWidth (u-4)-2) ∧
          ((ActualColumns (u-2) 3=9 ∧ ActualColumns (u-3) 3=14 ∧
              carry (ActualColumns (u-3)) (ActualWidth (u-3)-4)=0) ∨
           (ActualColumns (u-2) 3=14 ∧ ActualColumns (u-3) 3=16 ∧
              carry (ActualColumns (u-3)) (ActualWidth (u-3)-4)=1))) ∨
       (ActualColumns u 2=8 ∧ ActualColumns u 3=0 ∧
          ActualColumns (u-3) 2=10 ∧ ActualColumns (u-1) 3=0 ∧
          ActualColumns (u-2) 3=10 ∧ ActualColumns (u-3) 3=14 ∧
          carry (ActualColumns (u-3)) (ActualWidth (u-3)-4)=1 ∧
          ActualColumns (u-4) 2=
            5+9*carry (ActualColumns (u-4)) (ActualWidth (u-4)-2))))) ∧
  (ActualColumns (u-3) 3=16 →
    ActualColumns (u-4) 2=6 ∧ ActualColumns (u-4) 3=9 ∧
    carry (ActualColumns (u-4)) 3=0 ∧ carry (ActualColumns (u-4)) 4=0 ∧
    carry (ActualColumns (u-4)) (ActualWidth (u-4)-2)=0 ∧
    carry (ActualColumns (u-4)) (ActualWidth (u-4)-3)=1 ∧
    carry (ActualColumns (u-4)) (ActualWidth (u-4)-4)=1)

private theorem actual_u_four_step (u : Nat) (held : UBoundary u)
    (previous : UFlatFiveAt u) (twoPrior : UFlatTwoAt u) :
    UFourStepAt u := by
  have wholeTwo := twoPrior
  obtain ⟨_tTime,_tAd,tWidth,tFlat,_tMap,tHead,_tLowOne,
    _tHighOne,_tLowTwo,tModes⟩ := previous
  obtain ⟨uTime,_rAd,rWidth,rFlat,_rMap,rHead,_rLowOne,
    _rHighOne,_rLowTwo,rModes⟩ := twoPrior
  let U := ActualColumns u
  let T := ActualColumns (u-1)
  let R := ActualColumns (u-2)
  let Q := ActualColumns (u-3)
  let M := ActualWidth u
  let N := ActualWidth (u-3)
  obtain ⟨qClock,qAd,qMap,qWidthRaw⟩ := actual_previous (u-2) (by omega)
  have qIndex : (u-2)-1=u-3 := by omega
  rw [qIndex] at qClock qAd qMap qWidthRaw
  have qInitial : carry Q 0=0 := rfl
  have rSecond : R 1=10 ∨ R 1=13 := by omega
  have qFlat : carry Q N=0 := by
    by_cases flat : carry Q N=0
    · exact flat
    · have bit : carry Q N≤1 :=
        carry_bounded Q N qAd.2.2.1 N (Nat.le_refl N)
      have growing : carry Q N=1 := by omega
      have width : M=N+1 := by
        have equal : ActualWidth (u-2)=N+1 := by
          simpa only [nextWidth,flat,if_false] using qWidthRaw
        omega
      have room : 4≤N := by have bound := held.room; omega
      have zero := actual_grow_cell Q N 0 2 qAd (by omega) growing
        ((qMap 0).trans rHead)
      have one := actual_grow_cell Q N 1 (R 1) qAd (by omega) growing (qMap 1)
      have two := actual_grow_cell Q N 2 (R 2) qAd (by omega) growing (qMap 2)
      have three := actual_grow_cell Q N 3 (R 3) qAd (by omega) growing (qMap 3)
      have terminal : extended Q N N=1 := by
        simp only [extended,Nat.lt_irrefl,if_false,growing]
      have headPorts :
          Q 0=11 ∧ carry Q 1=1 ∧
          extended Q N (N-1)=1+carry Q (N-1) := by
        have bound := zero.aBound
        have nextBound := zero.hiNextBound
        have ordinary := zero.ordinary
        have reflected := zero.reflected
        have delayed := zero.delayed
        have emitted := zero.emitted
        simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,qInitial]
          at ordinary reflected delayed emitted
        omega
      have secondPorts :
          R 1=10 ∧ U 1=3 ∧
          ((Q 1=8 ∧ carry Q 2=0 ∧ carry Q (N-1)=0) ∨
           (Q 1=17 ∧ carry Q 2=1 ∧ carry Q (N-1)=1)) ∧
          extended Q N (N-2)=8+carry Q (N-2)-carry Q 2 := by
        have bound := one.aBound
        have inletBound := one.hiBound
        have nextBound := one.hiNextBound
        have ordinary := one.ordinary
        have reflected := one.reflected
        have delayed := one.delayed
        have emitted := one.emitted
        omega
      have targetThird : R 2=18 := by omega
      have thirdPorts :
          Q 1=8 ∧ Q 2=9 ∧ carry Q 3=0 ∧
          carry Q (N-2)=1 ∧ carry Q (N-3)=1 ∧
          extended Q N (N-3)=0 := by
        have bound := two.aBound
        have inletBound := two.hiBound
        have nextBound := two.hiNextBound
        have ordinary := two.ordinary
        have reflected := two.reflected
        have delayed := two.delayed
        have emitted := two.emitted
        omega
      have lower : 11≤R 3 := by omega
      have emitted := three.emitted
      omega
  have qWidth : N=M := by
    have equal : ActualWidth (u-2)=N := by
      simpa only [nextWidth,qFlat,if_true] using qWidthRaw
    omega
  have qRoom : 5≤N := by have bound := held.room; omega
  have qZero := actual_flat_cell Q N 0 2 qAd (by omega) qFlat
    ((qMap 0).trans rHead)
  have qOne := actual_flat_cell Q N 1 (R 1) qAd (by omega) qFlat (qMap 1)
  have qTwo := actual_flat_cell Q N 2 (R 2) qAd (by omega) qFlat (qMap 2)
  have qThree := actual_flat_cell Q N 3 (R 3) qAd (by omega) qFlat (qMap 3)
  have qHeadPorts : Q 0=1 ∧ carry Q 1=0 ∧ carry Q (N-1)=0 := by
    have bound := qZero.aBound
    have nextBound := qZero.hiNextBound
    have ordinary := qZero.ordinary
    have reflected := qZero.reflected
    have emitted := qZero.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,qInitial]
      at ordinary reflected emitted
    omega
  have qSecondPorts :
      carry Q 2=0 ∧
      ((U 1=3 ∧ Q 1=5 ∧ carry Q (N-2)=0) ∨
       (U 1=12 ∧ Q 1=6 ∧ carry Q (N-2)=1)) := by
    have bound := qOne.aBound
    have nextBound := qOne.hiNextBound
    have ordinary := qOne.ordinary
    have reflected := qOne.reflected
    have emitted := qOne.emitted
    omega
  have qThirdPorts :
      (U 1=3 ∧ Q 2=9 ∧ carry Q 3=0 ∧ carry Q (N-3)=0) ∨
      (U 1=12 ∧ carry Q 3=1 ∧ carry Q (N-3)=1 ∧
        ((U 2=8 ∧ Q 2=10) ∨
         ((U 2=16 ∨ U 2=17) ∧ Q 2=11))) := by
    have bound := qTwo.aBound
    have nextBound := qTwo.hiNextBound
    have ordinary := qTwo.ordinary
    have reflected := qTwo.reflected
    have emitted := qTwo.emitted
    omega
  have qPositive : 0<u-3 := by
    by_cases zeroTime : u-3=0
    · have impossible : ActualColumns 0 0=1 := by
        simpa only [Q,zeroTime] using qHeadPorts.1
      change (7 : Nat)=1 at impossible
      omega
    · omega
  let Z := ActualColumns (u-4)
  let J := ActualWidth (u-4)
  obtain ⟨zClock,zAd,zMap,zWidthRaw⟩ := actual_previous (u-3) qPositive
  have zIndex : (u-3)-1=u-4 := by omega
  rw [zIndex] at zClock zAd zMap zWidthRaw
  have zInitial : carry Z 0=0 := rfl
  have zGrowing : carry Z J=1 := by
    have bit : carry Z J≤1 :=
      carry_bounded Z J zAd.2.2.1 J (Nat.le_refl J)
    by_cases flat : carry Z J=0
    · have width : N=J := by
        simpa only [nextWidth,flat,if_true] using zWidthRaw
      have room : 5≤J := by omega
      have zero := actual_flat_cell Z J 0 1 zAd (by omega) flat
        ((zMap 0).trans qHeadPorts.1)
      have positive := zAd.2.1
      have bound := zero.aBound
      have nextBound := zero.hiNextBound
      have reflected := zero.reflected
      have emitted := zero.emitted
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,zInitial]
        at reflected emitted
      omega
    · omega
  have zWidth : M=J+1 := by
    have equal : N=J+1 := by
      simpa only [nextWidth,zGrowing,Nat.one_ne_zero,if_false] using zWidthRaw
    omega
  have zRoom : 4≤J := by have bound := held.room; omega
  have zZero := actual_grow_cell Z J 0 1 zAd (by omega) zGrowing
    ((zMap 0).trans qHeadPorts.1)
  have zOne := actual_grow_cell Z J 1 (Q 1) zAd (by omega) zGrowing (zMap 1)
  have zTwo := actual_grow_cell Z J 2 (Q 2) zAd (by omega) zGrowing (zMap 2)
  have zThree := actual_grow_cell Z J 3 (Q 3) zAd (by omega) zGrowing (zMap 3)
  have zTerminal : extended Z J J=1 := by
    simp only [extended,Nat.lt_irrefl,if_false,zGrowing]
  have zHeadPorts :
      Z 0=10 ∧ carry Z 1=1 ∧
      extended Z J (J-1)=carry Z (J-1) := by
    have bound := zZero.aBound
    have nextBound := zZero.hiNextBound
    have ordinary := zZero.ordinary
    have reflected := zZero.reflected
    have delayed := zZero.delayed
    have emitted := zZero.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,zInitial]
      at ordinary reflected delayed emitted
    omega
  have zSecondPorts :
      ((U 1=3 ∧
          ((Z 1=4 ∧ carry Z 2=0 ∧ carry Z (J-1)=0) ∨
           (Z 1=13 ∧ carry Z 2=1 ∧ carry Z (J-1)=1))) ∨
       (U 1=12 ∧
          ((Z 1=5 ∧ carry Z 2=0 ∧ carry Z (J-1)=0) ∨
           (Z 1=14 ∧ carry Z 2=1 ∧ carry Z (J-1)=1)))) ∧
      extended Z J (J-2)+carry Z 2=Q 1-1+carry Z (J-2) := by
    have bound := zOne.aBound
    have inletBound := zOne.hiBound
    have nextBound := zOne.hiNextBound
    have ordinary := zOne.ordinary
    have reflected := zOne.reflected
    have delayed := zOne.delayed
    have emitted := zOne.emitted
    omega
  have zThirdPorts :
      carry Z 3=carry Z (J-2) ∧
      (((Q 2=9 ∨ Q 2=10) ∧ Z 2=5+9*carry Z (J-2)) ∨
       (Q 2=11 ∧ Z 2=6+9*carry Z (J-2))) ∧
      extended Z J (J-3)≤7 := by
    have bound := zTwo.aBound
    have inletBound := zTwo.hiBound
    have nextBound := zTwo.hiNextBound
    have ordinary := zTwo.ordinary
    have reflected := zTwo.reflected
    have delayed := zTwo.delayed
    have emitted := zTwo.emitted
    omega
  have qFourthUpper : Q 3≤16 := by
    have emitted := zThree.emitted
    omega
  have peakPorts : Q 3=16 →
      Z 2=6 ∧ Z 3=9 ∧ carry Z 3=0 ∧ carry Z 4=0 ∧
      carry Z (J-2)=0 ∧ carry Z (J-3)=1 ∧ carry Z (J-4)=1 := by
    intro peak
    have twoBound := zTwo.aBound
    have twoInletBound := zTwo.hiBound
    have twoNextBound := zTwo.hiNextBound
    have twoDelayed := zTwo.delayed
    have threeBound := zThree.aBound
    have threeNextBound := zThree.hiNextBound
    have threeOrdinary := zThree.ordinary
    have threeReflected := zThree.reflected
    have threeEmitted := zThree.emitted
    omega
  have stepOne : u-4+1=u-3 := by omega
  have stepTwo : u-4+2=u-2 := by omega
  have stepThree : u-4+3=u-1 := by omega
  have stepFour : u-4+4=u := by omega
  have returnTrace : FourStepTenReturn (u-4) := by
    refine ⟨zHeadPorts.1,?_,?_,?_,?_,zGrowing,?_,?_,?_,?_⟩
    · simpa only [stepOne] using qHeadPorts.1
    · simpa only [stepTwo] using rHead
    · simpa only [stepThree] using tHead
    · simpa only [stepFour] using held.head
    · simpa only [stepOne] using qFlat
    · simpa only [stepTwo] using rFlat
    · simpa only [stepThree] using tFlat
    · simpa only [stepFour] using zWidth
  refine ⟨wholeTwo,by omega,returnTrace,qAd,zAd,qWidth,zWidth,qFlat,zGrowing,
    qMap,zMap,qHeadPorts.1,zHeadPorts.1,qHeadPorts.2.1,qSecondPorts.1,
    qHeadPorts.2.2,zHeadPorts.2.1,zThirdPorts.1,zTwo.hiBound,
    zThree.hiBound,zThree.hiNextBound,qFourthUpper,zSecondPorts.1,?_,peakPorts⟩
  have bound := qThree.aBound
  have nextBound := qThree.hiNextBound
  have ordinary := qThree.ordinary
  have reflected := qThree.reflected
  have emitted := qThree.emitted
  omega

def FiveStepPreviousAt (b s : Nat) : Prop :=
  FlatFourNineFiveStepAt b s ∧ UFlatFiveAt (b-3) ∧
  (UFourStepAt (b-3) ∨ UGrowingFourteenAt (b-3)) ∧
  (ActualColumns (b-3) 2=8 → ActualColumns (b-3) 1=12) ∧
  ((ActualColumns (b-3) 1=3 ∨
      ActualColumns (b-3) 2=8 ∨ ActualColumns (b-3) 2=16) →
    UFourStepAt (b-3)) ∧
  ((ActualColumns (b-3) 1=12 ∧ ActualColumns (b-3) 2=17 ∧
      ActualColumns (b-3) 3=0) → UGrowingFourteenAt (b-3))

theorem same_five_step_previous (b s : Nat)
    (held : FlatFourNineFiveStepAt b s) : FiveStepPreviousAt b s := by
  have boundary := same_u_boundary b s held
  obtain ⟨whole,previous,notThreeEight⟩ := same_five_step_flat_five b s held
  have joined : UFourStepAt (b-3) ∨ UGrowingFourteenAt (b-3) := by
    rcases actual_u_two_or_fourteen (b-3) boundary previous with two | fourteen
    · exact Or.inl (actual_u_four_step (b-3) boundary previous two)
    · exact Or.inr fourteen
  refine ⟨whole,previous,joined,notThreeEight,?_,?_⟩
  · intro selected
    rcases joined with four | fourteen
    · exact four
    · obtain ⟨_time,_room,_ad,_width,_grow,_map,_head,_lowOne,
        first,third,_rest⟩ := fourteen
      omega
  · intro selected
    rcases joined with four | fourteen
    · obtain ⟨_two,_time,_return,_qAd,_zAd,_qWidth,_zWidth,
        _qFlat,_zGrow,_qMap,_zMap,_qHead,_zHead,_qLowOne,_qLowTwo,
        _qHighOne,_zLowOne,_zLowThree,_zHighTwoBound,_zHighThreeBound,
        _zHighFourBound,_qFourthUpper,_zSeconds,modes,_peak⟩ := four
      omega
    · exact fourteen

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

def NineSixteenUPreviousAt (s : Nat) : Prop :=
  NineSixteenFiveStepAt s ∧
  ((FlatNineSixteenPredecessorAt (s-1) s ∧
      FiveStepPreviousAt (s-1) s) ∨
   GrowingNineSixteenPredecessorAt (s-1) s)

theorem same_nine_sixteen_u_previous (s : Nat) (held : NineSixteenFiveStepAt s) :
    NineSixteenUPreviousAt s := by
  refine ⟨held,?_⟩
  rcases held.2.1 with flat | growing
  · exact Or.inl ⟨flat.1,same_five_step_previous (s-1) s flat.2⟩
  · exact Or.inr growing

def UPreviousFreshOriginsAt (r : Nat) : Prop :=
  FiveStepFreshOriginsAt r ∧
  ((∃ s : Nat,
      r=s+1 ∧ ActualHead s=9 ∧ ActualGrowth s=1 ∧
      ActualWidth r=ActualWidth s+1 ∧ NineSixteenUPreviousAt s) ∨
   (∃ s : Nat,
      r=s+2 ∧ ActualHead s=14 ∧ ActualHead (s+1)=5 ∧
      ActualGrowth s=1 ∧ ActualGrowth (s+1)=0 ∧
      ActualWidth r=ActualWidth s+1 ∧ FourteenTenSevenOriginAt s))

theorem same_u_previous_fresh_origins (r : Nat) (held : FiveStepFreshOriginsAt r) :
    UPreviousFreshOriginsAt r := by
  refine ⟨held,?_⟩
  rcases held.2 with nine | fourteen
  · obtain ⟨s,clock,head,growing,width,profile⟩ := nine
    exact Or.inl ⟨s,clock,head,growing,width,
      same_nine_sixteen_u_previous s profile⟩
  · exact Or.inr fourteen

def UPreviousTraceAt (t J : Nat) (p : Nat → Nat) : Prop :=
  FiveStepTraceAt t J p ∧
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
    count=0 ∧ r=t-6 ∧ UPreviousFreshOriginsAt r

theorem same_u_previous_trace
    (t J : Nat) (p : Nat → Nat) (held : FiveStepTraceAt t J p) :
    UPreviousTraceAt t J p := by
  obtain ⟨_old,endpoint,r,count,clock,entry,heads,edges,width,first,
    last,oldZero,countZero,same,origins⟩ := held
  exact ⟨held,endpoint,r,count,clock,entry,heads,edges,width,first,
    last,oldZero,countZero,same,same_u_previous_fresh_origins r origins⟩

def UPreviousFlatSevenAt
    (t K : Nat) (v w g : Nat → Nat) : Prop :=
  FlatSevenFiveStepAt t K v w g ∧
  ∃ (h : Nat → Nat) (H : Nat),
    Canonical (orbit 196 (t-5)) h H ∧
    SameIncomingDigits h v H K ∧ 5≤H ∧
    ((H=K ∧ OneSevenPorts (columnSum h H) H ∧
        columnSum v K 1=14 ∧ columnSum v K 2=14 ∧
        columnSum v K 3=14 ∧ carry (columnSum v K) 4=1 ∧
        ∃ (p : Nat → Nat) (J : Nat),
          Canonical (orbit 196 (t-6)) p J ∧
          SameIncomingDigits p h J H ∧ H=J+1 ∧
          UPreviousTraceAt t J p ∧
          Direct196Nongrowth.FirstHitIncomingElevenTemporal.OuterElevenEntry (t-2) ∧
          ActualColumns (t-5) 1=7 ∧ ActualColumns (t-4) 1=14 ∧
          ActualColumns (t-3) 1=9 ∧ ActualColumns (t-2) 1=9) ∨
     GrowingFlatZeroReturnAt
       (columnSum h H) (columnSum v K) (columnSum w K) (columnSum g K) H K)

theorem same_u_previous_flat_seven
    (t K : Nat) (v w g : Nat → Nat)
    (held : FlatSevenFiveStepAt t K v w g) : UPreviousFlatSevenAt t K v w g := by
  obtain ⟨_old,h,H,hCanonical,hv,hRoom,modes⟩ := held
  refine ⟨held,h,H,hCanonical,hv,hRoom,?_⟩
  rcases modes with flat | growing
  · obtain ⟨width,hPorts,vSecond,vThird,vFourth,vLowFour,
      p,J,pCanonical,ph,pWidth,trace,entry,hSeven,vFourteen,wNine,gNine⟩ := flat
    exact Or.inl ⟨width,hPorts,vSecond,vThird,vFourth,vLowFour,
      p,J,pCanonical,ph,pWidth,same_u_previous_trace t J p trace,
      entry,hSeven,vFourteen,wNine,gNine⟩
  · exact Or.inr growing

def ActualUPreviousAt
    (t W : Nat) (w g : Nat → Nat) : Prop :=
  ActualEarlierFiveStepAt t W w g ∧
  Mem Agent124.FwdW3.fset (wordPrefix (columnSum w W) 3) ∧
  ∃ (v : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (t-4)) v K ∧
    SameIncomingDigits v w K W ∧ 5≤K ∧
    Mem Agent124.FwdW3.fset (wordPrefix (columnSum v K) 3) ∧
    ((K=W ∧ carry (columnSum v K) K=0 ∧
        FlatFiveNineTenNineAt (columnSum v K) K ∧
        UPreviousFlatSevenAt t K v w g) ∨
     (K+1=W ∧ carry (columnSum v K) K=1 ∧
        GrowingFiveNineTenNineAt (columnSum v K) K ∧
        SevenImageOfGrowingZeroAt t K v ∧
        1≤carry (columnSum v K) (K-1)+
          carry (columnSum v K) (K-2) ∧
        carry (columnSum v K) (K-1)=1))

theorem same_supplied_u_previous
    (t W : Nat) (w g : Nat → Nat) (held : ActualEarlierFiveStepAt t W w g) :
    ActualUPreviousAt t W w g := by
  obtain ⟨_old,known,v,K,vCanonical,vw,vRoom,vKnown,modes⟩ := held
  refine ⟨held,known,v,K,vCanonical,vw,vRoom,vKnown,?_⟩
  rcases modes with flat | growing
  · obtain ⟨width,vFlat,ports,previous⟩ := flat
    exact Or.inl ⟨width,vFlat,ports,
      same_u_previous_flat_seven t K v w g previous⟩
  · exact Or.inr growing

theorem same_supplied_k2_1191_zero_u_previous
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
      ∧ (columnSum g W 3=0 → ActualEarlierFiveStepAt t W w g)
      ∧ (columnSum g W 3=0 → ActualUPreviousAt t W w g) := by
  obtain ⟨whole,wide,width,guarded,w,before,edge,preFlat,initial,
    departures,zeroThird,centers,earlier,flatReturn,noFour,seven,late,returned,
    noPositive,origins,predecessor,fiveStep⟩ :=
    same_supplied_k2_1191_zero_five_step
      t L d time canonical minimal palindrome W e g flat low incoming
      growing later profile prefix1191
  refine ⟨whole,wide,width,guarded,w,before,edge,preFlat,initial,
    departures,zeroThird,centers,earlier,flatReturn,noFour,seven,late,returned,
    noPositive,origins,predecessor,fiveStep,?_⟩
  intro atZero
  exact same_supplied_u_previous t W w g (fiveStep atZero)

end Direct196Nongrowth.TwoEntry1191ZeroNineFiveStepPrevious
