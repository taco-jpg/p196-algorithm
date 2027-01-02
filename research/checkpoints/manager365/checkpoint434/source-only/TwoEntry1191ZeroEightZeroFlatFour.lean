import P196.Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine

/-!
SOURCE_ONLY_UNCOMPILED.
The SAME actual P9/9/10 row is retained from the epsilon-zero ports.
Its growing incoming alternative would force actual18/0/9,
then flat9/0/4, flat4/10/1 and flat2/5/0. Their true fourth cells
contradict on the SAME9/0/4-row coefficient. Both surviving
flat4 second-column aliases and both actual lambda modes remain.
-/
namespace Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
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
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine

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

private theorem actual_nine_nine_ten_flat
    (r : Nat) (time : 4≤r) (room : 5≤ActualWidth r)
    (head : ActualHead r=9) (second : ActualColumns r 1=9)
    (third : ActualColumns r 2=10)
    (fourthLower : 2≤ActualColumns r 3)
    (fourthNotNine : ActualColumns r 3≠9) :
    ActualGrowth (r-1)=0 := by
  let Q := ActualColumns (r-1)
  let K := ActualWidth (r-1)
  obtain ⟨_clock,qAd,qMap,qWidth⟩ := actual_previous r (by omega)
  change Admissible K Q at qAd
  change (∀ j, nextColumns Q K j=ActualColumns r j) at qMap
  change ActualWidth r=nextWidth Q K at qWidth
  change carry Q K=0
  apply Classical.byContradiction
  intro nonzero
  have qBit := carry_bounded Q K qAd.2.2.1 K (Nat.le_refl _)
  have qGrow : carry Q K=1 := by omega
  have width : ActualWidth r=K+1 := by
    simpa only [nextWidth,nonzero,if_false] using qWidth
  have qRoom : 4≤K := by omega
  have qInitial : carry Q 0=0 := rfl
  have qTerminal : extended Q K K=1 := by
    simp only [extended,Nat.lt_irrefl,if_false,qGrow]
  have qZero := actual_grow_cell Q K 0 9 qAd (by omega) qGrow
    ((qMap 0).trans head)
  have qOne := actual_grow_cell Q K 1 9 qAd (by omega) qGrow
    ((qMap 1).trans second)
  have qTwo := actual_grow_cell Q K 2 10 qAd (by omega) qGrow
    ((qMap 2).trans third)
  have qThree := actual_grow_cell Q K 3 (ActualColumns r 3)
    qAd (by omega) qGrow (qMap 3)
  rcases qZero with ⟨qa0,_ql0,_qh0,_ql1,qh1,qo0,qr0,qd0,qe0⟩
  rcases qOne with ⟨qa1,_ql1b,_qh1b,_ql2,qh2,qo1,qr1,qd1,qe1⟩
  rcases qTwo with ⟨qa2,_ql2b,_qh2b,_ql3,qh3,qo2,qr2,qd2,qe2⟩
  rcases qThree with ⟨qa3,_ql3b,_qh3b,_ql4,qh4,_qo3,qr3,_qd3,qe3⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,qInitial]
    at qo0 qr0 qd0 qe0
  have qFirst : Q 0=18 ∧ carry Q 1=1 ∧
      extended Q K (K-1)=8+carry Q (K-1) := by omega
  have qSecondModes :
      (Q 1=0 ∧ carry Q (K-1)=0 ∧ carry Q 2=0 ∧
        extended Q K (K-2)=carry Q (K-2)) ∨
      (Q 1=9 ∧ carry Q (K-1)=1 ∧ carry Q 2=1 ∧
        carry Q (K-2)=1 ∧ extended Q K (K-2)=0) := by omega
  have qMiddle :
      Q 1=0 ∧ carry Q (K-1)=0 ∧ carry Q 2=0 ∧
      carry Q (K-2)=1 ∧ extended Q K (K-2)=1 := by
    rcases qSecondModes with zero | nine
    · omega
    · omega
  have qFinal :
      Q 2=9 ∧ carry Q 3=0 ∧ carry Q (K-3)=1 ∧
      extended Q K (K-3)=0 := by omega
  have qFourth :
      Q 3=ActualColumns r 3+10 ∧ 12≤Q 3 := by omega

  /- O is the actual predecessor of Q. A growing head cannot emit18.
     Its flat width is K, so every following index3 is physical. -/
  let O := ActualColumns (r-2)
  have oIndex : (r-1)-1=r-2 := by omega
  obtain ⟨_oClock,oAd,oMap,oWidthRaw⟩ :=
    actual_previous (r-1) (by omega)
  rw [oIndex] at oAd oMap oWidthRaw
  change Admissible (ActualWidth (r-2)) O at oAd
  change (∀ j, nextColumns O (ActualWidth (r-2)) j=Q j) at oMap
  change K=nextWidth O (ActualWidth (r-2)) at oWidthRaw
  have oFlat : carry O (ActualWidth (r-2))=0 := by
    apply Classical.byContradiction
    intro nonzeroO
    have bit := carry_bounded O (ActualWidth (r-2)) oAd.2.2.1
      (ActualWidth (r-2)) (Nat.le_refl _)
    have grow : carry O (ActualWidth (r-2))=1 := by omega
    have same : K=ActualWidth (r-2)+1 := by
      simpa only [nextWidth,nonzeroO,if_false] using oWidthRaw
    have zero := actual_grow_cell O (ActualWidth (r-2)) 0 18
      oAd (by omega) grow ((oMap 0).trans qFirst.1)
    have initial : carry O 0=0 := rfl
    have terminal :
        extended O (ActualWidth (r-2)) (ActualWidth (r-2))=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,grow]
    have emitted := zero.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at emitted
    omega
  have oWidth : ActualWidth (r-2)=K := by
    have equal : K=ActualWidth (r-2) := by
      simpa only [nextWidth,oFlat,if_true] using oWidthRaw
    exact equal.symm
  rw [oWidth] at oAd oMap oFlat
  have oInitial : carry O 0=0 := rfl
  have oZero := actual_flat_cell O K 0 18 oAd (by omega) oFlat
    ((oMap 0).trans qFirst.1)
  have oOne := actual_flat_cell O K 1 0 oAd (by omega) oFlat
    ((oMap 1).trans qMiddle.1)
  have oTwo := actual_flat_cell O K 2 9 oAd (by omega) oFlat
    ((oMap 2).trans qFinal.1)
  have oThree := actual_flat_cell O K 3 (Q 3) oAd (by omega)
    oFlat (oMap 3)
  rcases oZero with ⟨oa0,_ol0,_oh0,_ol1,oh1,oo0,or0,oe0⟩
  rcases oOne with ⟨oa1,_ol1b,_oh1b,_ol2,oh2,oo1,or1,oe1⟩
  rcases oTwo with ⟨oa2,_ol2b,_oh2b,_ol3,oh3,oo2,or2,oe2⟩
  rcases oThree with ⟨oa3,_ol3b,_oh3b,_ol4,oh4,_oo3,or3,oe3⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,oInitial]
    at oo0 or0 oe0
  have oFirst : O 0=9 ∧ carry O 1=0 ∧ carry O (K-1)=0 := by omega
  have oMiddle : O 1=0 ∧ carry O 2=0 ∧ carry O (K-2)=0 := by omega
  have oFinal : O 2=4 ∧ carry O 3=0 ∧ carry O (K-3)=1 := by omega
  have oLower : 16≤O 3 := by omega

  /- R is the actual predecessor of O. Its growing18 delay cannot
     emit second0, so R is the SAME flat4/10/1 row at widthK. -/
  let R := ActualColumns (r-3)
  have rIndex : (r-2)-1=r-3 := by omega
  obtain ⟨_rClock,rAd,rMap,rWidthRaw⟩ :=
    actual_previous (r-2) (by omega)
  rw [rIndex] at rAd rMap rWidthRaw
  rw [oWidth] at rWidthRaw
  change Admissible (ActualWidth (r-3)) R at rAd
  change (∀ j, nextColumns R (ActualWidth (r-3)) j=O j) at rMap
  have rFlat : carry R (ActualWidth (r-3))=0 := by
    apply Classical.byContradiction
    intro nonzeroR
    have bit := carry_bounded R (ActualWidth (r-3)) rAd.2.2.1
      (ActualWidth (r-3)) (Nat.le_refl _)
    have grow : carry R (ActualWidth (r-3))=1 := by omega
    have same : K=ActualWidth (r-3)+1 := by
      simpa only [nextWidth,nonzeroR,if_false] using rWidthRaw
    have zero := actual_grow_cell R (ActualWidth (r-3)) 0 9
      rAd (by omega) grow ((rMap 0).trans oFirst.1)
    have one := actual_grow_cell R (ActualWidth (r-3)) 1 0
      rAd (by omega) grow ((rMap 1).trans oMiddle.1)
    have initial : carry R 0=0 := rfl
    have terminal :
        extended R (ActualWidth (r-3)) (ActualWidth (r-3))=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,grow]
    have a := zero.aBound
    have next := zero.hiNextBound
    have reflected := zero.reflected
    have delayed := zero.delayed
    have emitted := zero.emitted
    have following := one.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial]
      at reflected delayed emitted
    omega
  have rWidth : ActualWidth (r-3)=K := by
    have equal : K=ActualWidth (r-3) := by
      simpa only [nextWidth,rFlat,if_true] using rWidthRaw
    exact equal.symm
  rw [rWidth] at rAd rMap rFlat
  have rInitial : carry R 0=0 := rfl
  have rZero := actual_flat_cell R K 0 9 rAd (by omega) rFlat
    ((rMap 0).trans oFirst.1)
  have rOne := actual_flat_cell R K 1 0 rAd (by omega) rFlat
    ((rMap 1).trans oMiddle.1)
  have rTwo := actual_flat_cell R K 2 4 rAd (by omega) rFlat
    ((rMap 2).trans oFinal.1)
  have rThree := actual_flat_cell R K 3 (O 3) rAd (by omega)
    rFlat (rMap 3)
  rcases rZero with ⟨ra0,_rl0,_rh0,_rl1,rh1,ro0,rr0,re0⟩
  rcases rOne with ⟨ra1,_rl1b,_rh1b,_rl2,rh2,ro1,rr1,re1⟩
  rcases rTwo with ⟨ra2,_rl2b,_rh2b,_rl3,rh3,ro2,rr2,re2⟩
  rcases rThree with ⟨ra3,_rl3b,_rh3b,_rl4,rh4,_ro3,rr3,re3⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,rInitial]
    at ro0 rr0 re0
  have rFirst : R 0=4 ∧ carry R 1=0 ∧ carry R (K-1)=1 := by omega
  have rMiddle : R 1=10 ∧ carry R 2=1 ∧ carry R (K-2)=0 := by omega
  have rFinal : R 2=1 ∧ carry R 3=0 ∧ carry R (K-3)=1 := by omega

  /- T's growing13 alternatives retain both second6 and second15.
     Their genuine next delay is at least5, against R's third1. -/
  let T := ActualColumns (r-4)
  have tIndex : (r-3)-1=r-4 := by omega
  obtain ⟨_tClock,tAd,tMap,tWidthRaw⟩ :=
    actual_previous (r-3) (by omega)
  rw [tIndex] at tAd tMap tWidthRaw
  rw [rWidth] at tWidthRaw
  change Admissible (ActualWidth (r-4)) T at tAd
  change (∀ j, nextColumns T (ActualWidth (r-4)) j=R j) at tMap
  have tFlat : carry T (ActualWidth (r-4))=0 := by
    apply Classical.byContradiction
    intro nonzeroT
    have bit := carry_bounded T (ActualWidth (r-4)) tAd.2.2.1
      (ActualWidth (r-4)) (Nat.le_refl _)
    have grow : carry T (ActualWidth (r-4))=1 := by omega
    have same : K=ActualWidth (r-4)+1 := by
      simpa only [nextWidth,nonzeroT,if_false] using tWidthRaw
    have zero := actual_grow_cell T (ActualWidth (r-4)) 0 4
      tAd (by omega) grow ((tMap 0).trans rFirst.1)
    have one := actual_grow_cell T (ActualWidth (r-4)) 1 10
      tAd (by omega) grow ((tMap 1).trans rMiddle.1)
    have two := actual_grow_cell T (ActualWidth (r-4)) 2 1
      tAd (by omega) grow ((tMap 2).trans rFinal.1)
    have initial : carry T 0=0 := rfl
    have terminal :
        extended T (ActualWidth (r-4)) (ActualWidth (r-4))=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,grow]
    rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,d0,e0⟩
    rcases one with ⟨a1,_l1b,_h1b,_l2,h2,_o1,r1,d1,e1⟩
    have following := two.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial]
      at o0 r0 d0 e0
    have first : T 0=13 ∧ carry T 1=1 ∧
        extended T (ActualWidth (r-4)) (ActualWidth (r-4)-1)=
          3+carry T (ActualWidth (r-4)-1) := by omega
    have delayLower :
        5≤extended T (ActualWidth (r-4)) (ActualWidth (r-4)-2) := by
      omega
    omega
  have tWidth : ActualWidth (r-4)=K := by
    have equal : K=ActualWidth (r-4) := by
      simpa only [nextWidth,tFlat,if_true] using tWidthRaw
    exact equal.symm
  rw [tWidth] at tAd tMap tFlat
  have tInitial : carry T 0=0 := rfl
  have tZero := actual_flat_cell T K 0 4 tAd (by omega) tFlat
    ((tMap 0).trans rFirst.1)
  have tOne := actual_flat_cell T K 1 10 tAd (by omega) tFlat
    ((tMap 1).trans rMiddle.1)
  have tTwo := actual_flat_cell T K 2 1 tAd (by omega) tFlat
    ((tMap 2).trans rFinal.1)
  have tThree := actual_flat_cell T K 3 (R 3) tAd (by omega)
    tFlat (tMap 3)
  rcases tZero with ⟨ta0,_tl0,_th0,_tl1,th1,to0,tr0,te0⟩
  rcases tOne with ⟨ta1,_tl1b,_th1b,_tl2,th2,to1,tr1,te1⟩
  rcases tTwo with ⟨ta2,_tl2b,_th2b,_tl3,th3,to2,tr2,te2⟩
  rcases tThree with ⟨ta3,_tl3b,_th3b,_tl4,th4,_to3,tr3,te3⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,tInitial]
    at to0 tr0 te0
  have tFirst : T 0=2 ∧ carry T 1=0 ∧ carry T (K-1)=0 := by omega
  have tMiddle : T 1=5 ∧ carry T 2=0 ∧ carry T (K-2)=0 := by omega
  have tFinal : T 2=0 ∧ carry T 3=0 ∧ carry T (K-3)=1 := by omega
  have rUpper : R 3≤17 := by omega
  have oUpper : O 3≤15 := by omega
  omega

def EightZeroFlatFourPortsAt (u : Nat) : Prop :=
  let F := ActualColumns (u-13)
  let P := ActualColumns (u-15)
  let Q := ActualColumns (u-16)
  let N := ActualWidth (u-15)
  let lambda := carry P (N-3)
  5≤N ∧ ActualWidth (u-16)=N ∧ Admissible N Q ∧ carry Q N=0 ∧
  (∀ j, nextColumns Q N j=P j) ∧
  Q 0=4 ∧ carry Q 1=0 ∧ carry Q (N-1)=1 ∧
  carry Q (N-2)=1 ∧ carry Q 3=1 ∧
  (P 3=(Q 3+1)%10+(Q 3+carry Q (N-4))%10 ∧
    carry Q 4=(Q 3+1)/10 ∧
    carry Q (N-3)=(Q 3+carry Q (N-4))/10) ∧
  ((Q 1=9 ∧ carry Q 2=0 ∧ Q 2=15 ∧ carry Q (N-3)=0 ∧
      Q 3≤8 ∧ carry Q 4=0 ∧
      2*Q 3+2+carry Q (N-4)=F 3+9*lambda) ∨
   (Q 1=14 ∧ carry Q 2=1 ∧ Q 2=14 ∧ carry Q (N-3)=1 ∧
      10≤Q 3 ∧ carry Q 4=1 ∧
      2*Q 3+carry Q (N-4)=F 3+18+9*lambda))

def FourteenEightZeroFlatFourAt (u : Nat) : Prop :=
  FourteenEightZeroNineAt u ∧
  (ActualColumns (u-2) 1=1 → GrowingFifteenPreviousAt u →
    carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0 →
    EightZeroFlatFourPortsAt u)

theorem same_growing_fifteen_eight_zero_flat_four
    (u : Nat) (time : 19≤u) (held : FourteenEightZeroNineAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (supplied : GrowingFifteenPreviousAt u)
    (epsilonZero :
      carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0) :
    FourteenEightZeroNineAt u ∧ GrowingFifteenPreviousAt u ∧
      EightZeroFlatFourPortsAt u := by
  have original := held
  have oldPorts := supplied
  have ports := held.2 secondOne supplied epsilonZero
  let F := ActualColumns (u-13)
  let P := ActualColumns (u-15)
  let Q := ActualColumns (u-16)
  let N := ActualWidth (u-15)
  let lambda := carry P (N-3)
  obtain ⟨pRoom,_pWidth,pAd,_pGrow,_pMap,pHead,pSecond,pThird,
    _pOrdOne,pOrdTwo,_pOrdThree,_pRefOne,pRefTwo,_pDelayOne,
    _pDelayTwo,_pDelayThree,_pFourth,_pOrdFourth,_pRefFourth,
    _pDelayFourth,fLower,fUpper,_gSame,_gOrdZero,_gRefZero,
    _gNextBound,_pAliasOrd,pAlias⟩ := ports
  change 4≤N at pRoom
  change Admissible N P at pAd
  change P 0=9 at pHead
  change P 1=9 at pSecond
  change P 2=10 at pThird
  change carry P 2=0 at pOrdTwo
  change carry P (N-2)=1 at pRefTwo
  change 3≤F 3 at fLower
  change F 3≤9 at fUpper
  change P 3+1=F 3+9*lambda at pAlias
  have lambdaBit : lambda≤1 :=
    carry_bounded P N pAd.2.2.1 (N-3) (by omega)
  have pFourthLower : 2≤P 3 := by omega
  have pFourthNotNine : P 3≠9 := by omega
  /- At width4 the two already supplied cuts are the SAME carry2.
     This room improvement precedes every growing fourth-cell call. -/
  have room : 5≤N := by
    by_cases four : N=4
    · have sameIndex : N-2=2 := by omega
      rw [sameIndex] at pRefTwo
      omega
    · omega

  have incomingFlat := actual_nine_nine_ten_flat (u-15) (by omega)
    room pHead pSecond pThird pFourthLower pFourthNotNine
  have qIndex : (u-15)-1=u-16 := by omega
  rw [qIndex] at incomingFlat
  change carry Q (ActualWidth (u-16))=0 at incomingFlat
  obtain ⟨_clock,qAd,qMap,qWidthRaw⟩ :=
    actual_previous (u-15) (by omega)
  rw [qIndex] at qAd qMap qWidthRaw
  change Admissible (ActualWidth (u-16)) Q at qAd
  change (∀ j, nextColumns Q (ActualWidth (u-16)) j=P j) at qMap
  change N=nextWidth Q (ActualWidth (u-16)) at qWidthRaw
  have qWidth : ActualWidth (u-16)=N := by
    have same : N=ActualWidth (u-16) := by
      simpa only [nextWidth,incomingFlat,if_true] using qWidthRaw
    exact same.symm
  rw [qWidth] at qAd qMap incomingFlat
  have qZero := actual_flat_cell Q N 0 9 qAd (by omega)
    incomingFlat ((qMap 0).trans pHead)
  have qOne := actual_flat_cell Q N 1 9 qAd (by omega)
    incomingFlat ((qMap 1).trans pSecond)
  have qTwo := actual_flat_cell Q N 2 10 qAd (by omega)
    incomingFlat ((qMap 2).trans pThird)
  have qThree := actual_flat_cell Q N 3 (P 3) qAd (by omega)
    incomingFlat (qMap 3)
  have qInitial : carry Q 0=0 := rfl
  rcases qZero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,e0⟩
  rcases qOne with ⟨a1,_l1b,_h1b,_l2,h2,o1,r1,e1⟩
  rcases qTwo with ⟨a2,_l2b,_h2b,_l3,h3,o2,r2,e2⟩
  rcases qThree with ⟨a3,_l3b,_h3b,_l4,h4,o3,r3,e3⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,qInitial]
    at o0 r0 e0
  have first : Q 0=4 ∧ carry Q 1=0 ∧ carry Q (N-1)=1 := by omega
  have secondCases :
      (Q 1=9 ∧ carry Q 2=0 ∧ carry Q (N-2)=1) ∨
      (Q 1=14 ∧ carry Q 2=1 ∧ carry Q (N-2)=1) := by omega
  have thirdCases :
      (Q 1=9 ∧ carry Q 2=0 ∧ Q 2=15 ∧
        carry Q (N-2)=1 ∧ carry Q 3=1 ∧ carry Q (N-3)=0) ∨
      (Q 1=14 ∧ carry Q 2=1 ∧ Q 2=14 ∧
        carry Q (N-2)=1 ∧ carry Q 3=1 ∧ carry Q (N-3)=1) := by
    rcases secondCases with nine | fourteen
    · left
      omega
    · right
      omega
  have common : carry Q (N-2)=1 ∧ carry Q 3=1 := by
    rcases thirdCases with nine | fourteen <;> omega
  have fourth :
      P 3=(Q 3+1)%10+(Q 3+carry Q (N-4))%10 ∧
      carry Q 4=(Q 3+1)/10 ∧
      carry Q (N-3)=(Q 3+carry Q (N-4))/10 := by
    exact ⟨by simpa only [common.2] using e3,
      by simpa only [common.2] using o3,r3⟩
  have modes :
      (Q 1=9 ∧ carry Q 2=0 ∧ Q 2=15 ∧ carry Q (N-3)=0 ∧
        Q 3≤8 ∧ carry Q 4=0 ∧
        2*Q 3+2+carry Q (N-4)=F 3+9*lambda) ∨
      (Q 1=14 ∧ carry Q 2=1 ∧ Q 2=14 ∧ carry Q (N-3)=1 ∧
        10≤Q 3 ∧ carry Q 4=1 ∧
        2*Q 3+carry Q (N-4)=F 3+18+9*lambda) := by
    rcases thirdCases with nine | fourteen
    · left
      omega
    · right
      omega
  refine ⟨original,oldPorts,?_⟩
  change 5≤N ∧ ActualWidth (u-16)=N ∧ Admissible N Q ∧ carry Q N=0 ∧
    (∀ j, nextColumns Q N j=P j) ∧
    Q 0=4 ∧ carry Q 1=0 ∧ carry Q (N-1)=1 ∧
    carry Q (N-2)=1 ∧ carry Q 3=1 ∧
    (P 3=(Q 3+1)%10+(Q 3+carry Q (N-4))%10 ∧
      carry Q 4=(Q 3+1)/10 ∧
      carry Q (N-3)=(Q 3+carry Q (N-4))/10) ∧
    ((Q 1=9 ∧ carry Q 2=0 ∧ Q 2=15 ∧ carry Q (N-3)=0 ∧
        Q 3≤8 ∧ carry Q 4=0 ∧
        2*Q 3+2+carry Q (N-4)=F 3+9*lambda) ∨
     (Q 1=14 ∧ carry Q 2=1 ∧ Q 2=14 ∧ carry Q (N-3)=1 ∧
        10≤Q 3 ∧ carry Q 4=1 ∧
        2*Q 3+carry Q (N-4)=F 3+18+9*lambda))
  exact ⟨room,qWidth,qAd,incomingFlat,qMap,first.1,first.2.1,
    first.2.2,common.1,common.2,fourth,modes⟩

theorem same_growing_fourteen_eight_zero_flat_four
    (u : Nat) (time : 19≤u) (held : FourteenEightZeroNineAt u) :
    FourteenEightZeroFlatFourAt u := by
  refine ⟨held,?_⟩
  intro secondOne supplied epsilonZero
  exact (same_growing_fifteen_eight_zero_flat_four u time held
    secondOne supplied epsilonZero).2.2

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

def SuppliedEightZeroFlatFourAt (t : Nat) : Prop :=
  ∀ (r count s b : Nat),
    t-6=r+4*count → count=0 → r=s+1 → b+1=s →
    FiveStepPreviousAt b s →
    FiveStepPreviousAt b s ∧ b-3=t-11 ∧
      (UGrowingFourteenAt (b-3) → FourteenEightZeroFlatFourAt (b-3))

theorem same_supplied_eight_zero_flat_four
    (t : Nat) (time : 110≤t) (previous : SuppliedEightZeroNineAt t) :
    SuppliedEightZeroFlatFourAt t := by
  intro r count s b clock zero origin earlier held
  have joined := previous r count s b clock zero origin earlier held
  have actualClock : b-3=t-11 := joined.2.1
  have earlierRoom : 19≤b-3 := by omega
  refine ⟨joined.1,actualClock,?_⟩
  intro growing
  exact same_growing_fourteen_eight_zero_flat_four (b-3) earlierRoom
    (joined.2.2 growing)

theorem same_supplied_k2_1191_zero_eight_zero_flat_four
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
    (((((((((((IncomingEntryProfiledRun t L 2 W d e g ∧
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
      ∧ (columnSum g W 3=0 → ActualUPreviousAt t W w g)) ∧ SuppliedFourteenFirstAt t) ∧ SuppliedFourteenTenAt t) ∧ SuppliedFourteenOneSurvivorAt t) ∧ SuppliedFourteenSevenExcludedAt t) ∧ SuppliedFourteenSixteenImageAt t) ∧ SuppliedSixteenAncestorAt t) ∧ SuppliedFifteenElevenAt t) ∧ SuppliedEightAncestorAt t) ∧ SuppliedEightZeroAt t) ∧ SuppliedEightZeroNineAt t) ∧ SuppliedEightZeroFlatFourAt t := by
  have whole := same_supplied_k2_1191_zero_eight_zero_nine
    t L d time canonical minimal palindrome W e g flat low incoming
    growing later profile prefix1191
  exact ⟨whole,same_supplied_eight_zero_flat_four t time whole.2⟩

end Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour
