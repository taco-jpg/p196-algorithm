import P196.Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour
import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal

/-!
SOURCE_ONLY_UNCOMPILED.
The SAME actual flat4 predecessor and both lambda modes are retained.
The second14 arm is flat2/7/7; its hypothetical flat1/3/13
predecessor contradicts the original actual head-one third cap.
Its genuine growing11 modes remain correlated with the fourth cuts.
The second9 arm retains both flat2 and growing13 incoming modes.
-/
namespace Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory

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
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour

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

private theorem actual_one_positive_third_upper
    (r : Nat) (room : 3≤ActualWidth r) (head : ActualHead r=1)
    (positive : 0<ActualColumns r 1) :
    ActualColumns r 2≤ActualColumns r 1+9 := by
  obtain ⟨d,canonical,columns⟩ := actual_representation r
  have headOne : columnSum d (ActualWidth r) 0=1 := by
    rw [columns 0 canonical.1]
    exact head
  have positiveColumn : 0<columnSum d (ActualWidth r) 1 := by
    rw [columns 1 (by omega)]
    exact positive
  have bound :=
    ((P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
      r d (ActualWidth r) canonical headOne).2.2.2 positiveColumn).2
  rw [columns 1 (by omega),columns 2 (by omega)] at bound
  exact bound

def TwoSevenSevenGrowingAt (r : Nat) : Prop :=
  let R := ActualColumns r
  let S := ActualColumns (r-1)
  let N := ActualWidth r
  let M := ActualWidth (r-1)
  let alpha := carry S (M-1)
  let beta := carry S (M-2)
  let eta := carry S (M-3)
  6≤N ∧ 5≤M ∧ M+1=N ∧ Admissible M S ∧ carry S M=1 ∧
  (∀ j, nextColumns S M j=R j) ∧ S 0=11 ∧ carry S 1=1 ∧
  alpha≤1 ∧ beta≤1 ∧ eta≤1 ∧
  S 1=5+9*alpha ∧ carry S 2=alpha ∧ carry S 3=beta ∧
  carry S 4=eta ∧ extended S M (M-1)=1+alpha ∧
  extended S M (M-2)+alpha=5+beta ∧
  eta=(S 3+carry S (M-4))/10 ∧
  extended S M (M-4)=(S 3+carry S (M-4))%10 ∧
  ((beta=0 ∧ S 2=2 ∧ extended S M (M-3)=2+eta ∧
      S 3+2=R 3+9*eta) ∨
   (alpha=0 ∧ beta=1 ∧ S 2=11 ∧ extended S M (M-3)=1+eta ∧
      S 3+2=R 3+9*eta) ∨
   (alpha=1 ∧ beta=1 ∧ S 2=11 ∧ extended S M (M-3)=1+eta ∧
      S 3+2=R 3+9*eta))

def EightZeroFourHistoryPortsAt (u : Nat) : Prop :=
  let F := ActualColumns (u-13)
  let P := ActualColumns (u-15)
  let Q := ActualColumns (u-16)
  let R := ActualColumns (u-17)
  let N := ActualWidth (u-15)
  let K := ActualWidth (u-17)
  let lambda := carry P (N-3)
  Admissible K R ∧ (∀ j, nextColumns R K j=Q j) ∧
  ((Q 1=9 ∧ (lambda=0 → Q 3≤3) ∧
      (lambda=1 → 5≤Q 3 ∧ Q 3≤8)) ∨
   (Q 1=14 ∧ (lambda=0 → 10≤Q 3 ∧ Q 3≤13) ∧
      (lambda=1 → 15≤Q 3 ∧ Q 3≤18))) ∧
  ((carry R K=0 ∧ K=N ∧ R 0=2 ∧ carry R 1=0 ∧
      carry R (K-1)=0 ∧
      ((Q 1=9 ∧ R 1=4 ∧ R 2=17 ∧ carry R 2=0 ∧ carry R 3=1 ∧
          carry R (K-2)=1 ∧ carry R (K-3)=1 ∧
          9≤R 3 ∧ R 3≤13 ∧ carry R 4=1 ∧
          Q 3+19=2*R 3+carry R (K-4) ∧
          4*R 3+2*carry R (K-4)+carry Q (N-4)=F 3+36+9*lambda) ∨
       (Q 1=14 ∧ R 1=7 ∧ R 2=7 ∧ carry R 2=0 ∧ carry R 3=0 ∧
          carry R (K-2)=0 ∧ carry R (K-3)=0 ∧
          5≤R 3 ∧ R 3≤9 ∧ carry R 4=0 ∧
          Q 3=2*R 3+carry R (K-4) ∧
          4*R 3+2*carry R (K-4)+carry Q (N-4)=F 3+18+9*lambda ∧
          (lambda=0 → R 3≤6) ∧ (lambda=1 → 7≤R 3) ∧
          TwoSevenSevenGrowingAt (u-17)))) ∨
   (carry R K=1 ∧ K+1=N ∧ 4≤K ∧ Q 1=9 ∧
      R 0=13 ∧ R 1=5 ∧ R 2=9 ∧ carry R 1=1 ∧
      carry R 2=0 ∧ carry R 3=0 ∧ carry R 4=1 ∧
      carry R (K-1)=0 ∧ carry R (K-2)=1 ∧ carry R (K-3)=1 ∧
      extended R K (K-1)=3 ∧ extended R K (K-2)=6 ∧
      extended R K (K-3)=0 ∧ R 3=Q 3+10 ∧
      extended R K (K-4)=Q 3+carry R (K-4) ∧
      2*R 3+carry Q (N-4)=F 3+18+9*lambda))

def FourteenEightZeroFourHistoryAt (u : Nat) : Prop :=
  FourteenEightZeroFlatFourAt u ∧
  (ActualColumns (u-2) 1=1 → GrowingFifteenPreviousAt u →
    carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0 →
    EightZeroFourHistoryPortsAt u)

private theorem actual_two_seven_seven_growing
    (r : Nat) (time : 1≤r) (room : 5≤ActualWidth r)
    (head : ActualHead r=2) (second : ActualColumns r 1=7)
    (third : ActualColumns r 2=7)
    (fourthLower : 5≤ActualColumns r 3)
    (fourthUpper : ActualColumns r 3≤9) :
    TwoSevenSevenGrowingAt r := by
  let R := ActualColumns r
  let S := ActualColumns (r-1)
  let N := ActualWidth r
  let M := ActualWidth (r-1)
  let alpha := carry S (M-1)
  let beta := carry S (M-2)
  let eta := carry S (M-3)
  have rAd := actual_admissible r
  change Admissible N R at rAd
  change 5≤N at room
  change R 0=2 at head
  change R 1=7 at second
  change R 2=7 at third
  change 5≤R 3 at fourthLower
  change R 3≤9 at fourthUpper
  have roomSix : 6≤N := by
    by_cases five : N=5
    · have even := rAd.2.2.2.2 2 (by omega) (by omega)
      rw [third] at even
      omega
    · omega
  obtain ⟨_clock,sAd,sMap,sWidth⟩ := actual_previous r time
  change Admissible M S at sAd
  change (∀ j, nextColumns S M j=R j) at sMap
  change N=nextWidth S M at sWidth
  have nonzero : carry S M≠0 := by
    intro flat
    have width : M=N := by
      have same : N=M := by simpa only [nextWidth,flat,if_true] using sWidth
      exact same.symm
    rw [width] at sAd sMap flat
    have zero := actual_flat_cell S N 0 2 sAd (by omega) flat
      ((sMap 0).trans head)
    have one := actual_flat_cell S N 1 7 sAd (by omega) flat
      ((sMap 1).trans second)
    have two := actual_flat_cell S N 2 7 sAd (by omega) flat
      ((sMap 2).trans third)
    have initial : carry S 0=0 := rfl
    rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,e0⟩
    rcases one with ⟨a1,_l1b,_h1b,_l2,h2,o1,r1,e1⟩
    rcases two with ⟨a2,_l2b,_h2b,_l3,h3,o2,r2,e2⟩
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 e0
    have first : S 0=1 ∧ carry S 1=0 ∧ carry S (N-1)=0 := by omega
    have middle : S 1=3 ∧ carry S 2=0 ∧ carry S (N-2)=1 := by omega
    have final : S 2=13 ∧ carry S 3=1 ∧ carry S (N-3)=1 := by omega
    have cap := actual_one_positive_third_upper (r-1)
      (by change 3≤M; omega) first.1 (by change 0<S 1; omega)
    change S 2≤S 1+9 at cap
    omega
  have bit := carry_bounded S M sAd.2.2.1 M (Nat.le_refl _)
  have grow : carry S M=1 := by omega
  have width : M+1=N := by
    have same : N=M+1 := by
      simpa only [nextWidth,nonzero,if_false] using sWidth
    exact same.symm
  have sRoom : 5≤M := by omega
  have zero := actual_grow_cell S M 0 2 sAd (by omega) grow
    ((sMap 0).trans head)
  have one := actual_grow_cell S M 1 7 sAd (by omega) grow
    ((sMap 1).trans second)
  have two := actual_grow_cell S M 2 7 sAd (by omega) grow
    ((sMap 2).trans third)
  have three := actual_grow_cell S M 3 (R 3) sAd (by omega) grow
    (sMap 3)
  have initial : carry S 0=0 := rfl
  have terminal : extended S M M=1 := by
    simp only [extended,Nat.lt_irrefl,if_false,grow]
  rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,d0,e0⟩
  rcases one with ⟨a1,_l1b,_h1b,_l2,h2,o1,r1,d1,e1⟩
  rcases two with ⟨a2,_l2b,_h2b,_l3,h3,o2,r2,d2,e2⟩
  rcases three with ⟨a3,_l3b,_h3b,_l4,h4,o3,r3,d3,e3⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 d0 e0
  change alpha≤1 at h1
  change beta≤1 at h2
  change eta≤1 at h3
  have first : S 0=11 ∧ carry S 1=1 ∧
      extended S M (M-1)=1+alpha := by omega
  have middle : S 1=5+9*alpha ∧ carry S 2=alpha ∧
      extended S M (M-2)+alpha=5+beta := by omega
  have thirdModes :
      (beta=0 ∧ S 2=2 ∧ carry S 3=0 ∧
        extended S M (M-3)=2+eta) ∨
      (alpha=0 ∧ beta=1 ∧ S 2=11 ∧ carry S 3=1 ∧
        extended S M (M-3)=1+eta) ∨
      (alpha=1 ∧ beta=1 ∧ S 2=11 ∧ carry S 3=1 ∧
        extended S M (M-3)=1+eta) := by
    by_cases betaZero : beta=0
    · left
      omega
    · right
      by_cases alphaZero : alpha=0
      · left
        omega
      · right
        omega
  have thirdOrdinary : carry S 3=beta := by
    rcases thirdModes with zeroMode | firstMode | secondMode <;> omega
  have fourth :
      carry S 4=eta ∧
      ((beta=0 ∧ S 2=2 ∧ extended S M (M-3)=2+eta ∧
          S 3+2=R 3+9*eta) ∨
       (alpha=0 ∧ beta=1 ∧ S 2=11 ∧ extended S M (M-3)=1+eta ∧
          S 3+2=R 3+9*eta) ∨
       (alpha=1 ∧ beta=1 ∧ S 2=11 ∧ extended S M (M-3)=1+eta ∧
          S 3+2=R 3+9*eta)) := by
    rcases thirdModes with zeroMode | firstMode | secondMode
    · exact ⟨by omega,Or.inl (by omega)⟩
    · exact ⟨by omega,Or.inr (Or.inl (by omega))⟩
    · exact ⟨by omega,Or.inr (Or.inr (by omega))⟩
  change 6≤N ∧ 5≤M ∧ M+1=N ∧ Admissible M S ∧ carry S M=1 ∧
    (∀ j, nextColumns S M j=R j) ∧ S 0=11 ∧ carry S 1=1 ∧
    alpha≤1 ∧ beta≤1 ∧ eta≤1 ∧
    S 1=5+9*alpha ∧ carry S 2=alpha ∧ carry S 3=beta ∧
    carry S 4=eta ∧ extended S M (M-1)=1+alpha ∧
    extended S M (M-2)+alpha=5+beta ∧
    eta=(S 3+carry S (M-4))/10 ∧
    extended S M (M-4)=(S 3+carry S (M-4))%10 ∧
    ((beta=0 ∧ S 2=2 ∧ extended S M (M-3)=2+eta ∧
        S 3+2=R 3+9*eta) ∨
     (alpha=0 ∧ beta=1 ∧ S 2=11 ∧ extended S M (M-3)=1+eta ∧
        S 3+2=R 3+9*eta) ∨
     (alpha=1 ∧ beta=1 ∧ S 2=11 ∧ extended S M (M-3)=1+eta ∧
        S 3+2=R 3+9*eta))
  exact ⟨roomSix,sRoom,width,sAd,grow,sMap,first.1,first.2.1,h1,h2,h3,
    middle.1,middle.2.1,thirdOrdinary,fourth.1,first.2.2,middle.2.2,
    r3,d3,fourth.2⟩

theorem same_growing_fifteen_eight_zero_four_history
    (u : Nat) (time : 19≤u) (held : FourteenEightZeroFlatFourAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (supplied : GrowingFifteenPreviousAt u)
    (epsilonZero :
      carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0) :
    FourteenEightZeroFlatFourAt u ∧ GrowingFifteenPreviousAt u ∧
      EightZeroFourHistoryPortsAt u := by
  have original := held
  have oldPorts := supplied
  have ports := held.2 secondOne supplied epsilonZero
  have ninePorts := held.1.2 secondOne supplied epsilonZero
  let F := ActualColumns (u-13)
  let P := ActualColumns (u-15)
  let Q := ActualColumns (u-16)
  let R := ActualColumns (u-17)
  let N := ActualWidth (u-15)
  let K := ActualWidth (u-17)
  let lambda := carry P (N-3)
  obtain ⟨room,qWidth,qAd,_qFlat,_qMap,qHead,_qOrdOne,_qRefOne,
    _qRefTwo,_qOrdThree,_qFourth,qModes⟩ := ports
  obtain ⟨_pRoom,_pWidth,_pAd,_pGrow,_pMap,_pHead,_pSecond,_pThird,
    _pOrdOne,_pOrdTwo,_pOrdThree,_pRefOne,_pRefTwo,_pDelayOne,
    _pDelayTwo,_pDelayThree,_pFourth,_pOrdFourth,_pRefFourth,
    _pDelayFourth,fLower,fUpper,_gSame,_gOrdZero,_gRefZero,
    _gNextBound,_pAliasOrd,_pAlias⟩ := ninePorts
  change 5≤N at room
  change ActualWidth (u-16)=N at qWidth
  change Admissible N Q at qAd
  change Q 0=4 at qHead
  change 3≤F 3 at fLower
  change F 3≤9 at fUpper
  change
    (Q 1=9 ∧ carry Q 2=0 ∧ Q 2=15 ∧ carry Q (N-3)=0 ∧
      Q 3≤8 ∧ carry Q 4=0 ∧
      2*Q 3+2+carry Q (N-4)=F 3+9*lambda) ∨
    (Q 1=14 ∧ carry Q 2=1 ∧ Q 2=14 ∧ carry Q (N-3)=1 ∧
      10≤Q 3 ∧ carry Q 4=1 ∧
      2*Q 3+carry Q (N-4)=F 3+18+9*lambda) at qModes
  have qFourthBound := qAd.2.2.1 3 (by omega)
  have qFourthBit := carry_bounded Q N qAd.2.2.1 (N-4) (by omega)
  have ranges :
      (Q 1=9 ∧ (lambda=0 → Q 3≤3) ∧
        (lambda=1 → 5≤Q 3 ∧ Q 3≤8)) ∨
      (Q 1=14 ∧ (lambda=0 → 10≤Q 3 ∧ Q 3≤13) ∧
        (lambda=1 → 15≤Q 3 ∧ Q 3≤18)) := by
    rcases qModes with nine | fourteen
    · left
      exact ⟨nine.1,by omega,by omega⟩
    · right
      exact ⟨fourteen.1,by omega,by omega⟩

  have rIndex : (u-16)-1=u-17 := by omega
  obtain ⟨_clock,rAd,rMap,rWidthRaw⟩ :=
    actual_previous (u-16) (by omega)
  rw [rIndex] at rAd rMap rWidthRaw
  rw [qWidth] at rWidthRaw
  change Admissible K R at rAd
  change (∀ j, nextColumns R K j=Q j) at rMap
  change N=nextWidth R K at rWidthRaw
  refine ⟨original,oldPorts,?_⟩
  change Admissible K R ∧ (∀ j, nextColumns R K j=Q j) ∧
    ((Q 1=9 ∧ (lambda=0 → Q 3≤3) ∧
        (lambda=1 → 5≤Q 3 ∧ Q 3≤8)) ∨
     (Q 1=14 ∧ (lambda=0 → 10≤Q 3 ∧ Q 3≤13) ∧
        (lambda=1 → 15≤Q 3 ∧ Q 3≤18))) ∧
    ((carry R K=0 ∧ K=N ∧ R 0=2 ∧ carry R 1=0 ∧
        carry R (K-1)=0 ∧
        ((Q 1=9 ∧ R 1=4 ∧ R 2=17 ∧ carry R 2=0 ∧ carry R 3=1 ∧
            carry R (K-2)=1 ∧ carry R (K-3)=1 ∧
            9≤R 3 ∧ R 3≤13 ∧ carry R 4=1 ∧
            Q 3+19=2*R 3+carry R (K-4) ∧
            4*R 3+2*carry R (K-4)+carry Q (N-4)=F 3+36+9*lambda) ∨
         (Q 1=14 ∧ R 1=7 ∧ R 2=7 ∧ carry R 2=0 ∧ carry R 3=0 ∧
            carry R (K-2)=0 ∧ carry R (K-3)=0 ∧
            5≤R 3 ∧ R 3≤9 ∧ carry R 4=0 ∧
            Q 3=2*R 3+carry R (K-4) ∧
            4*R 3+2*carry R (K-4)+carry Q (N-4)=F 3+18+9*lambda ∧
            (lambda=0 → R 3≤6) ∧ (lambda=1 → 7≤R 3) ∧
            TwoSevenSevenGrowingAt (u-17)))) ∨
     (carry R K=1 ∧ K+1=N ∧ 4≤K ∧ Q 1=9 ∧
        R 0=13 ∧ R 1=5 ∧ R 2=9 ∧ carry R 1=1 ∧
        carry R 2=0 ∧ carry R 3=0 ∧ carry R 4=1 ∧
        carry R (K-1)=0 ∧ carry R (K-2)=1 ∧ carry R (K-3)=1 ∧
        extended R K (K-1)=3 ∧ extended R K (K-2)=6 ∧
        extended R K (K-3)=0 ∧ R 3=Q 3+10 ∧
        extended R K (K-4)=Q 3+carry R (K-4) ∧
        2*R 3+carry Q (N-4)=F 3+18+9*lambda))
  refine ⟨rAd,rMap,ranges,?_⟩
  by_cases flat : carry R K=0
  · have width : K=N := by
      have same : N=K := by
        simpa only [nextWidth,flat,if_true] using rWidthRaw
      exact same.symm
    have zero := actual_flat_cell R K 0 4 rAd (by omega) flat
      ((rMap 0).trans qHead)
    have one := actual_flat_cell R K 1 (Q 1) rAd (by omega) flat (rMap 1)
    have two := actual_flat_cell R K 2 (Q 2) rAd (by omega) flat (rMap 2)
    have three := actual_flat_cell R K 3 (Q 3) rAd (by omega) flat (rMap 3)
    have initial : carry R 0=0 := rfl
    rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,e0⟩
    rcases one with ⟨a1,_l1b,_h1b,_l2,h2,o1,r1,e1⟩
    rcases two with ⟨a2,_l2b,_h2b,_l3,h3,o2,r2,e2⟩
    rcases three with ⟨a3,_l3b,_h3b,_l4,h4,o3,r3,e3⟩
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 e0
    have first : R 0=2 ∧ carry R 1=0 ∧ carry R (K-1)=0 := by omega
    refine Or.inl ⟨flat,width,first.1,first.2.1,first.2.2,?_⟩
    rcases qModes with nine | fourteen
    · left
      have middle : R 1=4 ∧ carry R 2=0 ∧ carry R (K-2)=1 := by omega
      have final : R 2=17 ∧ carry R 3=1 ∧ carry R (K-3)=1 := by omega
      have fourth : 9≤R 3 ∧ R 3≤13 ∧ carry R 4=1 ∧
          Q 3+19=2*R 3+carry R (K-4) := by omega
      exact ⟨nine.1,middle.1,final.1,middle.2.1,final.2.1,middle.2.2,
        final.2.2,fourth.1,fourth.2.1,fourth.2.2.1,fourth.2.2.2,by omega⟩
    · right
      have middle : R 1=7 ∧ carry R 2=0 ∧ carry R (K-2)=0 := by omega
      have final : R 2=7 ∧ carry R 3=0 ∧ carry R (K-3)=0 := by omega
      have fourth : 5≤R 3 ∧ R 3≤9 ∧ carry R 4=0 ∧
          Q 3=2*R 3+carry R (K-4) := by omega
      have earlier := actual_two_seven_seven_growing (u-17) (by omega)
        (by change 5≤K; omega) first.1 middle.1 final.1 fourth.1 fourth.2.1
      exact ⟨fourteen.1,middle.1,final.1,middle.2.1,final.2.1,middle.2.2,
        final.2.2,fourth.1,fourth.2.1,fourth.2.2.1,fourth.2.2.2,
        by omega,by omega,by omega,earlier⟩
  · have bit := carry_bounded R K rAd.2.2.1 K (Nat.le_refl _)
    have grow : carry R K=1 := by omega
    have width : K+1=N := by
      have same : N=K+1 := by
        simpa only [nextWidth,flat,if_false] using rWidthRaw
      exact same.symm
    have rRoom : 4≤K := by omega
    have zero := actual_grow_cell R K 0 4 rAd (by omega) grow
      ((rMap 0).trans qHead)
    have one := actual_grow_cell R K 1 (Q 1) rAd (by omega) grow (rMap 1)
    have two := actual_grow_cell R K 2 (Q 2) rAd (by omega) grow (rMap 2)
    have three := actual_grow_cell R K 3 (Q 3) rAd (by omega) grow (rMap 3)
    have initial : carry R 0=0 := rfl
    have terminal : extended R K K=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,grow]
    rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,d0,e0⟩
    rcases one with ⟨a1,_l1b,_h1b,_l2,h2,o1,r1,d1,e1⟩
    rcases two with ⟨a2,_l2b,_h2b,_l3,h3,o2,r2,d2,e2⟩
    rcases three with ⟨a3,_l3b,_h3b,_l4,h4,o3,r3,d3,e3⟩
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 d0 e0
    have first : R 0=13 ∧ carry R 1=1 ∧
        extended R K (K-1)=3+carry R (K-1) := by omega
    rcases qModes with nine | fourteen
    · have secondModes :
          (R 1=5 ∧ carry R (K-1)=0 ∧ carry R 2=0 ∧
            extended R K (K-2)=5+carry R (K-2)) ∨
          (R 1=14 ∧ carry R (K-1)=1 ∧ carry R 2=1 ∧
            extended R K (K-2)=4+carry R (K-2)) := by omega
      have middle : R 1=5 ∧ carry R (K-1)=0 ∧ carry R 2=0 ∧
          carry R (K-2)=1 ∧ extended R K (K-2)=6 := by
        rcases secondModes with five | fourteen <;> omega
      have final : R 2=9 ∧ carry R 3=0 ∧ carry R (K-3)=1 ∧
          extended R K (K-3)=0 := by omega
      have fourth : R 3=Q 3+10 ∧ carry R 4=1 ∧
          extended R K (K-4)=Q 3+carry R (K-4) := by omega
      exact Or.inr ⟨grow,width,rRoom,nine.1,first.1,middle.1,final.1,
        first.2.1,middle.2.2.1,final.2.1,fourth.2.1,middle.2.1,
        middle.2.2.2.1,final.2.2.1,by omega,middle.2.2.2.2,
        final.2.2.2,fourth.1,fourth.2.2,by omega⟩
    · omega

theorem same_growing_fourteen_eight_zero_four_history
    (u : Nat) (time : 19≤u) (held : FourteenEightZeroFlatFourAt u) :
    FourteenEightZeroFourHistoryAt u := by
  refine ⟨held,?_⟩
  intro secondOne supplied epsilonZero
  exact (same_growing_fifteen_eight_zero_four_history u time held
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

def SuppliedEightZeroFourHistoryAt (t : Nat) : Prop :=
  ∀ (r count s b : Nat),
    t-6=r+4*count → count=0 → r=s+1 → b+1=s →
    FiveStepPreviousAt b s →
    FiveStepPreviousAt b s ∧ b-3=t-11 ∧
      (UGrowingFourteenAt (b-3) → FourteenEightZeroFourHistoryAt (b-3))

theorem same_supplied_eight_zero_four_history
    (t : Nat) (time : 110≤t) (previous : SuppliedEightZeroFlatFourAt t) :
    SuppliedEightZeroFourHistoryAt t := by
  intro r count s b clock zero origin earlier held
  have joined := previous r count s b clock zero origin earlier held
  have actualClock : b-3=t-11 := joined.2.1
  have earlierRoom : 19≤b-3 := by omega
  refine ⟨joined.1,actualClock,?_⟩
  intro growing
  exact same_growing_fourteen_eight_zero_four_history (b-3) earlierRoom
    (joined.2.2 growing)

theorem same_supplied_k2_1191_zero_eight_zero_four_history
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
    ((((((((((((IncomingEntryProfiledRun t L 2 W d e g ∧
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
      ∧ (columnSum g W 3=0 → ActualUPreviousAt t W w g)) ∧ SuppliedFourteenFirstAt t) ∧ SuppliedFourteenTenAt t) ∧ SuppliedFourteenOneSurvivorAt t) ∧ SuppliedFourteenSevenExcludedAt t) ∧ SuppliedFourteenSixteenImageAt t) ∧ SuppliedSixteenAncestorAt t) ∧ SuppliedFifteenElevenAt t) ∧ SuppliedEightAncestorAt t) ∧ SuppliedEightZeroAt t) ∧ SuppliedEightZeroNineAt t) ∧ SuppliedEightZeroFlatFourAt t) ∧ SuppliedEightZeroFourHistoryAt t := by
  have whole := same_supplied_k2_1191_zero_eight_zero_flat_four
    t L d time canonical minimal palindrome W e g flat low incoming
    growing later profile prefix1191
  exact ⟨whole,same_supplied_eight_zero_four_history t time whole.2⟩

end Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory
