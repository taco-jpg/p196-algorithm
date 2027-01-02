import P196.Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive
import P196.Direct196Nongrowth.ActualFourteenSevenSixteenAncestry

/-!
SOURCE_ONLY_UNCOMPILED.
The SAME alpha0 actual growing11 row has a flat5/12 predecessor.
Its next incoming edge must genuinely grow from14/second7 or16.
Actual third/fourth ports and the original selected record are retained.
Shared canonical ancestry is consumed only with derived actual room/time.
-/
namespace Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen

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
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.ThreeEntryElevenCountZeroSevenHistory
open Direct196Nongrowth.ActualFourteenSevenSixteenAncestry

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

def ElevenFiveFourteenPortsAt (s : Nat) : Prop :=
  let S := ActualColumns s
  let T := ActualColumns (s-1)
  let A := ActualColumns (s-2)
  let N := ActualWidth s
  let K := ActualWidth (s-2)
  let beta := carry S (N-2)
  let epsilon := carry A (K-1)
  let delta := carry A (K-2)
  let zeta := carry A (K-3)
  let kappa := carry A (K-4)
  let xi := carry T (N-4)
  5≤N ∧ ActualWidth (s-1)=N ∧ 4≤K ∧ K+1=N ∧
  Admissible N T ∧ carry T N=0 ∧ (∀ j, nextColumns T N j=S j) ∧
  T 0=5 ∧ carry T 1=0 ∧ carry T (N-1)=1 ∧
  T 1=12 ∧ carry T 2=1 ∧ carry T (N-2)=1 ∧
  T 2=10+5*beta ∧ carry T 3=1 ∧ carry T (N-3)+beta=1 ∧
  Admissible K A ∧ carry A K=1 ∧ (∀ j, nextColumns A K j=T j) ∧
  A 0=14 ∧ carry A 1=1 ∧
  epsilon≤1 ∧ delta≤1 ∧ zeta≤1 ∧ kappa≤1 ∧ xi≤1 ∧
  A 1=7+9*epsilon ∧ carry A 2=epsilon ∧
  extended A K (K-1)=4+epsilon ∧
  extended A K (K-2)+epsilon=7+delta ∧
  A 2=3+5*beta+9*delta ∧ carry A 3=delta ∧
  extended A K (K-3)+delta=3+5*beta+zeta ∧
  S 3=(T 3+1)%10+(T 3+xi)%10 ∧
  carry T 4=(T 3+1)/10 ∧ carry T (N-3)=(T 3+xi)/10 ∧
  T 3=(A 3+delta)%10+extended A K (K-3) ∧
  carry A 4=(A 3+delta)/10 ∧ zeta=(A 3+kappa)/10 ∧
  extended A K (K-4)=(A 3+kappa)%10

private theorem actual_eleven_five_fourteen
    (s : Nat) (time : 3≤s) (room : 5≤ActualWidth s)
    (head : ActualHead s=11) (second : ActualColumns s 1=5)
    (third : ActualColumns s 2=
      2+9*carry (ActualColumns s) (ActualWidth s-2)) :
    ElevenFiveFourteenPortsAt s := by
  let S := ActualColumns s
  let T := ActualColumns (s-1)
  let A := ActualColumns (s-2)
  let B := ActualColumns (s-3)
  let N := ActualWidth s
  let beta := carry S (N-2)
  let J := ActualWidth (s-1)
  let K := ActualWidth (s-2)
  let L := ActualWidth (s-3)
  change 5≤N at room
  change S 0=11 at head
  change S 1=5 at second
  change S 2=2+9*beta at third
  have sAd := actual_admissible s
  change Admissible N S at sAd
  have betaBound := carry_bounded S N sAd.2.2.1 (N-2) (by omega)
  change beta≤1 at betaBound
  obtain ⟨_tClock,tAd,tMap,tWidthRaw⟩ := actual_previous s (by omega)
  change Admissible J T at tAd
  change (∀ j, nextColumns T J j=S j) at tMap
  change N=nextWidth T J at tWidthRaw
  have tFlat : carry T J=0 := by
    by_cases flat : carry T J=0
    · exact flat
    · have bounded := carry_bounded T J tAd.2.2.1 J (Nat.le_refl _)
      have grow : carry T J=1 := by omega
      have width : J+1=N := by
        have same : N=J+1 := by
          simpa only [nextWidth,flat,if_false] using tWidthRaw
        exact same.symm
      have cell := actual_grow_cell T J 0 11 tAd (by omega) grow
        ((tMap 0).trans head)
      have initial : carry T 0=0 := rfl
      have terminal : extended T J J=1 := by
        simp only [extended,Nat.lt_irrefl,if_false,grow]
      rcases cell with ⟨_a,_lo,_hi,_loNext,_hiNext,_ord,_ref,_delay,emit⟩
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at emit
      omega
  have tWidth : J=N := by
    have same : N=J := by
      simpa only [nextWidth,tFlat,if_true] using tWidthRaw
    exact same.symm
  rw [tWidth] at tAd tMap tFlat
  have tZero := actual_flat_cell T N 0 11 tAd (by omega) tFlat
    ((tMap 0).trans head)
  have tOne := actual_flat_cell T N 1 5 tAd (by omega) tFlat
    ((tMap 1).trans second)
  have tTwo := actual_flat_cell T N 2 (S 2) tAd (by omega) tFlat (tMap 2)
  have tInitial : carry T 0=0 := rfl
  rcases tZero with ⟨tA0,_tL0,_tH0,_tL1,tH1,tO0,tR0,tE0⟩
  rcases tOne with ⟨tA1,_tL1b,_tH1b,_tL2,tH2,tO1,tR1,tE1⟩
  rcases tTwo with ⟨tA2,_tL2b,_tH2b,_tL3,tH3,tO2,tR2,tE2⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,tInitial] at tO0 tR0 tE0
  have tFirst : T 0=5 ∧ carry T 1=0 ∧ carry T (N-1)=1 := by omega
  have tSecond : T 1=12 ∧ carry T 2=1 ∧ carry T (N-2)=1 := by omega
  have tThird : T 2=10+5*beta ∧ carry T 3=1 ∧
      carry T (N-3)+beta=1 := by omega

  have aIndex : (s-1)-1=s-2 := by omega
  obtain ⟨_aClock,aAd,aMap,aWidthRaw⟩ := actual_previous (s-1) (by omega)
  rw [aIndex] at aAd aMap aWidthRaw
  change Admissible K A at aAd
  change (∀ j, nextColumns A K j=T j) at aMap
  change J=nextWidth A K at aWidthRaw
  rw [tWidth] at aWidthRaw
  have aNonzero : carry A K≠0 := by
    intro flat
    have aWidth : K=N := by
      have same : N=K := by
        simpa only [nextWidth,flat,if_true] using aWidthRaw
      exact same.symm
    rw [aWidth] at aAd aMap flat
    have aZero := actual_flat_cell A N 0 5 aAd (by omega) flat
      ((aMap 0).trans tFirst.1)
    have aOne := actual_flat_cell A N 1 12 aAd (by omega) flat
      ((aMap 1).trans tSecond.1)
    have aTwo := actual_flat_cell A N 2 (T 2) aAd (by omega) flat (aMap 2)
    have aInitial : carry A 0=0 := rfl
    rcases aZero with ⟨aA0,_aL0,_aH0,_aL1,aH1,aO0,aR0,aE0⟩
    rcases aOne with ⟨aA1,_aL1b,_aH1b,_aL2,aH2,aO1,aR1,aE1⟩
    rcases aTwo with ⟨aA2,_aL2b,_aH2b,_aL3,aH3,aO2,aR2,aE2⟩
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,aInitial] at aO0 aR0 aE0
    have aFirst : A 0=2 ∧ carry A 1=0 ∧ carry A (N-1)=1 := by omega
    have aSecond : A 1=16 ∧ carry A 2=1 ∧ carry A (N-2)=0 := by omega
    have aThird : A 2=4+3*beta ∧ carry A 3=0 ∧
        carry A (N-3)+beta=1 := by omega
    have bIndex : (s-2)-1=s-3 := by omega
    obtain ⟨_bClock,bAd,bMap,bWidthRaw⟩ := actual_previous (s-2) (by omega)
    rw [bIndex] at bAd bMap bWidthRaw
    change Admissible L B at bAd
    change (∀ j, nextColumns B L j=A j) at bMap
    change K=nextWidth B L at bWidthRaw
    rw [aWidth] at bWidthRaw
    have bFlat : carry B L=0 := by
      by_cases flat : carry B L=0
      · exact flat
      · have bounded := carry_bounded B L bAd.2.2.1 L (Nat.le_refl _)
        have grow : carry B L=1 := by omega
        have width : L+1=N := by
          have same : N=L+1 := by
            simpa only [nextWidth,flat,if_false] using bWidthRaw
          exact same.symm
        have zero := actual_grow_cell B L 0 2 bAd (by omega) grow
          ((bMap 0).trans aFirst.1)
        have one := actual_grow_cell B L 1 16 bAd (by omega) grow
          ((bMap 1).trans aSecond.1)
        have initial : carry B 0=0 := rfl
        have terminal : extended B L L=1 := by
          simp only [extended,Nat.lt_irrefl,if_false,grow]
        rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,d0,e0⟩
        rcases one with ⟨a1,_l1b,_h1b,_l2,_h2,_o1,_r1,_d1,e1⟩
        simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 d0 e0
        have first : B 0=11 ∧ carry B 1=1 ∧
            extended B L (L-1)=1+carry B (L-1) := by omega
        omega
    have bWidth : L=N := by
      have same : N=L := by
        simpa only [nextWidth,bFlat,if_true] using bWidthRaw
      exact same.symm
    rw [bWidth] at bAd bMap bFlat
    have bZero := actual_flat_cell B N 0 2 bAd (by omega) bFlat
      ((bMap 0).trans aFirst.1)
    have bOne := actual_flat_cell B N 1 16 bAd (by omega) bFlat
      ((bMap 1).trans aSecond.1)
    have bTwo := actual_flat_cell B N 2 (A 2) bAd (by omega) bFlat (bMap 2)
    have bInitial : carry B 0=0 := rfl
    rcases bZero with ⟨bA0,_bL0,_bH0,_bL1,bH1,bO0,bR0,bE0⟩
    rcases bOne with ⟨bA1,_bL1b,_bH1b,_bL2,bH2,bO1,bR1,bE1⟩
    rcases bTwo with ⟨bA2,_bL2b,_bH2b,_bL3,bH3,bO2,bR2,bE2⟩
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,bInitial] at bO0 bR0 bE0
    have bFirst : B 0=1 ∧ carry B 1=0 ∧ carry B (N-1)=0 := by omega
    have bSecond : B 1=8 ∧ carry B 2=0 ∧ carry B (N-2)=0 := by omega
    have bThird : B 2=2+beta ∧ carry B 3=0 ∧
        carry B (N-3)=beta := by omega
    have cap := actual_one_positive_second_lower (s-3)
      (by change 3≤L; omega) bFirst.1 (by change 0<B 1; omega)
    change B 1≤B 2+2 at cap
    omega

  have aBit := carry_bounded A K aAd.2.2.1 K (Nat.le_refl _)
  have aGrow : carry A K=1 := by omega
  have aWidth : K+1=N := by
    have same : N=K+1 := by
      simpa only [nextWidth,aNonzero,if_false] using aWidthRaw
    exact same.symm
  have aRoom : 4≤K := by omega
  let epsilon := carry A (K-1)
  let delta := carry A (K-2)
  let zeta := carry A (K-3)
  let kappa := carry A (K-4)
  let xi := carry T (N-4)
  have zero := actual_grow_cell A K 0 5 aAd (by omega) aGrow
    ((aMap 0).trans tFirst.1)
  have one := actual_grow_cell A K 1 12 aAd (by omega) aGrow
    ((aMap 1).trans tSecond.1)
  have two := actual_grow_cell A K 2 (T 2) aAd (by omega) aGrow (aMap 2)
  have three := actual_grow_cell A K 3 (T 3) aAd (by omega) aGrow (aMap 3)
  have tThree := actual_flat_cell T N 3 (S 3) tAd (by omega) tFlat (tMap 3)
  have initial : carry A 0=0 := rfl
  have terminal : extended A K K=1 := by
    simp only [extended,Nat.lt_irrefl,if_false,aGrow]
  rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,d0,e0⟩
  rcases one with ⟨a1,_l1b,_h1b,_l2,h2,o1,r1,d1,e1⟩
  rcases two with ⟨a2,_l2b,_h2b,_l3,h3,o2,r2,d2,e2⟩
  rcases three with ⟨_a3,_l3b,_h3b,_l4,h4,o3,r3,d3,e3⟩
  rcases tThree with ⟨_tA3,_tL3,_tH3,_tL4,tH4,tO3,tR3,tE3⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 d0 e0
  change epsilon≤1 at h1
  change delta≤1 at h2
  change zeta≤1 at h3
  change kappa≤1 at h4
  change xi≤1 at tH4
  have aFirst : A 0=14 ∧ carry A 1=1 ∧
      extended A K (K-1)=4+epsilon := by omega
  have aSecond : A 1=7+9*epsilon ∧ carry A 2=epsilon ∧
      extended A K (K-2)+epsilon=7+delta := by omega
  have aThird : A 2=3+5*beta+9*delta ∧ carry A 3=delta ∧
      extended A K (K-3)+delta=3+5*beta+zeta := by omega
  rw [tThird.2.1] at tO3 tE3
  rw [aThird.2.1] at o3 e3
  exact ⟨room,tWidth,aRoom,aWidth,tAd,tFlat,tMap,
    tFirst.1,tFirst.2.1,tFirst.2.2,tSecond.1,tSecond.2.1,tSecond.2.2,
    tThird.1,tThird.2.1,tThird.2.2,aAd,aGrow,aMap,
    aFirst.1,aFirst.2.1,h1,h2,h3,h4,tH4,
    aSecond.1,aSecond.2.1,aFirst.2.2,aSecond.2.2,
    aThird.1,aThird.2.1,aThird.2.2,tE3,tO3,tR3,e3,o3,r3,d3⟩

def ActualFourteenSevenSixteenAt (s : Nat) : Prop :=
  let K := ActualWidth s
  ∃ v : Nat → Nat,
    Canonical (orbit 196 s) v K ∧
    (∀ j, j<K → columnSum v K j=ActualColumns s j) ∧
    (ActualColumns s 1=7 →
      (∃ w u : Nat → Nat,
      Canonical (orbit 196 (s-1)) w K ∧
      SameIncomingDigits w v K K ∧
      carry (columnSum w K) K=0 ∧
      columnSum w K 0=7 ∧ columnSum w K 1=3 ∧
      Canonical (orbit 196 (s-2)) u K ∧
      SameIncomingDigits u w K K ∧ SevenImageModes K K u w ∧
      carry (columnSum u K) K=0 ∧
      columnSum u K 0=3 ∧ columnSum u K 1=11)) ∧
    (ActualColumns s 1=16 →
      (∃ (w u : Nat → Nat) (J : Nat),
      Canonical (orbit 196 (s-1)) w K ∧
      SameIncomingDigits w v K K ∧
      carry (columnSum w K) K=0 ∧
      columnSum w K 0=7 ∧ columnSum w K 1=8 ∧
      Canonical (orbit 196 (s-2)) u J ∧
      SameIncomingDigits u w J K ∧ SevenImageModes J K u w ∧
      J+1=K ∧ carry (columnSum u J) J=1 ∧
      columnSum u J 0=16 ∧ columnSum u J 1=10))

private theorem actual_fourteen_shared_ancestry
    (s : Nat) (time : 6≤s) (room : 4≤ActualWidth s)
    (head : ActualHead s=14) : ActualFourteenSevenSixteenAt s := by
  obtain ⟨v,canonical,columns⟩ := actual_representation s
  have actualHead : columnSum v (ActualWidth s) 0=14 := by
    rw [columns 0 canonical.1]
    exact head
  refine ⟨v,canonical,columns,?_,?_⟩
  · intro seven
    have actualSecond : columnSum v (ActualWidth s) 1=7 := by
      rw [columns 1 (by omega)]
      exact seven
    exact actual_fourteen_seven_two_flat s (ActualWidth s) v (by omega)
      canonical room actualHead actualSecond
  · intro sixteen
    have actualSecond : columnSum v (ActualWidth s) 1=16 := by
      rw [columns 1 (by omega)]
      exact sixteen
    exact actual_fourteen_sixteen_growing_flat s (ActualWidth s) v time
      canonical room actualHead actualSecond

def GrowingFourteenFourthAt (r : Nat) : Prop :=
  let R := ActualColumns r
  let S := ActualColumns (r-1)
  let T := ActualColumns (r-2)
  let A := ActualColumns (r-3)
  let N := ActualWidth (r-1)
  let K := ActualWidth (r-3)
  let beta := carry S (N-2)
  let eta := carry S (N-3)
  let delta := carry A (K-2)
  let zeta := carry A (K-3)
  let kappa := carry A (K-4)
  let xi := carry T (N-4)
  eta=beta ∧ carry T 4+beta=1 ∧
  S 3+19=2*T 3+xi+20*beta ∧
  (beta=0 → 11≤T 3 ∧ T 3≤13) ∧
  (beta=1 → delta=1 ∧ zeta=0 ∧ kappa=0 ∧
    A 2=17 ∧ A 3=9 ∧ carry A 4=1 ∧ T 3=7 ∧
    S 3=15+xi ∧ R 3=8+xi)

def TwoSevenSevenFourteenAt (r : Nat) : Prop :=
  TwoSevenSevenFiveAt r ∧ ElevenFiveFourteenPortsAt (r-1) ∧
  GrowingFourteenFourthAt r ∧ ActualFourteenSevenSixteenAt (r-3)

private theorem actual_two_seven_seven_fourteen
    (r : Nat) (time : 9≤r) (held : TwoSevenSevenFiveAt r)
    (lower : 5≤ActualColumns r 3) (upper : ActualColumns r 3≤9) :
    TwoSevenSevenFourteenAt r := by
  have original := held
  let R := ActualColumns r
  let S := ActualColumns (r-1)
  let T := ActualColumns (r-2)
  let A := ActualColumns (r-3)
  let N := ActualWidth (r-1)
  let K := ActualWidth (r-3)
  let beta := carry S (N-2)
  let eta := carry S (N-3)
  let delta := carry A (K-2)
  let zeta := carry A (K-3)
  let kappa := carry A (K-4)
  let xi := carry T (N-4)
  have sSecond : S 1=5 := held.2.2
  obtain ⟨_rRoom,sRoom,_sWidth,_sAd,_sGrow,_sMap,sHead,_sOrdOne,
    _alphaBound,betaBound,etaBound,_oldSecond,_sOrdTwo,_sOrdThree,
    _sOrdFour,_delayOne,_delayTwo,_refFour,_delayFour,modes⟩ := held.1
  change 5≤N at sRoom
  change S 0=11 at sHead
  change beta≤1 at betaBound
  change eta≤1 at etaBound
  change 5≤R 3 at lower
  change R 3≤9 at upper
  have sThird : S 2=2+9*beta := by
    rcases modes with zeroMode | firstMode | secondMode <;> omega
  have sFourth : S 3+2=R 3+9*eta := by
    rcases modes with zeroMode | firstMode | secondMode <;> omega
  have ports := actual_eleven_five_fourteen (r-1) (by omega)
    sRoom sHead sSecond sThird
  have data := ports
  dsimp only [ElevenFiveFourteenPortsAt] at data
  have tIndex : (r-1)-1=r-2 := by omega
  have aIndex : (r-1)-2=r-3 := by omega
  rw [tIndex,aIndex] at data
  obtain ⟨_pRoom,_tWidth,aRoom,_aWidth,tAd,_tFlat,_tMap,
    _tHead,_tOrdOne,_tRefOne,_tSecond,_tOrdTwo,_tRefTwo,
    _tThird,_tOrdThree,tRefThree,aAd,_aGrow,_aMap,aHead,_aOrdOne,
    _epsilonBound,deltaBound,zetaBound,kappaBound,xiBound,
    _aSecond,_aOrdTwo,_aDelayOne,_aDelayTwo,aThird,_aOrdThree,
    aDelayThree,tFourth,tOrdFour,tRefFour,aFourth,aOrdFour,
    aRefFour,_aDelayFour⟩ := data
  change 4≤K at aRoom
  change Admissible N T at tAd
  change Admissible K A at aAd
  change A 0=14 at aHead
  change delta≤1 at deltaBound
  change zeta≤1 at zetaBound
  change kappa≤1 at kappaBound
  change xi≤1 at xiBound
  change carry T (N-3)+beta=1 at tRefThree
  change A 2=3+5*beta+9*delta at aThird
  change extended A K (K-3)+delta=3+5*beta+zeta at aDelayThree
  change S 3=(T 3+1)%10+(T 3+xi)%10 at tFourth
  change carry T 4=(T 3+1)/10 at tOrdFour
  change carry T (N-3)=(T 3+xi)/10 at tRefFour
  change T 3=(A 3+delta)%10+extended A K (K-3) at aFourth
  change carry A 4=(A 3+delta)/10 at aOrdFour
  change zeta=(A 3+kappa)/10 at aRefFour
  have tBound := tAd.2.2.1 3 (by omega)
  have aBound := aAd.2.2.1 3 (by omega)
  have sBounds : 3≤S 3 ∧ S 3≤16 ∧ S 3≠9 := by omega
  have coupled : carry T 4+beta=1 ∧
      S 3+19=2*T 3+xi+20*beta := by
    by_cases zero : beta=0 <;> omega
  have lowMode : beta=0 → eta=0 ∧ 11≤T 3 ∧ T 3≤13 := by
    intro zero
    omega
  have highMode : beta=1 → eta=1 ∧
      delta=1 ∧ zeta=0 ∧ kappa=0 ∧ A 2=17 ∧ A 3=9 ∧
      carry A 4=1 ∧ T 3=7 ∧ S 3=15+xi ∧ R 3=8+xi := by
    intro one
    have small : T 3≤7 := by omega
    have delayState : delta=1 ∧ zeta=0 ∧
        extended A K (K-3)=7 ∧ T 3=7 := by omega
    have sourceAlias : A 3=9 ∧ carry A 4=1 ∧ kappa=0 := by omega
    omega
  have fourth : GrowingFourteenFourthAt r := by
    change eta=beta ∧ carry T 4+beta=1 ∧
      S 3+19=2*T 3+xi+20*beta ∧
      (beta=0 → 11≤T 3 ∧ T 3≤13) ∧
      (beta=1 → delta=1 ∧ zeta=0 ∧ kappa=0 ∧
        A 2=17 ∧ A 3=9 ∧ carry A 4=1 ∧ T 3=7 ∧
        S 3=15+xi ∧ R 3=8+xi)
    refine ⟨?_,coupled.1,coupled.2,?_,?_⟩
    · by_cases zero : beta=0
      · have exactEta := (lowMode zero).1
        omega
      · have one : beta=1 := by omega
        have exactEta := (highMode one).1
        omega
    · intro zero
      exact (lowMode zero).2
    · intro one
      exact (highMode one).2
  have ancestry := actual_fourteen_shared_ancestry (r-3)
    (by omega) aRoom aHead
  exact ⟨original,ports,fourth,ancestry⟩

def EightZeroFourFourteenPortsAt (u : Nat) : Prop :=
  EightZeroFourFivePortsAt u ∧
  (ActualColumns (u-16) 1=14 → TwoSevenSevenFourteenAt (u-17))

def FourteenEightZeroFourFourteenAt (u : Nat) : Prop :=
  FourteenEightZeroFourFiveAt u ∧
  (ActualColumns (u-2) 1=1 → GrowingFifteenPreviousAt u →
    carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0 →
    EightZeroFourFourteenPortsAt u)

theorem same_growing_fifteen_eight_zero_four_fourteen
    (u : Nat) (time : 26≤u) (held : FourteenEightZeroFourFiveAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (supplied : GrowingFifteenPreviousAt u)
    (epsilonZero :
      carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0) :
    FourteenEightZeroFourFiveAt u ∧ GrowingFifteenPreviousAt u ∧
      EightZeroFourFourteenPortsAt u := by
  have ports := held.2 secondOne supplied epsilonZero
  refine ⟨held,supplied,ports,?_⟩
  intro qFourteen
  have selected := ports.2 qFourteen
  have bounds : 5≤ActualColumns (u-17) 3 ∧ ActualColumns (u-17) 3≤9 := by
    obtain ⟨_rAd,_rMap,_ranges,routes⟩ := ports.1
    rcases routes with flat | grown
    · obtain ⟨_flat,_width,_head,_ordinary,_reflected,alternatives⟩ := flat
      rcases alternatives with nine | fourteen
      · have qNine : ActualColumns (u-16) 1=9 := nine.1
        omega
      · obtain ⟨_qFourteen,_second,_third,_ordinaryTwo,_ordinaryThree,
          _reflectedTwo,_reflectedThree,lower,upper,_ordinaryFour,
          _fourth,_joint,_lambdaZero,_lambdaOne,_actualEarlier⟩ := fourteen
        exact ⟨lower,upper⟩
    · have qNine : ActualColumns (u-16) 1=9 := grown.2.2.2.1
      omega
  exact actual_two_seven_seven_fourteen (u-17) (by omega)
    selected bounds.1 bounds.2

theorem same_growing_fourteen_eight_zero_four_fourteen
    (u : Nat) (time : 26≤u) (held : FourteenEightZeroFourFiveAt u) :
    FourteenEightZeroFourFourteenAt u := by
  refine ⟨held,?_⟩
  intro secondOne supplied epsilonZero
  exact (same_growing_fifteen_eight_zero_four_fourteen u time held
    secondOne supplied epsilonZero).2.2

def SuppliedEightZeroFourFourteenAt (t : Nat) : Prop :=
  ∀ (r count s b : Nat),
    t-6=r+4*count → count=0 → r=s+1 → b+1=s →
    FiveStepPreviousAt b s →
    FiveStepPreviousAt b s ∧ b-3=t-11 ∧
      (UGrowingFourteenAt (b-3) → FourteenEightZeroFourFourteenAt (b-3))

theorem same_supplied_eight_zero_four_fourteen
    (t : Nat) (time : 110≤t) (previous : SuppliedEightZeroFourFiveAt t) :
    SuppliedEightZeroFourFourteenAt t := by
  intro r count s b clock zero origin earlier held
  have joined := previous r count s b clock zero origin earlier held
  have actualClock : b-3=t-11 := joined.2.1
  have earlierRoom : 26≤b-3 := by omega
  refine ⟨joined.1,actualClock,?_⟩
  intro growing
  exact same_growing_fourteen_eight_zero_four_fourteen (b-3) earlierRoom
    (joined.2.2 growing)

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

theorem same_supplied_k2_1191_zero_eight_zero_four_fourteen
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
    ((((((((((((((IncomingEntryProfiledRun t L 2 W d e g ∧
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
      ∧ (columnSum g W 3=0 → ActualUPreviousAt t W w g)) ∧ SuppliedFourteenFirstAt t) ∧ SuppliedFourteenTenAt t) ∧ SuppliedFourteenOneSurvivorAt t) ∧ SuppliedFourteenSevenExcludedAt t) ∧ SuppliedFourteenSixteenImageAt t) ∧ SuppliedSixteenAncestorAt t) ∧ SuppliedFifteenElevenAt t) ∧ SuppliedEightAncestorAt t) ∧ SuppliedEightZeroAt t) ∧ SuppliedEightZeroNineAt t) ∧ SuppliedEightZeroFlatFourAt t) ∧ SuppliedEightZeroFourHistoryAt t) ∧ SuppliedEightZeroFourFiveAt t) ∧ SuppliedEightZeroFourFourteenAt t := by
  have whole := same_supplied_k2_1191_zero_eight_zero_four_five
    t L d time canonical minimal palindrome W e g flat low incoming
    growing later profile prefix1191
  exact ⟨whole,same_supplied_eight_zero_four_fourteen t time whole.2⟩

end Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen
