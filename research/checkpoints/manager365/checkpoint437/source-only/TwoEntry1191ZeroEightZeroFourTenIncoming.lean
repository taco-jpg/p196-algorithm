import P196.Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourSixteen
import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal

/- SOURCE_ONLY_UNCOMPILED. The same beta1 C16/10/16 record supplies four flat
predecessors, then an actual growing10/9/3 row. Its incoming edge forces the
high-fourth reflected cut to zero and preserves all four original epsilon/sigma
aliases. A new actual growing9/9/13 predecessor remains; no return or whole
branch exclusion is claimed. The complete original17 result is retained first. -/
namespace Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourTenIncoming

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
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen
open Direct196Nongrowth.ActualFourteenSevenSeventeenNineExcluded

open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourSixteen

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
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

private theorem actual_canonical_previous
    (s K : Nat) (v : Nat → Nat) (time : 1≤s)
    (canonical : Canonical (orbit 196 s) v K) :
    ∃ (w : Nat → Nat) (J : Nat),
      Canonical (orbit 196 (s-1)) w J ∧ SameIncomingDigits w v J K := by
  obtain ⟨w,J,before⟩ := canonical_exists (orbit 196 (s-1))
    (orbit_positive 196 (by decide) (s-1))
  have stepEquation : step (orbit 196 (s-1))=orbit 196 s := by
    calc
      step (orbit 196 (s-1))=orbit 196 (s-1+1) := rfl
      _=orbit 196 s := by rw [show s-1+1=s by omega]
  exact ⟨w,J,before,canonical_step_digits
    (orbit 196 (s-1)) (orbit 196 s) J K w v before canonical stepEquation⟩

theorem actual_ten_nine_three_high_fourth_image
    (s K : Nat) (v : Nat → Nat) (time : 3≤s)
    (canonical : Canonical (orbit 196 s) v K) (room : 4≤K)
    (head : columnSum v K 0=10) (second : columnSum v K 1=9)
    (third : columnSum v K 2=3) (fourthLow : 6≤columnSum v K 3) :
    ∃ (o : Nat → Nat) (J : Nat),
      Canonical (orbit 196 (s-1)) o J ∧ SameIncomingDigits o v J K ∧
      J+1=K ∧ carry (columnSum o J) J=1 ∧
      columnSum o J 0=9 ∧ carry (columnSum o J) 1=0 ∧
      carry (columnSum o J) (J-1)=1 ∧
      extended (columnSum o J) J (J-1)=0 ∧
      columnSum o J 1=9 ∧ carry (columnSum o J) 2=0 ∧
      carry (columnSum o J) (J-2)=1 ∧
      extended (columnSum o J) J (J-2)=0 ∧
      columnSum o J 2=13 ∧ carry (columnSum o J) 3=1 ∧
      extended (columnSum o J) J (J-3)=
        3+carry (columnSum o J) (J-3) ∧
      columnSum v K 3≤13 := by
  let V := columnSum v K
  have vAd : Admissible K V :=
    NormalizationBridge.canonical_admissible _ _ _ canonical
  have moreRoom : 5≤K := by
    by_cases narrow : K=4
    · have symmetry := vAd.2.2.2.1 1 (by omega)
      rw [show K-1-1=2 by omega] at symmetry
      omega
    · omega
  obtain ⟨o,J,oCanonical,oEdge⟩ :=
    actual_canonical_previous s K v (by omega) canonical
  have oAd : Admissible J (columnSum o J) :=
    NormalizationBridge.canonical_admissible _ _ _ oCanonical
  have nonzero : carry (columnSum o J) J≠0 := by
    intro flat
    have sameWidth : J=K := by
      simpa only [nextWidth,flat,if_true] using oEdge.width
    rw [sameWidth] at oCanonical oEdge flat
    let T := columnSum o K
    have tAd : Admissible K T :=
      NormalizationBridge.canonical_admissible _ _ _ oCanonical
    have zero := actual_flat_cell T K 0 10 tAd (by omega) flat
      ((oEdge.columns 0 (by omega)).trans head)
    have one := actual_flat_cell T K 1 9 tAd (by omega) flat
      ((oEdge.columns 1 (by omega)).trans second)
    have two := actual_flat_cell T K 2 3 tAd (by omega) flat
      ((oEdge.columns 2 (by omega)).trans third)
    have three := actual_flat_cell T K 3 (V 3) tAd (by omega) flat
      (oEdge.columns 3 (by omega))
    have initial : carry T 0=0 := rfl
    rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,e0⟩
    rcases one with ⟨a1,_l1b,_h1b,_l2,h2,o1,r1,e1⟩
    rcases two with ⟨a2,_l2b,_h2b,_l3,h3,o2,r2,e2⟩
    rcases three with ⟨a3,_l3b,_h3b,_l4,h4,o3,r3,e3⟩
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 e0
    have tHead : T 0=5 ∧ carry T 1=0 ∧ carry T (K-1)=0 := by omega
    have tSecond : T 1=4 ∧ carry T 2=0 ∧ carry T (K-2)=1 := by omega
    have tThird : T 2=11 ∧ carry T 3=1 ∧ carry T (K-3)=1 := by omega
    have tFourth : 12≤T 3 := by omega
    obtain ⟨a,M,aCanonical,aEdge⟩ :=
      actual_canonical_previous (s-1) K o (by omega) oCanonical
    have aClock : (s-1)-1=s-2 := by omega
    rw [aClock] at aCanonical
    have aAdM : Admissible M (columnSum a M) :=
      NormalizationBridge.canonical_admissible _ _ _ aCanonical
    have aFlat : carry (columnSum a M) M=0 := by
      by_cases flatA : carry (columnSum a M) M=0
      · exact flatA
      · let A := columnSum a M
        have bounded := aEdge.carry_bounds M (Nat.le_refl _)
        have grow : carry A M=1 := by omega
        have width : M+1=K := by
          simpa only [nextWidth,flatA,if_false] using aEdge.width
        have zero := actual_grow_cell A M 0 5 aAdM (by omega) grow
          ((aEdge.columns 0 (by omega)).trans tHead.1)
        have one := actual_grow_cell A M 1 4 aAdM (by omega) grow
          ((aEdge.columns 1 (by omega)).trans tSecond.1)
        have two := actual_grow_cell A M 2 11 aAdM (by omega) grow
          ((aEdge.columns 2 (by omega)).trans tThird.1)
        have three := actual_grow_cell A M 3 (T 3) aAdM (by omega) grow
          (aEdge.columns 3 (by omega))
        have initial : carry A 0=0 := rfl
        have terminal : extended A M M=1 := by
          simp only [extended,Nat.lt_irrefl,if_false,grow]
        rcases zero with ⟨aa0,_al0,_ah0,_al1,ah1,ao0,ar0,ad0,ae0⟩
        rcases one with ⟨aa1,_al1b,_ah1b,_al2,ah2,ao1,ar1,ad1,ae1⟩
        rcases two with ⟨aa2,_al2b,_ah2b,_al3,ah3,ao2,ar2,ad2,ae2⟩
        rcases three with ⟨_aa3,_al3b,_ah3b,_al4,_ah4,_ao3,_ar3,_ad3,ae3⟩
        simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at ao0 ar0 ad0 ae0
        have first : A 0=14 ∧ carry A 1=1 ∧
            extended A M (M-1)=4+carry A (M-1) := by omega
        have secondPorts : A 1=9 ∧ carry A 2=1 ∧ carry A (M-1)=0 ∧
            carry A (M-2)=0 ∧ extended A M (M-2)=9 := by omega
        have thirdState : A 2=1 ∧ carry A 3=0 ∧
            extended A M (M-3)=1+carry A (M-3) := by omega
        omega
    have aWidth : M=K := by
      simpa only [nextWidth,aFlat,if_true] using aEdge.width
    rw [aWidth] at aCanonical aEdge aFlat
    let A := columnSum a K
    have aAd : Admissible K A :=
      NormalizationBridge.canonical_admissible _ _ _ aCanonical
    have zero := actual_flat_cell A K 0 5 aAd (by omega) aFlat
      ((aEdge.columns 0 (by omega)).trans tHead.1)
    have one := actual_flat_cell A K 1 4 aAd (by omega) aFlat
      ((aEdge.columns 1 (by omega)).trans tSecond.1)
    have two := actual_flat_cell A K 2 11 aAd (by omega) aFlat
      ((aEdge.columns 2 (by omega)).trans tThird.1)
    have initial : carry A 0=0 := rfl
    rcases zero with ⟨aa0,_al0,_ah0,_al1,ah1,ao0,ar0,ae0⟩
    rcases one with ⟨aa1,_al1b,_ah1b,_al2,ah2,ao1,ar1,ae1⟩
    rcases two with ⟨aa2,_al2b,_ah2b,_al3,ah3,ao2,ar2,ae2⟩
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at ao0 ar0 ae0
    have aHead : A 0=2 ∧ carry A 1=0 ∧ carry A (K-1)=1 := by omega
    have aSecond : A 1=12 ∧ carry A 2=1 ∧ carry A (K-2)=0 := by omega
    have aThird : A 2=5 ∧ carry A 3=0 ∧ carry A (K-3)=0 := by omega
    obtain ⟨b,L,bCanonical,bEdge⟩ :=
      actual_canonical_previous (s-2) K a (by omega) aCanonical
    have bClock : (s-2)-1=s-3 := by omega
    rw [bClock] at bCanonical
    have bAdL : Admissible L (columnSum b L) :=
      NormalizationBridge.canonical_admissible _ _ _ bCanonical
    have bFlat : carry (columnSum b L) L=0 := by
      by_cases flatB : carry (columnSum b L) L=0
      · exact flatB
      · let B := columnSum b L
        have bounded := bEdge.carry_bounds L (Nat.le_refl _)
        have grow : carry B L=1 := by omega
        have width : L+1=K := by
          simpa only [nextWidth,flatB,if_false] using bEdge.width
        have zero := actual_grow_cell B L 0 2 bAdL (by omega) grow
          ((bEdge.columns 0 (by omega)).trans aHead.1)
        have one := actual_grow_cell B L 1 12 bAdL (by omega) grow
          ((bEdge.columns 1 (by omega)).trans aSecond.1)
        have initial : carry B 0=0 := rfl
        have terminal : extended B L L=1 := by
          simp only [extended,Nat.lt_irrefl,if_false,grow]
        rcases zero with ⟨ba0,_bl0,_bh0,_bl1,bh1,bo0,br0,bd0,be0⟩
        rcases one with ⟨_ba1,_bl1b,_bh1b,_bl2,_bh2,_bo1,_br1,_bd1,be1⟩
        simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at bo0 br0 bd0 be0
        have first : B 0=11 ∧ extended B L (L-1)=1+carry B (L-1) := by omega
        omega
    have bWidth : L=K := by
      simpa only [nextWidth,bFlat,if_true] using bEdge.width
    rw [bWidth] at bCanonical bEdge bFlat
    let B := columnSum b K
    have bAd : Admissible K B :=
      NormalizationBridge.canonical_admissible _ _ _ bCanonical
    have zero := actual_flat_cell B K 0 2 bAd (by omega) bFlat
      ((bEdge.columns 0 (by omega)).trans aHead.1)
    have one := actual_flat_cell B K 1 12 bAd (by omega) bFlat
      ((bEdge.columns 1 (by omega)).trans aSecond.1)
    have two := actual_flat_cell B K 2 5 bAd (by omega) bFlat
      ((bEdge.columns 2 (by omega)).trans aThird.1)
    have initial : carry B 0=0 := rfl
    rcases zero with ⟨ba0,_bl0,_bh0,_bl1,bh1,bo0,br0,be0⟩
    rcases one with ⟨ba1,_bl1b,_bh1b,_bl2,bh2,bo1,br1,be1⟩
    rcases two with ⟨ba2,_bl2b,_bh2b,_bl3,bh3,bo2,br2,be2⟩
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at bo0 br0 be0
    have bHead : B 0=1 ∧ carry B 1=0 ∧ carry B (K-1)=0 := by omega
    have bSecond : B 1=6 ∧ carry B 2=0 ∧ carry B (K-2)=0 := by omega
    have bThird : B 2=2 := by omega
    have cap :=
      ((P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
        (s-3) b K bCanonical bHead.1).2.2.2 (by change 0<B 1; omega)).1
    change B 1≤B 2+2 at cap
    omega
  have bounded := oEdge.carry_bounds J (Nat.le_refl _)
  have grow : carry (columnSum o J) J=1 := by omega
  have width : J+1=K := by
    simpa only [nextWidth,nonzero,if_false] using oEdge.width
  let O := columnSum o J
  have zero := actual_grow_cell O J 0 10 oAd (by omega) grow
    ((oEdge.columns 0 (by omega)).trans head)
  have one := actual_grow_cell O J 1 9 oAd (by omega) grow
    ((oEdge.columns 1 (by omega)).trans second)
  have two := actual_grow_cell O J 2 3 oAd (by omega) grow
    ((oEdge.columns 2 (by omega)).trans third)
  have three := actual_grow_cell O J 3 (V 3) oAd (by omega) grow
    (oEdge.columns 3 (by omega))
  have initial : carry O 0=0 := rfl
  have terminal : extended O J J=1 := by
    simp only [extended,Nat.lt_irrefl,if_false,grow]
  rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,d0,e0⟩
  rcases one with ⟨a1,_l1b,_h1b,_l2,h2,o1,r1,d1,e1⟩
  rcases two with ⟨a2,_l2b,_h2b,_l3,h3,o2,r2,d2,e2⟩
  rcases three with ⟨_a3,_l3b,_h3b,_l4,_h4,_o3,_r3,_d3,e3⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 d0 e0
  have first : O 0=9 ∧ carry O 1=0 ∧ carry O (J-1)=1 ∧
      extended O J (J-1)=0 := by omega
  have secondPorts : O 1=9 ∧ carry O 2=0 ∧ carry O (J-2)=1 ∧
      extended O J (J-2)=0 := by omega
  have thirdState : O 2=13 ∧ carry O 3=1 ∧
      extended O J (J-3)=3+carry O (J-3) := by omega
  have fourthBound : V 3≤13 := by omega
  exact ⟨o,J,oCanonical,oEdge,width,grow,first.1,first.2.1,first.2.2.1,
    first.2.2.2,secondPorts.1,secondPorts.2.1,secondPorts.2.2.1,secondPorts.2.2.2,
    thirdState.1,thirdState.2.1,thirdState.2.2,fourthBound⟩

def SixteenTenSixteenIncomingAt
    (s K : Nat) (v : Nat → Nat) (epsilon sigma : Nat) : Prop :=
  ∃ (d e f g h o : Nat → Nat) (M J : Nat),
    Canonical (orbit 196 (s-1)) d K ∧
    SameIncomingDigits d v K K ∧
    carry (columnSum d K) K=0 ∧
    columnSum d K 0=8 ∧
    columnSum d K 1=5 ∧
    columnSum d K 2=8 ∧
    carry (columnSum d K) 3=0 ∧
    carry (columnSum d K) (K-3)=0 ∧
    2*columnSum d K 3+carry (columnSum d K) (K-4)=2+5*epsilon+9*sigma ∧
    Canonical (orbit 196 (s-2)) e K ∧
    SameIncomingDigits e d K K ∧
    carry (columnSum e K) K=0 ∧
    columnSum e K 0=4 ∧
    columnSum e K 1=2 ∧
    columnSum e K 2=14 ∧
    carry (columnSum e K) 3=1 ∧
    carry (columnSum e K) (K-3)=0 ∧
    columnSum d K 3=2*columnSum e K 3+1+carry (columnSum e K) (K-4) ∧
    Canonical (orbit 196 (s-3)) f K ∧
    SameIncomingDigits f e K K ∧
    carry (columnSum f K) K=0 ∧
    columnSum f K 0=2 ∧
    columnSum f K 1=1 ∧
    columnSum f K 2=7 ∧
    carry (columnSum f K) 3=0 ∧
    carry (columnSum f K) (K-3)=0 ∧
    columnSum f K 3=sigma ∧
    Canonical (orbit 196 (s-4)) g K ∧
    SameIncomingDigits g f K K ∧
    carry (columnSum g K) K=0 ∧
    columnSum g K 0=1 ∧
    columnSum g K 1=0 ∧
    columnSum g K 2=13 ∧
    carry (columnSum g K) 3=1 ∧
    carry (columnSum g K) (K-3)=1 ∧
    columnSum g K 3=9+sigma ∧
    carry (columnSum g K) 4=1 ∧
    carry (columnSum g K) (K-4)+sigma=1 ∧
    Canonical (orbit 196 (s-5)) h M ∧
    SameIncomingDigits h g M K ∧
    M+1=K ∧
    carry (columnSum h M) M=1 ∧
    columnSum h M 0=10 ∧
    columnSum h M 1=9 ∧
    carry (columnSum h M) 2=1 ∧
    carry (columnSum h M) (M-2)=0 ∧
    columnSum h M 2=3 ∧
    carry (columnSum h M) 3=0 ∧
    columnSum h M 3=6+sigma ∧
    carry (columnSum h M) 4=0 ∧
    carry (columnSum h M) (M-3)=0 ∧
    Canonical (orbit 196 (s-6)) o J ∧
    SameIncomingDigits o h J M ∧
    J+1=M ∧
    4≤J ∧
    carry (columnSum o J) J=1 ∧
    columnSum o J 0=9 ∧
    carry (columnSum o J) 1=0 ∧
    carry (columnSum o J) (J-1)=1 ∧
    extended (columnSum o J) J (J-1)=0 ∧
    columnSum o J 1=9 ∧
    carry (columnSum o J) 2=0 ∧
    carry (columnSum o J) (J-2)=1 ∧
    extended (columnSum o J) J (J-2)=0 ∧
    columnSum o J 2=13 ∧
    carry (columnSum o J) 3=1 ∧
    extended (columnSum o J) J (J-3)=3+carry (columnSum o J) (J-3) ∧
    columnSum o J 3=2+sigma+9*carry (columnSum o J) (J-3) ∧
    carry (columnSum o J) 4=carry (columnSum o J) (J-3)

theorem actual_sixteen_ten_sixteen_incoming
    (s K : Nat) (v : Nat → Nat) (time : 8≤s)
    (canonical : Canonical (orbit 196 s) v K) (room : 4≤K)
    (head : columnSum v K 0=16) (second : columnSum v K 1=10)
    (third : columnSum v K 2=16) (epsilon sigma : Nat)
    (epsilonBound : epsilon≤1) (sigmaBound : sigma≤1)
    (fourth : columnSum v K 3=2+5*epsilon+9*sigma) :
    SixteenTenSixteenIncomingAt s K v epsilon sigma := by
  let C := columnSum v K
  change C 3=2+5*epsilon+9*sigma at fourth
  have cAd : Admissible K C :=
    NormalizationBridge.canonical_admissible _ _ _ canonical
  have moreRoom : 5≤K := by
    by_cases small : K=4
    · have symmetry := cAd.2.2.2.1 1 (by omega)
      rw [show K-1-1=2 by omega] at symmetry
      change C 1=C 2 at symmetry
      change C 1=10 at second
      change C 2=16 at third
      omega
    · omega
  obtain ⟨d,dCanonical,dEdge,dFlat,dHead,dOrdOne,dRefOne,dOrdTwo,dSecond⟩ :=
    actual_even_half_predecessor s K 8 10 v (by omega) canonical
      (by omega) head second (Or.inr (Or.inr rfl)) (by intro impossible; omega)
  let D := columnSum d K
  have dAd : Admissible K D :=
    NormalizationBridge.canonical_admissible _ _ _ dCanonical
  have dBitTwo := dEdge.carry_bounds (K-2) (by omega)
  have dState : D 1=5 ∧ carry D (K-2)=0 := by omega
  have dTwo := actual_flat_cell D K 2 16 dAd (by omega) dFlat
    ((dEdge.columns 2 (by omega)).trans third)
  have dThree := actual_flat_cell D K 3 (C 3) dAd (by omega) dFlat
    (dEdge.columns 3 (by omega))
  rcases dTwo with ⟨dA2,_dL2,_dH2,_dL3,dH3,dO2,dR2,dE2⟩
  rcases dThree with ⟨dA3,_dL3b,_dH3b,_dL4,dH4,dO3,dR3,dE3⟩
  change carry D 2=0 at dOrdTwo
  have dThird : D 2=8 ∧ carry D 3=0 ∧ carry D (K-3)=0 := by omega
  have dFourth : D 3≤8 ∧
      2*D 3+carry D (K-4)=2+5*epsilon+9*sigma := by omega
  obtain ⟨e,eCanonical,eEdge,eFlat,eHead,eOrdOne,eRefOne,eOrdTwo,eSecond⟩ :=
    actual_even_half_predecessor (s-1) K 4 5 d (by omega)
      dCanonical (by omega) dHead dState.1 (Or.inl rfl)
      (by intro _; decide)
  have eClock : (s-1)-1=s-2 := by omega
  rw [eClock] at eCanonical
  let E := columnSum e K
  have eAd : Admissible K E :=
    NormalizationBridge.canonical_admissible _ _ _ eCanonical
  have eBitTwo := eEdge.carry_bounds (K-2) (by omega)
  have eState : E 1=2 ∧ carry E (K-2)=1 := by omega
  have eTwo := actual_flat_cell E K 2 8 eAd (by omega) eFlat
    ((eEdge.columns 2 (by omega)).trans dThird.1)
  have eThree := actual_flat_cell E K 3 (D 3) eAd (by omega) eFlat
    (eEdge.columns 3 (by omega))
  rcases eTwo with ⟨eA2,_eL2,_eH2,_eL3,eH3,eO2,eR2,eE2⟩
  rcases eThree with ⟨eA3,_eL3b,_eH3b,_eL4,eH4,eO3,eR3,eE3⟩
  change carry E 2=0 at eOrdTwo
  have eThird : E 2=14 ∧ carry E 3=1 ∧ carry E (K-3)=0 := by omega
  have eFourth : E 3≤3 ∧
      D 3=2*E 3+1+carry E (K-4) := by omega

  obtain ⟨f,J,fCanonical,fEdge⟩ :=
    actual_canonical_previous (s-2) K e (by omega) eCanonical
  have fClock : (s-2)-1=s-3 := by omega
  rw [fClock] at fCanonical
  have fAdJ : Admissible J (columnSum f J) :=
    NormalizationBridge.canonical_admissible _ _ _ fCanonical
  have fFlat : carry (columnSum f J) J=0 := by
    by_cases flat : carry (columnSum f J) J=0
    · exact flat
    · let q := columnSum f J
      have bounded := fEdge.carry_bounds J (Nat.le_refl _)
      have grow : carry q J=1 := by omega
      have width : J+1=K := by
        simpa only [nextWidth,flat,if_false] using fEdge.width
      have zero := actual_grow_cell q J 0 4 fAdJ (by omega) grow
        ((fEdge.columns 0 (by omega)).trans eHead)
      have one := actual_grow_cell q J 1 2 fAdJ (by omega) grow
        ((fEdge.columns 1 (by omega)).trans eState.1)
      have initial : carry q 0=0 := rfl
      have terminal : extended q J J=1 := by
        simp only [extended,Nat.lt_irrefl,if_false,grow]
      rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,d0,e0⟩
      rcases one with ⟨_a1,_l1b,_h1b,_l2,_h2,_o1,_r1,_d1,e1⟩
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 d0 e0
      have first : q 0=13 ∧ extended q J (J-1)=3+carry q (J-1) := by omega
      omega
  have fWidth : J=K := by
    simpa only [nextWidth,fFlat,if_true] using fEdge.width
  rw [fWidth] at fCanonical fEdge fFlat
  let F := columnSum f K
  have fAd : Admissible K F :=
    NormalizationBridge.canonical_admissible _ _ _ fCanonical
  have fZero := actual_flat_cell F K 0 4 fAd (by omega) fFlat
    ((fEdge.columns 0 (by omega)).trans eHead)
  have fOne := actual_flat_cell F K 1 2 fAd (by omega) fFlat
    ((fEdge.columns 1 (by omega)).trans eState.1)
  have fTwo := actual_flat_cell F K 2 14 fAd (by omega) fFlat
    ((fEdge.columns 2 (by omega)).trans eThird.1)
  have fThree := actual_flat_cell F K 3 (E 3) fAd (by omega) fFlat
    (fEdge.columns 3 (by omega))
  have fInitial : carry F 0=0 := rfl
  rcases fZero with ⟨fA0,_fL0,_fH0,_fL1,fH1,fO0,fR0,fE0⟩
  rcases fOne with ⟨fA1,_fL1b,_fH1b,_fL2,fH2,fO1,fR1,fE1⟩
  rcases fTwo with ⟨fA2,_fL2b,_fH2b,_fL3,fH3,fO2,fR2,fE2⟩
  rcases fThree with ⟨fA3,_fL3b,_fH3b,_fL4,fH4,fO3,fR3,fE3⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,fInitial] at fO0 fR0 fE0
  have fFirst : F 0=2 ∧ carry F 1=0 ∧ carry F (K-1)=0 := by omega
  have fSecond : F 1=1 ∧ carry F 2=0 ∧ carry F (K-2)=0 := by omega
  have fThird : F 2=7 ∧ carry F 3=0 ∧ carry F (K-3)=0 := by omega
  have fFourth : F 3=sigma := by
    by_cases epsilonZero : epsilon=0 <;>
      by_cases sigmaZero : sigma=0 <;> omega

  obtain ⟨g,L,gCanonical,gEdge⟩ :=
    actual_canonical_previous (s-3) K f (by omega) fCanonical
  have gClock : (s-3)-1=s-4 := by omega
  rw [gClock] at gCanonical
  have gAdL : Admissible L (columnSum g L) :=
    NormalizationBridge.canonical_admissible _ _ _ gCanonical
  have gFlat : carry (columnSum g L) L=0 := by
    by_cases flat : carry (columnSum g L) L=0
    · exact flat
    · let q := columnSum g L
      have bounded := gEdge.carry_bounds L (Nat.le_refl _)
      have grow : carry q L=1 := by omega
      have width : L+1=K := by
        simpa only [nextWidth,flat,if_false] using gEdge.width
      have zero := actual_grow_cell q L 0 2 gAdL (by omega) grow
        ((gEdge.columns 0 (by omega)).trans fFirst.1)
      have one := actual_grow_cell q L 1 1 gAdL (by omega) grow
        ((gEdge.columns 1 (by omega)).trans fSecond.1)
      have two := actual_grow_cell q L 2 7 gAdL (by omega) grow
        ((gEdge.columns 2 (by omega)).trans fThird.1)
      have initial : carry q 0=0 := rfl
      have terminal : extended q L L=1 := by
        simp only [extended,Nat.lt_irrefl,if_false,grow]
      rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,d0,e0⟩
      rcases one with ⟨a1,_l1b,_h1b,_l2,h2,o1,r1,d1,e1⟩
      rcases two with ⟨_a2,_l2b,_h2b,_l3,_h3,_o2,_r2,_d2,e2⟩
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 d0 e0
      have first : q 0=11 ∧ carry q 1=1 ∧
          extended q L (L-1)=1+carry q (L-1) := by omega
      have secondState : q 1=9 ∧ carry q 2=1 ∧
          carry q (L-1)=0 ∧ carry q (L-2)=0 ∧
          extended q L (L-2)=9 := by omega
      omega
  have gWidth : L=K := by
    simpa only [nextWidth,gFlat,if_true] using gEdge.width
  rw [gWidth] at gCanonical gEdge gFlat
  let G := columnSum g K
  have gAd : Admissible K G :=
    NormalizationBridge.canonical_admissible _ _ _ gCanonical
  have gZero := actual_flat_cell G K 0 2 gAd (by omega) gFlat
    ((gEdge.columns 0 (by omega)).trans fFirst.1)
  have gOne := actual_flat_cell G K 1 1 gAd (by omega) gFlat
    ((gEdge.columns 1 (by omega)).trans fSecond.1)
  have gTwo := actual_flat_cell G K 2 7 gAd (by omega) gFlat
    ((gEdge.columns 2 (by omega)).trans fThird.1)
  have gThree := actual_flat_cell G K 3 (F 3) gAd (by omega) gFlat
    (gEdge.columns 3 (by omega))
  have gInitial : carry G 0=0 := rfl
  rcases gZero with ⟨gA0,_gL0,_gH0,_gL1,gH1,gO0,gR0,gE0⟩
  rcases gOne with ⟨gA1,_gL1b,_gH1b,_gL2,gH2,gO1,gR1,gE1⟩
  rcases gTwo with ⟨gA2,_gL2b,_gH2b,_gL3,gH3,gO2,gR2,gE2⟩
  rcases gThree with ⟨gA3,_gL3b,_gH3b,_gL4,gH4,gO3,gR3,gE3⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,gInitial] at gO0 gR0 gE0
  have gFirst : G 0=1 ∧ carry G 1=0 ∧ carry G (K-1)=0 := by omega
  have gSecond : G 1=0 ∧ carry G 2=0 ∧ carry G (K-2)=1 := by omega
  have gThird : G 2=13 ∧ carry G 3=1 ∧ carry G (K-3)=1 := by omega
  have gFourth : G 3=9+sigma ∧ carry G 4=1 ∧
      carry G (K-4)+sigma=1 := by omega

  obtain ⟨h,M,hCanonical,hEdge⟩ :=
    actual_canonical_previous (s-4) K g (by omega) gCanonical
  have hClock : (s-4)-1=s-5 := by omega
  rw [hClock] at hCanonical
  have hAd : Admissible M (columnSum h M) :=
    NormalizationBridge.canonical_admissible _ _ _ hCanonical
  let H := columnSum h M
  have hPositive : 0<H 0 := hAd.2.1
  have hNonzero : carry H M≠0 := by
    intro flat
    have width : M=K := by
      simpa only [nextWidth,flat,if_true] using hEdge.width
    have zero := actual_flat_cell H M 0 1 hAd (by omega) flat
      ((hEdge.columns 0 (by omega)).trans gFirst.1)
    have initial : carry H 0=0 := rfl
    rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,e0⟩
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 e0
    omega
  have hBound := hEdge.carry_bounds M (Nat.le_refl _)
  have hGrow : carry H M=1 := by omega
  have hWidth : M+1=K := by
    simpa only [nextWidth,hNonzero,if_false] using hEdge.width
  have zero := actual_grow_cell H M 0 1 hAd (by omega) hGrow
    ((hEdge.columns 0 (by omega)).trans gFirst.1)
  have one := actual_grow_cell H M 1 0 hAd (by omega) hGrow
    ((hEdge.columns 1 (by omega)).trans gSecond.1)
  have two := actual_grow_cell H M 2 13 hAd (by omega) hGrow
    ((hEdge.columns 2 (by omega)).trans gThird.1)
  have three := actual_grow_cell H M 3 (G 3) hAd (by omega) hGrow
    (hEdge.columns 3 (by omega))
  have initial : carry H 0=0 := rfl
  have terminal : extended H M M=1 := by
    simp only [extended,Nat.lt_irrefl,if_false,hGrow]
  rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,d0,e0⟩
  rcases one with ⟨a1,_l1b,_h1b,_l2,h2,o1,r1,d1,e1⟩
  rcases two with ⟨a2,_l2b,_h2b,_l3,h3,o2,r2,d2,e2⟩
  rcases three with ⟨a3,_l3b,_h3b,_l4,h4,o3,r3,d3,e3⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 d0 e0
  have first : H 0=10 ∧ carry H 1=1 ∧
      extended H M (M-1)=carry H (M-1) := by omega
  have secondState : H 1=9 ∧ carry H 2=1 ∧
      carry H (M-1)=0 ∧ carry H (M-2)=0 ∧
      extended H M (M-2)=9 := by omega
  have thirdState : H 2=3 ∧ carry H 3=0 ∧
      extended H M (M-3)=3+carry H (M-3) := by omega
  have hFourth :
      H 3=6+sigma+9*carry H (M-3) ∧ carry H 4=carry H (M-3) := by omega
  obtain ⟨o,I,oCanonical,oEdge,oWidth,oGrow,oHead,oOrdOne,oRefOne,
    oDelayOne,oSecond,oOrdTwo,oRefTwo,oDelayTwo,oThird,oOrdThree,
    oDelayThree,hCap⟩ :=
    actual_ten_nine_three_high_fourth_image (s-5) M h (by omega)
      hCanonical (by omega) first.1 secondState.1 thirdState.1 (by omega)
  change H 3≤13 at hCap
  have hLast : H 3=6+sigma ∧ carry H 4=0 ∧ carry H (M-3)=0 := by omega
  have hRoom : 5≤M := by
    by_cases narrow : M=4
    · have symmetry := hAd.2.2.2.1 1 (by omega)
      rw [show M-1-1=2 by omega] at symmetry
      change H 1=H 2 at symmetry
      omega
    · omega
  have oClock : (s-5)-1=s-6 := by omega
  rw [oClock] at oCanonical
  have oRoom : 4≤I := by omega
  let O := columnSum o I
  have oAd : Admissible I O :=
    NormalizationBridge.canonical_admissible _ _ _ oCanonical
  have oCell := actual_grow_cell O I 3 (H 3) oAd (by omega) oGrow
    (oEdge.columns 3 (by omega))
  rcases oCell with ⟨oa3,_ol3,_oh3,_ol4,oh4,oo3,or3,_od3,oe3⟩
  have oFourth :
      O 3=2+sigma+9*carry O (I-3) ∧ carry O 4=carry O (I-3) := by omega
  exact ⟨d,e,f,g,h,o,M,I,
    dCanonical,
    dEdge,
    dFlat,
    dHead,
    dState.1,
    dThird.1,
    dThird.2.1,
    dThird.2.2,
    dFourth.2,
    eCanonical,
    eEdge,
    eFlat,
    eHead,
    eState.1,
    eThird.1,
    eThird.2.1,
    eThird.2.2,
    eFourth.2,
    fCanonical,
    fEdge,
    fFlat,
    fFirst.1,
    fSecond.1,
    fThird.1,
    fThird.2.1,
    fThird.2.2,
    fFourth,
    gCanonical,
    gEdge,
    gFlat,
    gFirst.1,
    gSecond.1,
    gThird.1,
    gThird.2.1,
    gThird.2.2,
    gFourth.1,
    gFourth.2.1,
    gFourth.2.2,
    hCanonical,
    hEdge,
    hWidth,
    hGrow,
    first.1,
    secondState.1,
    secondState.2.1,
    secondState.2.2.2.1,
    thirdState.1,
    thirdState.2.1,
    hLast.1,
    hLast.2.1,
    hLast.2.2,
    oCanonical,
    oEdge,
    oWidth,
    oRoom,
    oGrow,
    oHead,
    oOrdOne,
    oRefOne,
    oDelayOne,
    oSecond,
    oOrdTwo,
    oRefTwo,
    oDelayTwo,
    oThird,
    oOrdThree,
    oDelayThree,
    oFourth.1,
    oFourth.2⟩

def SixteenSeventeenNineIncomingAt (s : Nat) : Prop :=
  SixteenSeventeenNineAt s ∧
  (let K := ActualWidth s
  ∃ (v w x : Nat → Nat) (J : Nat),
    Canonical (orbit 196 s) v K ∧
    (∀ j, j<K → columnSum v K j=ActualColumns s j) ∧
    Canonical (orbit 196 (s-1)) w K ∧ SameIncomingDigits w v K K ∧
    carry (columnSum w K) K=0 ∧
    columnSum w K 0=7 ∧ columnSum w K 1=8 ∧
    Canonical (orbit 196 (s-2)) x J ∧ SameIncomingDigits x w J K ∧
    SevenImageModes J K x w ∧ J+1=K ∧
    carry (columnSum x J) J=1 ∧
    columnSum x J 0=16 ∧ columnSum x J 1=10 ∧
    5≤K ∧ 4≤J ∧
    columnSum w K 2=8 ∧ carry (columnSum w K) 3=0 ∧
    carry (columnSum w K) (K-3)=1 ∧
    carry (columnSum w K) (K-4)=1 ∧
    ((columnSum w K 3=9 ∧ carry (columnSum w K) 4=0) ∨
     (columnSum w K 3=14 ∧ carry (columnSum w K) 4=1)) ∧
    columnSum x J 2=16 ∧ carry (columnSum x J) 3=1 ∧
    carry (columnSum x J) (J-2)=1 ∧
    columnSum x J 3=2+5*carry (columnSum w K) 4+
      9*carry (columnSum x J) (J-3) ∧
    carry (columnSum x J) 4=carry (columnSum x J) (J-3) ∧
    SixteenTenSixteenIncomingAt (s-2) J x
      (carry (columnSum w K) 4) (carry (columnSum x J) (J-3)))

theorem same_sixteen_seventeen_nine_incoming
    (s : Nat) (time : 10≤s) (held : SixteenSeventeenNineAt s) :
    SixteenSeventeenNineIncomingAt s := by
  have original := held
  dsimp only [SixteenSeventeenNineAt] at held
  obtain ⟨v,w,x,J,canonical,columns,wCanonical,wEdge,wFlat,wHead,wSecond,
    xCanonical,xEdge,xModes,xWidth,xGrow,xHead,xSecond,aRoom,cRoom,
    wThird,wOrdThree,wRefThree,wRefFour,wFourth,cThird,cOrdThree,
    cRefTwo,cFourth,cOrdFour⟩ := held
  let K := ActualWidth s
  have epsilonBound := wEdge.carry_bounds 4 (by omega)
  have sigmaBound := xEdge.carry_bounds (J-3) (by omega)
  have chain := actual_sixteen_ten_sixteen_incoming (s-2) J x (by omega)
    xCanonical cRoom xHead xSecond cThird
    (carry (columnSum w K) 4) (carry (columnSum x J) (J-3))
    epsilonBound sigmaBound cFourth
  exact ⟨original,v,w,x,J,canonical,columns,wCanonical,wEdge,wFlat,wHead,wSecond,
    xCanonical,xEdge,xModes,xWidth,xGrow,xHead,xSecond,aRoom,cRoom,
    wThird,wOrdThree,wRefThree,wRefFour,wFourth,cThird,cOrdThree,
    cRefTwo,cFourth,cOrdFour,chain⟩


def TwoSevenSevenTenIncomingAt (r : Nat) : Prop :=
  TwoSevenSevenSixteenAt r ∧
  (carry (ActualColumns (r-1)) (ActualWidth (r-1)-2)=1 →
    ActualColumns (r-3) 1=16 ∧ SixteenSeventeenNineIncomingAt (r-3))

theorem same_two_seven_seven_ten_incoming
    (r : Nat) (time : 13≤r) (held : TwoSevenSevenSixteenAt r) :
    TwoSevenSevenTenIncomingAt r := by
  refine ⟨held,?_⟩
  intro one
  obtain ⟨second,profile⟩ := held.2 one
  exact ⟨second,same_sixteen_seventeen_nine_incoming (r-3) (by omega) profile⟩

def EightZeroFourTenIncomingPortsAt (u : Nat) : Prop :=
  EightZeroFourSixteenPortsAt u ∧
  (ActualColumns (u-16) 1=14 → TwoSevenSevenTenIncomingAt (u-17))

def FourteenEightZeroFourTenIncomingAt (u : Nat) : Prop :=
  FourteenEightZeroFourSixteenAt u ∧
  (ActualColumns (u-2) 1=1 → GrowingFifteenPreviousAt u →
    carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0 →
    EightZeroFourTenIncomingPortsAt u)

theorem same_growing_fourteen_eight_zero_four_ten_incoming
    (u : Nat) (time : 30≤u) (held : FourteenEightZeroFourSixteenAt u) :
    FourteenEightZeroFourTenIncomingAt u := by
  refine ⟨held,?_⟩
  intro secondOne supplied epsilonZero
  have ports := held.2 secondOne supplied epsilonZero
  refine ⟨ports,?_⟩
  intro qFourteen
  exact same_two_seven_seven_ten_incoming (u-17) (by omega) (ports.2 qFourteen)

def SuppliedEightZeroFourTenIncomingAt (t : Nat) : Prop :=
  ∀ (r count s b : Nat),
    t-6=r+4*count → count=0 → r=s+1 → b+1=s →
    FiveStepPreviousAt b s →
    FiveStepPreviousAt b s ∧ b-3=t-11 ∧
      (UGrowingFourteenAt (b-3) → FourteenEightZeroFourTenIncomingAt (b-3))

theorem same_supplied_eight_zero_four_ten_incoming
    (t : Nat) (time : 110≤t) (previous : SuppliedEightZeroFourSixteenAt t) :
    SuppliedEightZeroFourTenIncomingAt t := by
  intro r count s b clock zero origin earlier held
  have joined := previous r count s b clock zero origin earlier held
  have actualClock : b-3=t-11 := joined.2.1
  have earlierRoom : 30≤b-3 := by omega
  refine ⟨joined.1,actualClock,?_⟩
  intro growing
  exact same_growing_fourteen_eight_zero_four_ten_incoming (b-3) earlierRoom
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

theorem same_supplied_k2_1191_zero_eight_zero_four_ten_incoming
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
    ((((((((((((((((IncomingEntryProfiledRun t L 2 W d e g ∧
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
      ∧ (columnSum g W 3=0 → ActualUPreviousAt t W w g)) ∧ SuppliedFourteenFirstAt t) ∧ SuppliedFourteenTenAt t) ∧ SuppliedFourteenOneSurvivorAt t) ∧ SuppliedFourteenSevenExcludedAt t) ∧ SuppliedFourteenSixteenImageAt t) ∧ SuppliedSixteenAncestorAt t) ∧ SuppliedFifteenElevenAt t) ∧ SuppliedEightAncestorAt t) ∧ SuppliedEightZeroAt t) ∧ SuppliedEightZeroNineAt t) ∧ SuppliedEightZeroFlatFourAt t) ∧ SuppliedEightZeroFourHistoryAt t) ∧ SuppliedEightZeroFourFiveAt t) ∧ SuppliedEightZeroFourFourteenAt t) ∧ SuppliedEightZeroFourSixteenAt t) ∧ SuppliedEightZeroFourTenIncomingAt t := by
  have whole := same_supplied_k2_1191_zero_eight_zero_four_sixteen
    t L d time canonical minimal palindrome W e g flat low incoming
    growing later profile prefix1191
  exact ⟨whole,same_supplied_eight_zero_four_ten_incoming t time whole.2⟩

end Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourTenIncoming
