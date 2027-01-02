import P196.Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen
import P196.Direct196Nongrowth.ActualFourteenSevenSeventeenNineExcluded

/- SOURCE_ONLY_UNCOMPILED. The same beta1 record forces the actual14/16 route;
its grown16/10 predecessor has third16. The true9 fourth alias is retained.
No original17 hypothesis, selected witness or surviving beta0 sibling is removed. -/
namespace Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourSixteen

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

theorem actual_sixteen_ten_seven_fourth
    (s K : Nat) (v : Nat → Nat) (time : 5≤s)
    (canonical : Canonical (orbit 196 s) v K) (room : 4≤K)
    (head : columnSum v K 0=16) (second : columnSum v K 1=10)
    (third : columnSum v K 2=7) :
    columnSum v K 3≤1 ∨ columnSum v K 3=9 := by
  let C := columnSum v K
  have cAd : Admissible K C :=
    NormalizationBridge.canonical_admissible _ _ _ canonical
  have moreRoom : 5≤K := by
    by_cases small : K=4
    · have symmetry := cAd.2.2.2.1 1 (by omega)
      rw [show K-1-1=2 by omega] at symmetry
      change C 1=C 2 at symmetry
      change C 1=10 at second
      change C 2=7 at third
      omega
    · omega
  by_cases small : C 3≤1
  · exact Or.inl small
  by_cases neutral : C 3=9
  · exact Or.inr neutral
  have lower : 2≤C 3 := by omega
  obtain ⟨d,dCanonical,dEdge,dFlat,dHead,dOrdOne,dRefOne,dOrdTwo,dSecond⟩ :=
    actual_even_half_predecessor s K 8 10 v (by omega) canonical
      (by omega) head second (Or.inr (Or.inr rfl)) (by intro impossible; omega)
  let D := columnSum d K
  have dAd : Admissible K D :=
    NormalizationBridge.canonical_admissible _ _ _ dCanonical
  have dBitTwo := dEdge.carry_bounds (K-2) (by omega)
  have dState : D 1=5 ∧ carry D (K-2)=0 := by omega
  have dTwo := actual_flat_cell D K 2 7 dAd (by omega) dFlat
    ((dEdge.columns 2 (by omega)).trans third)
  have dThree := actual_flat_cell D K 3 (C 3) dAd (by omega) dFlat
    (dEdge.columns 3 (by omega))
  rcases dTwo with ⟨dA2,_dL2,_dH2,_dL3,dH3,dO2,dR2,dE2⟩
  rcases dThree with ⟨dA3,_dL3b,_dH3b,_dL4,dH4,dO3,dR3,dE3⟩
  change carry D 2=0 at dOrdTwo
  have dThird : D 2=3 ∧ carry D 3=0 ∧ carry D (K-3)=1 := by omega
  have dFourth : 11≤D 3 := by omega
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
  have eTwo := actual_flat_cell E K 2 3 eAd (by omega) eFlat
    ((eEdge.columns 2 (by omega)).trans dThird.1)
  have eThree := actual_flat_cell E K 3 (D 3) eAd (by omega) eFlat
    (eEdge.columns 3 (by omega))
  rcases eTwo with ⟨eA2,_eL2,_eH2,_eL3,eH3,eO2,eR2,eE2⟩
  rcases eThree with ⟨eA3,_eL3b,_eH3b,_eL4,eH4,eO3,eR3,eE3⟩
  change carry E 2=0 at eOrdTwo
  have eThird : E 2=11 ∧ carry E 3=1 ∧ carry E (K-3)=1 := by omega
  have eFourth : 15≤E 3 := by omega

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
  have fTwo := actual_flat_cell F K 2 11 fAd (by omega) fFlat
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
  have fThird : F 2=5 ∧ carry F 3=0 ∧ carry F (K-3)=1 := by omega
  have fFourth : 17≤F 3 := by omega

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
      have two := actual_grow_cell q L 2 5 gAdL (by omega) grow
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
  have gTwo := actual_flat_cell G K 2 5 gAd (by omega) gFlat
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
  have gThird : G 2=12 ∧ carry G 3=1 ∧ carry G (K-3)=1 := by omega
  have gFourth : G 3=18 := by omega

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
  have two := actual_grow_cell H M 2 12 hAd (by omega) hGrow
    ((hEdge.columns 2 (by omega)).trans gThird.1)
  have three := actual_grow_cell H M 3 18 hAd (by omega) hGrow
    ((hEdge.columns 3 (by omega)).trans gFourth)
  have initial : carry H 0=0 := rfl
  have terminal : extended H M M=1 := by
    simp only [extended,Nat.lt_irrefl,if_false,hGrow]
  rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,d0,e0⟩
  rcases one with ⟨a1,_l1b,_h1b,_l2,h2,o1,r1,d1,e1⟩
  rcases two with ⟨a2,_l2b,_h2b,_l3,h3,o2,r2,d2,e2⟩
  rcases three with ⟨_a3,_l3b,_h3b,_l4,_h4,_o3,_r3,_d3,e3⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 d0 e0
  have first : H 0=10 ∧ carry H 1=1 ∧
      extended H M (M-1)=carry H (M-1) := by omega
  have secondState : H 1=9 ∧ carry H 2=1 ∧
      carry H (M-1)=0 ∧ carry H (M-2)=0 ∧
      extended H M (M-2)=9 := by omega
  have thirdState : H 2=2 ∧ carry H 3=0 ∧
      extended H M (M-3)=2+carry H (M-3) := by omega
  omega

def SixteenSeventeenNineAt (s : Nat) : Prop :=
  let K := ActualWidth s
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
    carry (columnSum x J) 4=carry (columnSum x J) (J-3)

theorem same_fourteen_sixteen_seventeen_nine
    (s : Nat) (time : 7≤s) (room : 4≤ActualWidth s)
    (held : ActualFourteenSevenSixteenAt s)
    (head : ActualHead s=14) (second : ActualColumns s 1=16)
    (third : ActualColumns s 2=17) (fourth : ActualColumns s 3=9) :
    ActualFourteenSevenSixteenAt s ∧ SixteenSeventeenNineAt s := by
  have original := held
  let K := ActualWidth s
  obtain ⟨v,canonical,columns,_seven,sixteen⟩ := held
  obtain ⟨w,x,J,wCanonical,wEdge,wFlat,wHead,wSecond,
    xCanonical,xEdge,xModes,xWidth,xGrow,xHead,xSecond⟩ := sixteen second
  let A := columnSum v K
  let W := columnSum w K
  let C := columnSum x J
  have aAd : Admissible K A :=
    NormalizationBridge.canonical_admissible _ _ _ canonical
  have aHead : A 0=14 := (columns 0 canonical.1).trans head
  have aSecond : A 1=16 := (columns 1 (by omega)).trans second
  have aThird : A 2=17 := (columns 2 (by omega)).trans third
  have aFourth : A 3=9 := (columns 3 (by omega)).trans fourth
  have aRoom : 5≤K := by
    by_cases narrow : K=4
    · have symmetry := aAd.2.2.2.1 0 (by omega)
      rw [show K-1-0=3 by omega] at symmetry
      omega
    · omega
  have cRoom : 4≤J := by omega
  have wAd : Admissible K W :=
    NormalizationBridge.canonical_admissible _ _ _ wCanonical
  have cAd : Admissible J C :=
    NormalizationBridge.canonical_admissible _ _ _ xCanonical
  have wZero := actual_flat_cell W K 0 14 wAd (by omega) wFlat
    ((wEdge.columns 0 (by omega)).trans aHead)
  have wOne := actual_flat_cell W K 1 16 wAd (by omega) wFlat
    ((wEdge.columns 1 (by omega)).trans aSecond)
  have wTwo := actual_flat_cell W K 2 17 wAd (by omega) wFlat
    ((wEdge.columns 2 (by omega)).trans aThird)
  have wThree := actual_flat_cell W K 3 9 wAd (by omega) wFlat
    ((wEdge.columns 3 (by omega)).trans aFourth)
  have wInitial : carry W 0=0 := rfl
  rcases wZero with ⟨wA0,_wL0,_wH0,_wL1,wH1,wO0,wR0,wE0⟩
  rcases wOne with ⟨wA1,_wL1b,_wH1b,_wL2,wH2,wO1,wR1,wE1⟩
  rcases wTwo with ⟨wA2,_wL2b,_wH2b,_wL3,wH3,wO2,wR2,wE2⟩
  rcases wThree with ⟨wA3,_wL3b,_wH3b,wL4,wH4,wO3,wR3,wE3⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,wInitial] at wO0 wR0 wE0
  have wFirst : carry W 1=0 ∧ carry W (K-1)=0 := by omega
  have wSecondPorts : carry W 2=0 ∧ carry W (K-2)=0 := by omega
  have wThird : W 2=8 ∧ carry W 3=0 ∧ carry W (K-3)=1 := by omega
  have wFourth : carry W (K-4)=1 ∧
      ((W 3=9 ∧ carry W 4=0) ∨ (W 3=14 ∧ carry W 4=1)) := by omega
  let epsilon := carry W 4
  let rho := carry C (J-2)
  let sigma := carry C (J-3)
  have cZero := actual_grow_cell C J 0 7 cAd (by omega) xGrow
    ((xEdge.columns 0 (by omega)).trans wHead)
  have cOne := actual_grow_cell C J 1 8 cAd (by omega) xGrow
    ((xEdge.columns 1 (by omega)).trans wSecond)
  have cTwo := actual_grow_cell C J 2 8 cAd (by omega) xGrow
    ((xEdge.columns 2 (by omega)).trans wThird.1)
  have cThree := actual_grow_cell C J 3 (W 3) cAd (by omega) xGrow
    (xEdge.columns 3 (by omega))
  have cInitial : carry C 0=0 := rfl
  have cTerminal : extended C J J=1 := by
    simp only [extended,Nat.lt_irrefl,if_false,xGrow]
  rcases cZero with ⟨cA0,_cL0,_cH0,_cL1,cH1,cO0,cR0,cD0,cE0⟩
  rcases cOne with ⟨cA1,_cL1b,_cH1b,_cL2,cH2,cO1,cR1,cD1,cE1⟩
  rcases cTwo with ⟨cA2,_cL2b,_cH2b,_cL3,cH3,cO2,cR2,cD2,cE2⟩
  rcases cThree with ⟨cA3,_cL3b,_cH3b,_cL4,cH4,cO3,cR3,cD3,cE3⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,cInitial] at cO0 cR0 cD0 cE0
  change C 0=16 at xHead
  change C 1=10 at xSecond
  have cFirst : carry C 1=1 ∧ carry C (J-1)=1 ∧
      extended C J (J-1)=7 := by omega
  have cSecondPorts : carry C 2=1 ∧ extended C J (J-2)=rho := by omega
  have cThirdModes :
      (rho=0 ∧ C 2=7 ∧ carry C 3=0 ∧
        extended C J (J-3)=7+sigma) ∨
      (rho=1 ∧ C 2=16 ∧ carry C 3=1 ∧
        extended C J (J-3)=6+sigma) := by omega
  have cFourth : C 3=2+5*epsilon+9*sigma ∧ carry C 4=sigma := by
    rcases wFourth.2 with neutral | high
    · rcases cThirdModes with low | high <;> omega
    · rcases cThirdModes with low | high <;> omega
  have actualThird : rho=1 ∧ C 2=16 ∧ carry C 3=1 := by
    rcases cThirdModes with low | high
    · have cap := actual_sixteen_ten_seven_fourth (s-2) J x (by omega)
        xCanonical cRoom xHead xSecond low.2.1
      change C 3≤1 ∨ C 3=9 at cap
      rcases wFourth.2 with neutral | high <;> rcases cap with small | nine <;> omega
    · exact ⟨high.1,high.2.1,high.2.2.1⟩
  exact ⟨original,v,w,x,J,canonical,columns,wCanonical,wEdge,wFlat,
    wHead,wSecond,xCanonical,xEdge,xModes,xWidth,xGrow,xHead,xSecond,
    aRoom,cRoom,wThird.1,wThird.2.1,wThird.2.2,wFourth.1,wFourth.2,
    actualThird.2.1,actualThird.2.2,actualThird.1,cFourth.1,cFourth.2⟩

def TwoSevenSevenSixteenAt (r : Nat) : Prop :=
  TwoSevenSevenFourteenAt r ∧
  (carry (ActualColumns (r-1)) (ActualWidth (r-1)-2)=1 →
    ActualColumns (r-3) 1=16 ∧ SixteenSeventeenNineAt (r-3))

theorem same_two_seven_seven_sixteen
    (r : Nat) (time : 10≤r) (held : TwoSevenSevenFourteenAt r) :
    TwoSevenSevenSixteenAt r := by
  refine ⟨held,?_⟩
  intro one
  let A := ActualColumns (r-3)
  let K := ActualWidth (r-3)
  have data := held.2.1
  dsimp only [ElevenFiveFourteenPortsAt] at data
  have tIndex : (r-1)-1=r-2 := by omega
  have aIndex : (r-1)-2=r-3 := by omega
  rw [tIndex,aIndex] at data
  obtain ⟨_sRoom,_tWidth,aRoom,_aWidth,_tAd,_tFlat,_tMap,
    _tHead,_tOrdOne,_tRefOne,_tSecond,_tOrdTwo,_tRefTwo,
    _tThird,_tOrdThree,_tRefThree,_aAd,_aGrow,_aMap,aHead,_aOrdOne,
    epsilonBound,_deltaBound,_zetaBound,_kappaBound,_xiBound,
    aSecond,_aOrdTwo,_aDelayOne,_aDelayTwo,_aThird,_aOrdThree,
    _aDelayThree,_tFourth,_tOrdFour,_tRefFour,_aFourth,_aOrdFour,
    _aRefFour,_aDelayFour⟩ := data
  change 4≤K at aRoom
  change A 0=14 at aHead
  change carry A (K-1)≤1 at epsilonBound
  change A 1=7+9*carry A (K-1) at aSecond
  have fourth := held.2.2.1
  dsimp only [GrowingFourteenFourthAt] at fourth
  obtain ⟨_eta,_ordinary,_equation,_zero,high⟩ := fourth
  obtain ⟨_delta,_zeta,_kappa,third,fourth,_carry,_tFourth,
    _sFourth,_rFourth⟩ := high one
  change A 2=17 at third
  change A 3=9 at fourth
  have ancestry := held.2.2.2
  have actualSecond : A 1=16 := by
    by_cases seven : A 1=7
    · obtain ⟨v,canonical,columns,_oldSeven,_oldSixteen⟩ := ancestry
      have actualHead : columnSum v K 0=14 := by
        rw [columns 0 (by omega)]
        exact aHead
      have actualSecond : columnSum v K 1=7 := by
        rw [columns 1 (by omega)]
        exact seven
      have actualThird : columnSum v K 2=17 := by
        rw [columns 2 (by omega)]
        exact third
      have actualFourth : columnSum v K 3=9 := by
        rw [columns 3 (by omega)]
        exact fourth
      exact False.elim
        (actual_fourteen_seven_seventeen_nine_excluded
          (r-3) K v (by omega) canonical aRoom
          actualHead actualSecond actualThird actualFourth)
    · omega
  have profile := same_fourteen_sixteen_seventeen_nine (r-3)
    (by omega) aRoom ancestry aHead actualSecond third fourth
  exact ⟨actualSecond,profile.2⟩

def EightZeroFourSixteenPortsAt (u : Nat) : Prop :=
  EightZeroFourFourteenPortsAt u ∧
  (ActualColumns (u-16) 1=14 → TwoSevenSevenSixteenAt (u-17))

def FourteenEightZeroFourSixteenAt (u : Nat) : Prop :=
  FourteenEightZeroFourFourteenAt u ∧
  (ActualColumns (u-2) 1=1 → GrowingFifteenPreviousAt u →
    carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0 →
    EightZeroFourSixteenPortsAt u)

theorem same_growing_fifteen_eight_zero_four_sixteen
    (u : Nat) (time : 27≤u) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (supplied : GrowingFifteenPreviousAt u)
    (epsilonZero :
      carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0) :
    FourteenEightZeroFourFourteenAt u ∧ GrowingFifteenPreviousAt u ∧
      EightZeroFourSixteenPortsAt u := by
  have ports := held.2 secondOne supplied epsilonZero
  refine ⟨held,supplied,ports,?_⟩
  intro qFourteen
  exact same_two_seven_seven_sixteen (u-17) (by omega) (ports.2 qFourteen)

theorem same_growing_fourteen_eight_zero_four_sixteen
    (u : Nat) (time : 27≤u) (held : FourteenEightZeroFourFourteenAt u) :
    FourteenEightZeroFourSixteenAt u := by
  refine ⟨held,?_⟩
  intro secondOne supplied epsilonZero
  exact (same_growing_fifteen_eight_zero_four_sixteen u time held
    secondOne supplied epsilonZero).2.2

def SuppliedEightZeroFourSixteenAt (t : Nat) : Prop :=
  ∀ (r count s b : Nat),
    t-6=r+4*count → count=0 → r=s+1 → b+1=s →
    FiveStepPreviousAt b s →
    FiveStepPreviousAt b s ∧ b-3=t-11 ∧
      (UGrowingFourteenAt (b-3) → FourteenEightZeroFourSixteenAt (b-3))

theorem same_supplied_eight_zero_four_sixteen
    (t : Nat) (time : 110≤t) (previous : SuppliedEightZeroFourFourteenAt t) :
    SuppliedEightZeroFourSixteenAt t := by
  intro r count s b clock zero origin earlier held
  have joined := previous r count s b clock zero origin earlier held
  have actualClock : b-3=t-11 := joined.2.1
  have earlierRoom : 27≤b-3 := by omega
  refine ⟨joined.1,actualClock,?_⟩
  intro growing
  exact same_growing_fourteen_eight_zero_four_sixteen (b-3) earlierRoom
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

theorem same_supplied_k2_1191_zero_eight_zero_four_sixteen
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
    (((((((((((((((IncomingEntryProfiledRun t L 2 W d e g ∧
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
      ∧ (columnSum g W 3=0 → ActualUPreviousAt t W w g)) ∧ SuppliedFourteenFirstAt t) ∧ SuppliedFourteenTenAt t) ∧ SuppliedFourteenOneSurvivorAt t) ∧ SuppliedFourteenSevenExcludedAt t) ∧ SuppliedFourteenSixteenImageAt t) ∧ SuppliedSixteenAncestorAt t) ∧ SuppliedFifteenElevenAt t) ∧ SuppliedEightAncestorAt t) ∧ SuppliedEightZeroAt t) ∧ SuppliedEightZeroNineAt t) ∧ SuppliedEightZeroFlatFourAt t) ∧ SuppliedEightZeroFourHistoryAt t) ∧ SuppliedEightZeroFourFiveAt t) ∧ SuppliedEightZeroFourFourteenAt t) ∧ SuppliedEightZeroFourSixteenAt t := by
  have whole := same_supplied_k2_1191_zero_eight_zero_four_fourteen
    t L d time canonical minimal palindrome W e g flat low incoming
    growing later profile prefix1191
  exact ⟨whole,same_supplied_eight_zero_four_sixteen t time whole.2⟩

end Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourSixteen
