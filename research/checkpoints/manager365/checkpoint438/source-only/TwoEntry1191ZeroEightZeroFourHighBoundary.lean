import P196.Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourThirteenCarry

/- SOURCE_ONLY_UNCOMPILED. These actual-image boundary lemmas are for the
retained tau1 continuation. The original445985 source remains immutable.
The original17 attachment is not yet present in this partial source.
No epsilon/sigma case or whole G_K2 exclusion is asserted by this partial. -/
namespace Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHighBoundary

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.ActualFourteenSevenSixteenAncestry
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourThirteenCarry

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

theorem actual_one_zero_fourth_le_third
    (s K : Nat) (v : Nat → Nat) (time : 1≤s)
    (canonical : Canonical (orbit 196 s) v K) (room : 4≤K)
    (head : columnSum v K 0=1) (second : columnSum v K 1=0)
    (thirdLower : 10≤columnSum v K 2) :
    columnSum v K 3≤columnSum v K 2 := by
  let V := columnSum v K
  have vAd : Admissible K V :=
    NormalizationBridge.canonical_admissible _ _ _ canonical
  have moreRoom : 5≤K := by
    by_cases narrow : K=4
    · have symmetry := vAd.2.2.2.1 1 (by omega)
      rw [show K-1-1=2 by omega] at symmetry
      omega
    · omega
  obtain ⟨a,J,aCanonical,aEdge⟩ :=
    actual_canonical_previous s K v time canonical
  let A := columnSum a J
  have aAd : Admissible J A :=
    NormalizationBridge.canonical_admissible _ _ _ aCanonical
  have positive : 0<A 0 := aAd.2.1
  have nonzero : carry A J≠0 := by
    intro flat
    have width : J=K := by
      simpa only [nextWidth,flat,if_true] using aEdge.width
    have zero := actual_flat_cell A J 0 1 aAd (by omega) flat
      ((aEdge.columns 0 (by omega)).trans head)
    have initial : carry A 0=0 := rfl
    rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,e0⟩
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 e0
    omega
  have bounded := aEdge.carry_bounds J (Nat.le_refl _)
  have grow : carry A J=1 := by omega
  have width : J+1=K := by
    simpa only [nextWidth,nonzero,if_false] using aEdge.width
  have zero := actual_grow_cell A J 0 1 aAd (by omega) grow
    ((aEdge.columns 0 (by omega)).trans head)
  have one := actual_grow_cell A J 1 0 aAd (by omega) grow
    ((aEdge.columns 1 (by omega)).trans second)
  have two := actual_grow_cell A J 2 (V 2) aAd (by omega) grow
    (aEdge.columns 2 (by omega))
  have three := actual_grow_cell A J 3 (V 3) aAd (by omega) grow
    (aEdge.columns 3 (by omega))
  have initial : carry A 0=0 := rfl
  have terminal : extended A J J=1 := by
    simp only [extended,Nat.lt_irrefl,if_false,grow]
  rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,d0,e0⟩
  rcases one with ⟨a1,_l1b,_h1b,_l2,h2,o1,r1,d1,e1⟩
  rcases two with ⟨a2,_l2b,_h2b,_l3,h3,o2,r2,d2,e2⟩
  rcases three with ⟨_a3,_l3b,_h3b,_l4,_h4,_o3,_r3,_d3,e3⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 d0 e0
  have first : A 0=10 ∧ carry A 1=1 ∧
      extended A J (J-1)=carry A (J-1) := by omega
  have secondState : A 1=9 ∧ carry A 2=1 ∧
      carry A (J-1)=0 ∧ carry A (J-2)=0 ∧
      extended A J (J-2)=9 := by omega
  have thirdState : A 2≤8 ∧ carry A 3=0 ∧
      V 2=A 2+10 ∧ extended A J (J-3)=A 2+carry A (J-3) := by
    change 10≤V 2 at thirdLower
    omega
  change V 3≤V 2
  omega

theorem actual_sixteen_ten_three_seven_twelve_excluded
    (s K : Nat) (v : Nat → Nat) (time : 5≤s)
    (canonical : Canonical (orbit 196 s) v K) (room : 4≤K)
    (head : columnSum v K 0=16) (second : columnSum v K 1=10)
    (thirdCases : columnSum v K 2=3 ∨ columnSum v K 2=7 ∨
      columnSum v K 2=12) : False := by
  let C := columnSum v K
  have cAd : Admissible K C :=
    NormalizationBridge.canonical_admissible _ _ _ canonical
  have moreRoom : 5≤K := by
    by_cases narrow : K=4
    · have symmetry := cAd.2.2.2.1 1 (by omega)
      rw [show K-1-1=2 by omega] at symmetry
      rcases thirdCases with three | seven | twelve <;> omega
    · omega
  obtain ⟨d,dCanonical,dEdge,dFlat,dHead,dOrdOne,dRefOne,dOrdTwo,dSecond⟩ :=
    actual_even_half_predecessor s K 8 10 v (by omega) canonical
      (by omega) head second (Or.inr (Or.inr rfl)) (by intro impossible; omega)
  let D := columnSum d K
  have dAd : Admissible K D :=
    NormalizationBridge.canonical_admissible _ _ _ dCanonical
  have dBitTwo := dEdge.carry_bounds (K-2) (by omega)
  have dState : D 1=5 ∧ carry D (K-2)=0 := by omega
  have dTwo := actual_flat_cell D K 2 (C 2) dAd (by omega) dFlat
    (dEdge.columns 2 (by omega))
  have dThree := actual_flat_cell D K 3 (C 3) dAd (by omega) dFlat
    (dEdge.columns 3 (by omega))
  rcases dTwo with ⟨dA2,_dL2,_dH2,_dL3,dH3,dO2,dR2,dE2⟩
  rcases dThree with ⟨dA3,_dL3b,_dH3b,_dL4,dH4,dO3,dR3,dE3⟩
  change carry D 2=0 at dOrdTwo
  have dModes :
      (C 2=3 ∧ D 2=1 ∧ carry D (K-3)=1) ∨
      (C 2=7 ∧ D 2=3 ∧ carry D (K-3)=1) ∨
      (C 2=12 ∧ D 2=6 ∧ carry D (K-3)=0) := by
    rcases thirdCases with three | seven | twelve
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  have dOrdThree : carry D 3=0 := by
    rcases dModes with three | seven | twelve <;> omega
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
  have eTwo := actual_flat_cell E K 2 (D 2) eAd (by omega) eFlat
    (eEdge.columns 2 (by omega))
  have eThree := actual_flat_cell E K 3 (D 3) eAd (by omega) eFlat
    (eEdge.columns 3 (by omega))
  rcases eTwo with ⟨eA2,_eL2,_eH2,_eL3,eH3,eO2,eR2,eE2⟩
  rcases eThree with ⟨eA3,_eL3b,_eH3b,_eL4,eH4,eO3,eR3,eE3⟩
  change carry E 2=0 at eOrdTwo
  have eModes :
      (C 2=3 ∧ D 2=1 ∧ carry D (K-3)=1 ∧
        E 2=10 ∧ carry E 3=1 ∧ carry E (K-3)=1) ∨
      (C 2=7 ∧ D 2=3 ∧ carry D (K-3)=1 ∧
        E 2=11 ∧ carry E 3=1 ∧ carry E (K-3)=1) ∨
      (C 2=12 ∧ D 2=6 ∧ carry D (K-3)=0 ∧
        E 2=3 ∧ carry E 3=0 ∧ carry E (K-3)=0) := by
    rcases dModes with three | seven | twelve
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))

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
  have fTwo := actual_flat_cell F K 2 (E 2) fAd (by omega) fFlat
    (fEdge.columns 2 (by omega))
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
  have fModes :
      (C 2=3 ∧ carry D (K-3)=1 ∧ carry E 3=1 ∧
        carry E (K-3)=1 ∧ F 2=5 ∧ carry F (K-3)=0) ∨
      (C 2=7 ∧ F 2=5 ∧ carry F (K-3)=1) ∨
      (C 2=12 ∧ F 2=1 ∧ carry F (K-3)=1) := by
    rcases eModes with three | seven | twelve
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  have fSmall : F 2≤5 ∧ carry F 3=0 := by
    rcases fModes with three | seven | twelve <;> omega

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
      have two := actual_grow_cell q L 2 (F 2) gAdL (by omega) grow
        (gEdge.columns 2 (by omega))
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
  have gTwo := actual_flat_cell G K 2 (F 2) gAd (by omega) gFlat
    (gEdge.columns 2 (by omega))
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
  have gState : 10≤G 2 ∧ G 2≤12 ∧
      carry G 3=1 ∧ carry G (K-3)=1 := by
    rcases fModes with three | seven | twelve <;> omega
  have cap := actual_one_zero_fourth_le_third (s-4) K g (by omega)
    gCanonical (by omega) gFirst.1 gSecond.1 gState.1
  change G 3≤G 2 at cap
  have fFourth : F 3≤6 := by omega
  rcases fModes with three | seven | twelve
  · have eFourth : E 3≤13 := by omega
    have dFourth : D 3≤8 := by omega
    omega
  · omega
  · omega

end Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHighBoundary
