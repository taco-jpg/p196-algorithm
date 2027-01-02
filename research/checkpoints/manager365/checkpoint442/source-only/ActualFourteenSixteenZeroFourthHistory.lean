import P196.Direct196Nongrowth.ActualFourteenSixteenReducedModes
import P196.Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHighBoundary

/-!
SOURCE_ONLY_UNCOMPILED. SAME guarded beta0 C0 history with A fourth9.
The actual head1 fourth bound is consumed without claiming it excludes the
three retained correlated profiles. No C14 or original17 integration here.
No native, search, enumeration or parent replay.
-/
namespace Direct196Nongrowth.ActualFourteenSixteenZeroFourthHistory

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.ActualFourteenSevenSixteenAncestry
open Direct196Nongrowth.ActualFourteenSixteenReducedModes
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHighBoundary
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/- Five literal private donors from feafb629. -/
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

def ZeroFourthProfiles (K : Nat) (c d e f g : Nat → Nat) : Prop :=
  let C := columnSum c K
  let D := columnSum d K
  let E := columnSum e K
  let F := columnSum f K
  let G := columnSum g K
  carry D 4=0 ∧ carry F 4=0 ∧ carry G 4=1 ∧
  carry G (K-4)=1 ∧
  ((C 3=9 ∧ D 3=4 ∧ carry D (K-4)=1 ∧
    E 3=1 ∧ carry E 4=0 ∧ carry E (K-4)=1 ∧
    F 3=0 ∧ carry F (K-4)=1 ∧ G 3=9) ∨
   (C 3=18 ∧ D 3=9 ∧ carry D (K-4)=0 ∧
     ((E 3=4 ∧ carry E 4=0 ∧ carry E (K-4)=0 ∧
       F 3=2 ∧ carry F (K-4)=0 ∧ G 3=10) ∨
      (E 3=9 ∧ carry E 4=1 ∧ carry E (K-4)=0 ∧
       F 3=4 ∧ carry F (K-4)=1 ∧ G 3=11))))

structure ZeroHalfHistoryAt
    (s K : Nat) (c d e f g : Nat → Nat) : Prop where
  source : Canonical (orbit 196 s) c K
  source_head : columnSum c K 0=16
  source_second : columnSum c K 1=10
  source_third : columnSum c K 2=0
  source_fourth : columnSum c K 3=9 ∨ columnSum c K 3=18
  room : 4≤K
  d_canonical : Canonical (orbit 196 (s-1)) d K
  d_map : SameIncomingDigits d c K K
  d_flat : carry (columnSum d K) K=0
  d_head : columnSum d K 0=8
  d_second : columnSum d K 1=5
  d_third : columnSum d K 2=0
  d_low_three : carry (columnSum d K) 3=0
  d_ref_three : carry (columnSum d K) (K-3)=0
  e_canonical : Canonical (orbit 196 (s-2)) e K
  e_map : SameIncomingDigits e d K K
  e_flat : carry (columnSum e K) K=0
  e_head : columnSum e K 0=4
  e_second : columnSum e K 1=2
  e_third : columnSum e K 2=10
  e_low_three : carry (columnSum e K) 3=1
  e_ref_three : carry (columnSum e K) (K-3)=0
  f_canonical : Canonical (orbit 196 (s-3)) f K
  f_map : SameIncomingDigits f e K K
  f_flat : carry (columnSum f K) K=0
  f_head : columnSum f K 0=2
  f_second : columnSum f K 1=1
  f_third : columnSum f K 2=5
  f_low_three : carry (columnSum f K) 3=0
  f_ref_three : carry (columnSum f K) (K-3)=0
  g_canonical : Canonical (orbit 196 (s-4)) g K
  g_map : SameIncomingDigits g f K K
  g_flat : carry (columnSum g K) K=0
  g_head : columnSum g K 0=1
  g_second : columnSum g K 1=0
  g_third : columnSum g K 2=12
  g_low_three : carry (columnSum g K) 3=1
  g_ref_three : carry (columnSum g K) (K-3)=1
  actual_cap : columnSum g K 3≤columnSum g K 2
  profiles : ZeroFourthProfiles K c d e f g

theorem actual_sixteen_ten_zero_fourth_history
    (s K : Nat) (c : Nat → Nat) (time : 5≤s)
    (canonical : Canonical (orbit 196 s) c K) (room : 4≤K)
    (head : columnSum c K 0=16) (second : columnSum c K 1=10)
    (third : columnSum c K 2=0)
    (fourth : columnSum c K 3=9 ∨ columnSum c K 3=18) :
    ∃ d e f g : Nat → Nat, ZeroHalfHistoryAt s K c d e f g := by
  let C := columnSum c K
  change C 2=0 at third
  change C 3=9 ∨ C 3=18 at fourth
  obtain ⟨d,dCanonical,dEdge,dFlat,dHead,dOrdOne,dRefOne,dOrdTwo,dSecond⟩ :=
    actual_even_half_predecessor s K 8 10 c (by omega) canonical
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
  have dThird : D 2=0 ∧ carry D 3=0 ∧ carry D (K-3)=0 := by omega
  have dFourth :
      (C 3=9 ∧ D 3=4 ∧ carry D (K-4)=1) ∨
      (C 3=18 ∧ D 3=9 ∧ carry D (K-4)=0) := by
    rcases fourth with nine | eighteen <;> omega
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
  have eThird : E 2=10 ∧ carry E 3=1 ∧ carry E (K-3)=0 := by omega
  have eFourth :
      (C 3=9 ∧ D 3=4 ∧ carry D (K-4)=1 ∧
        E 3=1 ∧ carry E 4=0 ∧ carry E (K-4)=1) ∨
      (C 3=18 ∧ D 3=9 ∧ carry D (K-4)=0 ∧
        ((E 3=4 ∧ carry E 4=0 ∧ carry E (K-4)=0) ∨
         (E 3=9 ∧ carry E 4=1 ∧ carry E (K-4)=0))) := by
    rcases dFourth with nine | eighteen <;> omega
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
  have fState : F 2=5 ∧ carry F 3=0 ∧ carry F (K-3)=0 := by omega
  have fSmall : F 2≤5 ∧ carry F 3=0 := by omega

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
  have gState : G 2=12 ∧ carry G 3=1 ∧ carry G (K-3)=1 := by omega
  have cap := actual_one_zero_fourth_le_third (s-4) K g (by omega)
    gCanonical (by omega) gFirst.1 gSecond.1 (by change 10≤G 2; omega)
  change G 3≤G 2 at cap
  have profiles : ZeroFourthProfiles K c d e f g := by
    change carry D 4=0 ∧ carry F 4=0 ∧ carry G 4=1 ∧
      carry G (K-4)=1 ∧
      ((C 3=9 ∧ D 3=4 ∧ carry D (K-4)=1 ∧
        E 3=1 ∧ carry E 4=0 ∧ carry E (K-4)=1 ∧
        F 3=0 ∧ carry F (K-4)=1 ∧ G 3=9) ∨
       (C 3=18 ∧ D 3=9 ∧ carry D (K-4)=0 ∧
         ((E 3=4 ∧ carry E 4=0 ∧ carry E (K-4)=0 ∧
           F 3=2 ∧ carry F (K-4)=0 ∧ G 3=10) ∨
          (E 3=9 ∧ carry E 4=1 ∧ carry E (K-4)=0 ∧
           F 3=4 ∧ carry F (K-4)=1 ∧ G 3=11))))
    rcases eFourth with nine | ⟨c18,d9,dref,small | neutral⟩ <;> omega
  refine ⟨d,e,f,g,?_⟩
  exact {
    source := canonical
    source_head := head
    source_second := second
    source_third := third
    source_fourth := fourth
    room := room
    d_canonical := dCanonical
    d_map := dEdge
    d_flat := dFlat
    d_head := dHead
    d_second := dState.1
    d_third := dThird.1
    d_low_three := dThird.2.1
    d_ref_three := dThird.2.2
    e_canonical := eCanonical
    e_map := eEdge
    e_flat := eFlat
    e_head := eHead
    e_second := eState.1
    e_third := eThird.1
    e_low_three := eThird.2.1
    e_ref_three := eThird.2.2
    f_canonical := fCanonical
    f_map := fEdge
    f_flat := fFlat
    f_head := fFirst.1
    f_second := fSecond.1
    f_third := fState.1
    f_low_three := fState.2.1
    f_ref_three := fState.2.2
    g_canonical := gCanonical
    g_map := gEdge
    g_flat := gFlat
    g_head := gFirst.1
    g_second := gSecond.1
    g_third := gState.1
    g_low_three := gState.2.1
    g_ref_three := gState.2.2
    actual_cap := cap
    profiles := profiles }

structure ZeroReducedRowsAt
    (s K : Nat) (v w c : Nat → Nat) (J : Nat) : Prop where
  retained : FourteenSixteenReducedHistory s K v
  w_canonical : Canonical (orbit 196 (s-1)) w K
  w_map : SameIncomingDigits w v K K
  w_flat : carry (columnSum w K) K=0
  w_head : columnSum w K 0=7
  w_second : columnSum w K 1=8
  w_third : columnSum w K 2=1
  w_low_three : carry (columnSum w K) 3=0
  w_ref_two : carry (columnSum w K) (K-2)=0
  w_ref_three : carry (columnSum w K) (K-3)=1
  w_fourth : columnSum w K 3=9
  w_low_four : carry (columnSum w K) 4=0
  w_ref_four : carry (columnSum w K) (K-4)=1
  c_canonical : Canonical (orbit 196 (s-2)) c J
  c_map : SameIncomingDigits c w J K
  c_image : Direct196Nongrowth.ThreeEntryElevenCountZeroSevenHistory.SevenImageModes J K c w
  width : J+1=K
  c_grow : carry (columnSum c J) J=1
  c_head : columnSum c J 0=16
  c_second : columnSum c J 1=10
  c_room : 4≤J
  c_low_one : carry (columnSum c J) 1=1
  c_low_two : carry (columnSum c J) 2=1
  c_ref_one : carry (columnSum c J) (J-1)=1
  c_third : columnSum c J 2=0
  c_low_three : carry (columnSum c J) 3=0
  c_ref_two : carry (columnSum c J) (J-2)=0
  c_fourth :
    (columnSum c J 3=9 ∧ carry (columnSum c J) 4=0 ∧
      carry (columnSum c J) (J-3)=0 ∧ carry (columnSum c J) (J-4)=0) ∨
    (columnSum c J 3=18 ∧ carry (columnSum c J) 4=1 ∧
      carry (columnSum c J) (J-3)=1 ∧ carry (columnSum c J) (J-4)≤1)

theorem same_reduced_three_nine_rows
    (s K : Nat) (v : Nat → Nat)
    (given : FourteenSixteenReducedHistory s K v)
    (third : columnSum v K 2=3) (fourth : columnSum v K 3=9) :
    FourteenSixteenReducedHistory s K v ∧
      ∃ (w c : Nat → Nat) (J : Nat), ZeroReducedRowsAt s K v w c J := by
  obtain ⟨w,c,J,wCan,wMap,wFlat,wHead,wSecond,cCan,cMap,cImage,
    width,cGrow,cHead,cSecond,cRoom,wLowThree,wRefTwo,cLowOne,cLowTwo,
    cRefOne,modes⟩ := given
  have zeroMode : columnSum w K 2=1 ∧
      carry (columnSum w K) (K-3)=1 ∧ columnSum c J 2=0 ∧
      carry (columnSum c J) 3=0 ∧ carry (columnSum c J) (J-2)=0 := by
    rcases modes with small | large
    · exact small.2
    · omega
  let W := columnSum w K
  let C := columnSum c J
  have wAd : Admissible K W :=
    NormalizationBridge.canonical_admissible _ _ _ wCan
  have cAd : Admissible J C :=
    NormalizationBridge.canonical_admissible _ _ _ cCan
  have wThree := actual_flat_cell W K 3 9 wAd (by omega) wFlat
    ((wMap.columns 3 (by omega)).trans fourth)
  rcases wThree with ⟨wa,_wl,_wh,_wln,wRefFourBound,wo,wr,we⟩
  have cTwo := actual_grow_cell C J 2 1 cAd (by omega) cGrow
    ((cMap.columns 2 (by omega)).trans zeroMode.1)
  have cThree := actual_grow_cell C J 3 (W 3) cAd (by omega) cGrow
    (cMap.columns 3 (by omega))
  rcases cTwo with ⟨_ca2,_cl2,_ch2,_cl3,cRefThreeBound,_co2,_cr2,cd2,_ce2⟩
  rcases cThree with ⟨ca3,_cl3b,_ch3b,_cl4,cRefFourBound,co3,cr3,_cd3,ce3⟩
  have wUpper : W 3≤10 := by omega
  have wResult : W 3=9 ∧ carry W 4=0 ∧ carry W (K-4)=1 := by omega
  have cResult :
      (C 3=9 ∧ carry C 4=0 ∧ carry C (J-3)=0 ∧ carry C (J-4)=0) ∨
      (C 3=18 ∧ carry C 4=1 ∧ carry C (J-3)=1 ∧ carry C (J-4)≤1) := by
    omega
  refine ⟨given,w,c,J,?_⟩
  exact {
    retained := given
    w_canonical := wCan
    w_map := wMap
    w_flat := wFlat
    w_head := wHead
    w_second := wSecond
    w_third := zeroMode.1
    w_low_three := wLowThree
    w_ref_two := wRefTwo
    w_ref_three := zeroMode.2.1
    w_fourth := wResult.1
    w_low_four := wResult.2.1
    w_ref_four := wResult.2.2
    c_canonical := cCan
    c_map := cMap
    c_image := cImage
    width := width
    c_grow := cGrow
    c_head := cHead
    c_second := cSecond
    c_room := cRoom
    c_low_one := cLowOne
    c_low_two := cLowTwo
    c_ref_one := cRefOne
    c_third := zeroMode.2.2.1
    c_low_three := zeroMode.2.2.2.1
    c_ref_two := zeroMode.2.2.2.2
    c_fourth := cResult }

theorem actual_reduced_three_nine_half_history
    (s K : Nat) (v : Nat → Nat) (time : 7≤s)
    (given : FourteenSixteenReducedHistory s K v)
    (third : columnSum v K 2=3) (fourth : columnSum v K 3=9) :
    FourteenSixteenReducedHistory s K v ∧
    ∃ (w c : Nat → Nat) (J : Nat) (d e f g : Nat → Nat),
      ZeroReducedRowsAt s K v w c J ∧
      ZeroHalfHistoryAt (s-2) J c d e f g ∧
      Canonical (orbit 196 (s-6)) g J ∧ 1≤s-6 := by
  obtain ⟨same,w,c,J,rows⟩ := same_reduced_three_nine_rows s K v given third fourth
  have cFourth : columnSum c J 3=9 ∨ columnSum c J 3=18 := by
    rcases rows.c_fourth with nine | eighteen
    · exact Or.inl nine.1
    · exact Or.inr eighteen.1
  obtain ⟨d,e,f,g,history⟩ := actual_sixteen_ten_zero_fourth_history
    (s-2) J c (by omega) rows.c_canonical rows.c_room
    rows.c_head rows.c_second rows.c_third cFourth
  have actualClock : (s-2)-4=s-6 := by omega
  have gCanonical : Canonical (orbit 196 (s-6)) g J := by
    simpa only [actualClock] using history.g_canonical
  exact ⟨same,w,c,J,d,e,f,g,rows,history,gCanonical,by omega⟩

/- Literal seed theorem from 3c389e84, used only to derive the earlier clock. -/
private theorem seed_canonical : Canonical 196 SeedDigits 3 := by
  have hb : ∀ i : Fin 3, SeedDigits i.val ≤ 9 := by decide
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  exact hb ⟨i,hi⟩

/- The same incoming row is constructed from the actual G row, not selected
   from its paired prefix.  All reflected coefficients at indices 3/4 remain. -/
structure TenNineTwoIncomingAt
    (t K : Nat) (g h : Nat → Nat) (J : Nat) : Prop where
  g_canonical : Canonical (orbit 196 t) g K
  g_room : 4≤K
  g_head : columnSum g K 0=1
  g_second : columnSum g K 1=0
  g_third : columnSum g K 2=12
  g_fourth : columnSum g K 3=9 ∨ columnSum g K 3=10 ∨ columnSum g K 3=11
  h_canonical : Canonical (orbit 196 (t-1)) h J
  h_map : SameIncomingDigits h g J K
  h_width : J+1=K
  h_room : 4≤J
  h_time : 1≤t-1
  h_grow : carry (columnSum h J) J=1
  h_head : columnSum h J 0=10
  h_second : columnSum h J 1=9
  h_third : columnSum h J 2=2
  h_low_one : carry (columnSum h J) 1=1
  h_low_two : carry (columnSum h J) 2=1
  h_low_three : carry (columnSum h J) 3=0
  h_ref_one : carry (columnSum h J) (J-1)=0
  h_ref_two : carry (columnSum h J) (J-2)=0
  h_ref_three_bound : carry (columnSum h J) (J-3)≤1
  h_ref_four_bound : carry (columnSum h J) (J-4)≤1
  h_delay_one : extended (columnSum h J) J (J-1)=0
  h_delay_two : extended (columnSum h J) J (J-2)=9
  h_delay_three : extended (columnSum h J) J (J-3)=
    2+carry (columnSum h J) (J-3)
  h_fourth_balance : columnSum h J 3+2=
    columnSum g K 3+9*carry (columnSum h J) (J-3)
  h_low_four : carry (columnSum h J) 4=carry (columnSum h J) (J-3)
  h_fourth_reflected : carry (columnSum h J) (J-3)=
    (columnSum h J 3+carry (columnSum h J) (J-4))/10
  h_delay_four : extended (columnSum h J) J (J-4)=
    (columnSum h J 3+carry (columnSum h J) (J-4))%10

theorem actual_one_zero_twelve_incoming
    (t K : Nat) (g : Nat → Nat) (time : 1≤t)
    (canonical : Canonical (orbit 196 t) g K) (room : 4≤K)
    (head : columnSum g K 0=1) (second : columnSum g K 1=0)
    (third : columnSum g K 2=12)
    (fourth : columnSum g K 3=9 ∨ columnSum g K 3=10 ∨ columnSum g K 3=11) :
    ∃ (h : Nat → Nat) (J : Nat), TenNineTwoIncomingAt t K g h J := by
  let G := columnSum g K
  have gAd : Admissible K G :=
    NormalizationBridge.canonical_admissible _ _ _ canonical
  have moreRoom : 5≤K := by
    by_cases narrow : K=4
    · have symmetry := gAd.2.2.2.1 1 (by omega)
      rw [show K-1-1=2 by omega] at symmetry
      omega
    · omega
  obtain ⟨h,J,hCanonical,hEdge⟩ :=
    actual_canonical_previous t K g time canonical
  let H := columnSum h J
  have hAd : Admissible J H :=
    NormalizationBridge.canonical_admissible _ _ _ hCanonical
  have positive : 0<H 0 := hAd.2.1
  have nonzero : carry H J≠0 := by
    intro flat
    have width : J=K := by
      simpa only [nextWidth,flat,if_true] using hEdge.width
    have zero := actual_flat_cell H J 0 1 hAd (by omega) flat
      ((hEdge.columns 0 (by omega)).trans head)
    have initial : carry H 0=0 := rfl
    rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,e0⟩
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 e0
    omega
  have bounded := hEdge.carry_bounds J (Nat.le_refl _)
  have growing : carry H J=1 := by omega
  have width : J+1=K := by
    simpa only [nextWidth,nonzero,if_false] using hEdge.width
  have hRoom : 4≤J := by omega
  have zero := actual_grow_cell H J 0 1 hAd (by omega) growing
    ((hEdge.columns 0 (by omega)).trans head)
  have one := actual_grow_cell H J 1 0 hAd (by omega) growing
    ((hEdge.columns 1 (by omega)).trans second)
  have two := actual_grow_cell H J 2 12 hAd (by omega) growing
    ((hEdge.columns 2 (by omega)).trans third)
  have three := actual_grow_cell H J 3 (G 3) hAd (by omega) growing
    (hEdge.columns 3 (by omega))
  have initial : carry H 0=0 := rfl
  have terminal : extended H J J=1 := by
    simp only [extended,Nat.lt_irrefl,if_false,growing]
  rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,d0,e0⟩
  rcases one with ⟨a1,_l1b,_h1b,_l2,h2,o1,r1,d1,e1⟩
  rcases two with ⟨a2,_l2b,_h2b,_l3,h3,o2,r2,d2,e2⟩
  rcases three with ⟨a3,_l3b,_h3b,_l4,h4,o3,r3,d3,e3⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 d0 e0
  have first : H 0=10 ∧ carry H 1=1 ∧
      extended H J (J-1)=carry H (J-1) := by omega
  have secondState : H 1=9 ∧ carry H 2=1 ∧
      carry H (J-1)=0 ∧ carry H (J-2)=0 ∧
      extended H J (J-2)=9 := by omega
  have thirdState : H 2=2 ∧ carry H 3=0 ∧
      extended H J (J-3)=2+carry H (J-3) := by omega
  have fourthState : H 3+2=G 3+9*carry H (J-3) ∧
      carry H 4=carry H (J-3) := by
    change G 3=9 ∨ G 3=10 ∨ G 3=11 at fourth
    rcases fourth with nine | ten | eleven <;> omega
  have earlierTime : 1≤t-1 := by
    by_cases atSeed : t-1=0
    · have seedRow := hCanonical
      rw [atSeed] at seedRow
      change Canonical 196 h J at seedRow
      have seedWidth :=
        (SevenColumnKernel.PalindromeBridge.canonical_unique seedRow seed_canonical).1
      omega
    · omega
  refine ⟨h,J,?_⟩
  exact {
    g_canonical := canonical
    g_room := room
    g_head := head
    g_second := second
    g_third := third
    g_fourth := fourth
    h_canonical := hCanonical
    h_map := hEdge
    h_width := width
    h_room := hRoom
    h_time := earlierTime
    h_grow := growing
    h_head := first.1
    h_second := secondState.1
    h_third := thirdState.1
    h_low_one := first.2.1
    h_low_two := secondState.2.1
    h_low_three := thirdState.2.1
    h_ref_one := secondState.2.2.1
    h_ref_two := secondState.2.2.2.1
    h_ref_three_bound := h3
    h_ref_four_bound := h4
    h_delay_one := by omega
    h_delay_two := secondState.2.2.2.2
    h_delay_three := thirdState.2.2
    h_fourth_balance := fourthState.1
    h_low_four := fourthState.2
    h_fourth_reflected := r3
    h_delay_four := d3 }

structure TenNineTwoOlderAt
    (t K : Nat) (g h o : Nat → Nat) (J N : Nat) : Prop where
  incoming : TenNineTwoIncomingAt t K g h J
  o_canonical : Canonical (orbit 196 (t-2)) o N
  o_map : SameIncomingDigits o h N J
  o_room : 4≤N
  o_ref_three_bound : carry (columnSum o N) (N-3)≤1
  o_ref_four_bound : carry (columnSum o N) (N-4)≤1
  modes :
    let O := columnSum o N
    let H := columnSum h J
    let G := columnSum g K
    (N=J ∧ carry O N=0 ∧ O 0=5 ∧ O 1=4 ∧ O 2=11 ∧
      carry O 1=0 ∧ carry O 2=0 ∧ carry O 3=1 ∧
      carry O (N-1)=0 ∧ carry O (N-2)=1 ∧ carry O (N-3)=0 ∧
      H 3=(O 3+1)%10+(O 3+carry O (N-4))%10 ∧
      carry O 4=(O 3+1)/10 ∧
      carry O (N-3)=(O 3+carry O (N-4))/10) ∨
    (N+1=J ∧ carry O N=1 ∧ O 0=9 ∧ O 1=9 ∧ O 2=12 ∧
      carry O 1=0 ∧ carry O 2=0 ∧ carry O 3=1 ∧
      carry O (N-1)=1 ∧ carry O (N-2)=1 ∧
      extended O N (N-1)=0 ∧ extended O N (N-2)=0 ∧
      extended O N (N-3)=2+carry O (N-3) ∧
      H 3=(O 3+1)%10+2+carry O (N-3) ∧
      carry O 4=(O 3+1)/10 ∧
      carry O (N-3)=(O 3+carry O (N-4))/10 ∧
      extended O N (N-4)=(O 3+carry O (N-4))%10 ∧
      carry H (J-3)=0 ∧ carry H 4=0 ∧ H 3+2=G 3 ∧
      G 3+carry H (J-4)≤11 ∧
      carry O 4=carry O (N-3) ∧
      O 3+5=G 3+9*carry O (N-3))

theorem actual_ten_nine_two_older_modes
    (t K : Nat) (g h : Nat → Nat) (J : Nat)
    (given : TenNineTwoIncomingAt t K g h J) :
    TenNineTwoIncomingAt t K g h J ∧
    ∃ (o : Nat → Nat) (N : Nat), TenNineTwoOlderAt t K g h o J N := by
  obtain ⟨o,N,oCanonical,oEdge⟩ := actual_canonical_previous
    (t-1) J h given.h_time given.h_canonical
  have clock : (t-1)-1=t-2 := by omega
  rw [clock] at oCanonical
  let O := columnSum o N
  let H := columnSum h J
  let G := columnSum g K
  have oAd : Admissible N O :=
    NormalizationBridge.canonical_admissible _ _ _ oCanonical
  have hRoom := given.h_room
  have hHead := given.h_head
  have hSecond := given.h_second
  have hThird := given.h_third
  have hRefThree := given.h_ref_three_bound
  have hRefFour := given.h_ref_four_bound
  have hBalance := given.h_fourth_balance
  have hLowFour := given.h_low_four
  have hReflected := given.h_fourth_reflected
  have gFourth := given.g_fourth
  have initial : carry O 0=0 := rfl
  by_cases flat : carry O N=0
  · have width : N=J := by
      simpa only [nextWidth,flat,if_true] using oEdge.width
    have room : 4≤N := by omega
    have zero := actual_flat_cell O N 0 10 oAd (by omega) flat
      ((oEdge.columns 0 (by omega)).trans hHead)
    have one := actual_flat_cell O N 1 9 oAd (by omega) flat
      ((oEdge.columns 1 (by omega)).trans hSecond)
    have two := actual_flat_cell O N 2 2 oAd (by omega) flat
      ((oEdge.columns 2 (by omega)).trans hThird)
    have three := actual_flat_cell O N 3 (H 3) oAd (by omega) flat
      (oEdge.columns 3 (by omega))
    rcases zero with ⟨a0,_l0,_h0,_l1,h1,c0,r0,e0⟩
    rcases one with ⟨a1,_l1b,_h1b,_l2,h2,c1,r1,e1⟩
    rcases two with ⟨a2,_l2b,_h2b,_l3,h3,c2,r2,e2⟩
    rcases three with ⟨_a3,_l3b,_h3b,_l4,h4,c3,r3,e3⟩
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at c0 r0 e0
    have first : O 0=5 ∧ carry O 1=0 ∧ carry O (N-1)=0 := by omega
    have secondState : O 1=4 ∧ carry O 2=0 ∧ carry O (N-2)=1 := by omega
    have thirdState : O 2=11 ∧ carry O 3=1 ∧ carry O (N-3)=0 := by omega
    refine ⟨given,o,N,?_⟩
    refine {
      incoming := given
      o_canonical := oCanonical
      o_map := oEdge
      o_room := room
      o_ref_three_bound := h3
      o_ref_four_bound := h4
      modes := ?_ }
    change (N=J ∧ carry O N=0 ∧ O 0=5 ∧ O 1=4 ∧ O 2=11 ∧
      carry O 1=0 ∧ carry O 2=0 ∧ carry O 3=1 ∧
      carry O (N-1)=0 ∧ carry O (N-2)=1 ∧ carry O (N-3)=0 ∧
      H 3=(O 3+1)%10+(O 3+carry O (N-4))%10 ∧
      carry O 4=(O 3+1)/10 ∧
      carry O (N-3)=(O 3+carry O (N-4))/10) ∨ _
    left
    refine ⟨width,flat,first.1,secondState.1,thirdState.1,
      first.2.1,secondState.2.1,thirdState.2.1,first.2.2,
      secondState.2.2,thirdState.2.2,?_,?_,r3⟩
    · simpa only [thirdState.2.1] using e3
    · simpa only [thirdState.2.1] using c3
  · have bounded := oEdge.carry_bounds N (Nat.le_refl _)
    have growing : carry O N=1 := by omega
    have width : N+1=J := by
      simpa only [nextWidth,flat,if_false] using oEdge.width
    have zero := actual_grow_cell O N 0 10 oAd (by omega) growing
      ((oEdge.columns 0 (by omega)).trans hHead)
    have one := actual_grow_cell O N 1 9 oAd (by omega) growing
      ((oEdge.columns 1 (by omega)).trans hSecond)
    have two := actual_grow_cell O N 2 2 oAd (by omega) growing
      ((oEdge.columns 2 (by omega)).trans hThird)
    have terminal : extended O N N=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    rcases zero with ⟨a0,_l0,_h0,_l1,h1,c0,r0,d0,e0⟩
    rcases one with ⟨a1,_l1b,_h1b,_l2,h2,c1,r1,d1,e1⟩
    rcases two with ⟨a2,_l2b,_h2b,_l3,h3,c2,r2,d2,e2⟩
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at c0 r0 d0 e0
    have first : O 0=9 ∧ carry O 1=0 ∧ carry O (N-1)=1 ∧
        extended O N (N-1)=0 := by omega
    have secondState : O 1=9 ∧ carry O 2=0 ∧ carry O (N-2)=1 ∧
        extended O N (N-2)=0 := by omega
    have thirdState : O 2=12 ∧ carry O 3=1 ∧
        extended O N (N-3)=2+carry O (N-3) := by omega
    have room : 4≤N := by
      by_cases narrow : N=3
      · have symmetry := oAd.2.2.2.1 2 (by omega)
        rw [show N-1-2=0 by omega] at symmetry
        omega
      · omega
    have three := actual_grow_cell O N 3 (H 3) oAd (by omega) growing
      (oEdge.columns 3 (by omega))
    rcases three with ⟨a3,_l3b,_h3b,_l4,h4,c3,r3,d3,e3⟩
    have highTarget : H 3≤12 := by omega
    have hAligned : carry H (J-3)=0 ∧ carry H 4=0 ∧ H 3+2=G 3 ∧
        G 3+carry H (J-4)≤11 := by
      rcases gFourth with nine | ten | eleven <;> omega
    have fourthState : carry O 4=carry O (N-3) ∧
        O 3+5=G 3+9*carry O (N-3) := by
      rcases gFourth with nine | ten | eleven <;> omega
    refine ⟨given,o,N,?_⟩
    refine {
      incoming := given
      o_canonical := oCanonical
      o_map := oEdge
      o_room := room
      o_ref_three_bound := h3
      o_ref_four_bound := h4
      modes := ?_ }
    change _ ∨
      (N+1=J ∧ carry O N=1 ∧ O 0=9 ∧ O 1=9 ∧ O 2=12 ∧
      carry O 1=0 ∧ carry O 2=0 ∧ carry O 3=1 ∧
      carry O (N-1)=1 ∧ carry O (N-2)=1 ∧
      extended O N (N-1)=0 ∧ extended O N (N-2)=0 ∧
      extended O N (N-3)=2+carry O (N-3) ∧
      H 3=(O 3+1)%10+2+carry O (N-3) ∧
      carry O 4=(O 3+1)/10 ∧
      carry O (N-3)=(O 3+carry O (N-4))/10 ∧
      extended O N (N-4)=(O 3+carry O (N-4))%10 ∧
      carry H (J-3)=0 ∧ carry H 4=0 ∧ H 3+2=G 3 ∧
      G 3+carry H (J-4)≤11 ∧
      carry O 4=carry O (N-3) ∧
      O 3+5=G 3+9*carry O (N-3))
    right
    refine ⟨width,growing,first.1,secondState.1,thirdState.1,
      first.2.1,secondState.2.1,thirdState.2.1,first.2.2.1,
      secondState.2.2.1,first.2.2.2,secondState.2.2.2,thirdState.2.2,
      ?_,?_,r3,d3,hAligned.1,hAligned.2.1,hAligned.2.2.1,
      hAligned.2.2.2,fourthState.1,fourthState.2⟩
    · rw [thirdState.2.1,thirdState.2.2] at e3
      omega
    · simpa only [thirdState.2.1] using c3

theorem actual_reduced_three_nine_incoming_history
    (s K : Nat) (v : Nat → Nat) (time : 7≤s)
    (given : FourteenSixteenReducedHistory s K v)
    (third : columnSum v K 2=3) (fourth : columnSum v K 3=9) :
    FourteenSixteenReducedHistory s K v ∧
    ∃ (w c : Nat → Nat) (J : Nat) (d e f g h o : Nat → Nat) (HN ON : Nat),
      ZeroReducedRowsAt s K v w c J ∧
      ZeroHalfHistoryAt (s-2) J c d e f g ∧
      TenNineTwoIncomingAt (s-6) J g h HN ∧
      TenNineTwoOlderAt (s-6) J g h o HN ON ∧
      Canonical (orbit 196 (s-8)) o ON ∧ 8≤s := by
  obtain ⟨same,w,c,J,d,e,f,g,rows,history,gCanonical,gTime⟩ :=
    actual_reduced_three_nine_half_history s K v time given third fourth
  have gFourth : columnSum g J 3=9 ∨ columnSum g J 3=10 ∨
      columnSum g J 3=11 := by
    have profiles := history.profiles
    dsimp only [ZeroFourthProfiles] at profiles
    rcases profiles with ⟨_,_,_,_,nine | ⟨_,_,_,small | large⟩⟩ <;> omega
  obtain ⟨h,HN,incoming⟩ := actual_one_zero_twelve_incoming
    (s-6) J g gTime gCanonical history.room history.g_head
      history.g_second history.g_third gFourth
  obtain ⟨sameIncoming,o,ON,older⟩ := actual_ten_nine_two_older_modes
    (s-6) J g h HN incoming
  have clock : (s-6)-2=s-8 := by omega
  have olderCanonical : Canonical (orbit 196 (s-8)) o ON := by
    simpa only [clock] using older.o_canonical
  have incomingAge := incoming.h_time
  exact ⟨same,w,c,J,d,e,f,g,h,o,HN,ON,rows,history,
    sameIncoming,older,olderCanonical,by omega⟩

end Direct196Nongrowth.ActualFourteenSixteenZeroFourthHistory
