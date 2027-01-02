import P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenEarlierPorts

/-!
SOURCE_ONLY_UNCOMPILED.
A selected actual Q prefix is transported through the EXISTING earlier rows.
This is a conditional actual-ancestry restriction, not a realizability claim
for the scalar control, a new ancestor assumption or a rank exclusion.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTraceEarlierPorts

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenEarlierPorts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

private theorem older_three_ninth
    (E F el er fl fr : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 1 3 el er)
    (second : thirteenFourOriginal[NgCell] F 0 1 E fl fr) :
    E=11 ∧ F=15 ∧ el=1 ∧ er=0 ∧
      fl=1 ∧ fr=1 := by
  obtain ⟨eBound,elBit,erBit,eLow,eHigh,eBalance⟩ := first
  obtain ⟨fBound,flBit,frBit,fLow,fHigh,fBalance⟩ := second
  have eValue : E=11 := by omega
  have fValue : F=15 := by omega
  exact ⟨eValue,fValue,by omega,by omega,by omega,by omega⟩

private theorem older_one_tenth
    (E F el er fl fr : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 0 1 el er)
    (second : thirteenFourOriginal[NgCell] F 1 1 E fl fr) :
    E=0 ∧ F=9 ∧ el=0 ∧ er=0 ∧
      fl=1 ∧ fr=1 := by
  obtain ⟨eBound,elBit,erBit,eLow,eHigh,eBalance⟩ := first
  obtain ⟨fBound,flBit,frBit,fLow,fHigh,fBalance⟩ := second
  have eValue : E=0 := by omega
  have fValue : F=9 := by omega
  exact ⟨eValue,fValue,by omega,by omega,by omega,by omega⟩

private theorem older_five_eleventh
    (E F el er fl fr : Nat)
    (first : thirteenFourOriginal[NgCell] E 0 0 5 el er)
    (second : thirteenFourOriginal[NgCell] F 1 1 E fl fr) :
    E=2 ∧ F=10 ∧ el=0 ∧ er=1 ∧
      fl=1 ∧ fr=1 := by
  obtain ⟨eBound,elBit,erBit,eLow,eHigh,eBalance⟩ := first
  obtain ⟨fBound,flBit,frBit,fLow,fHigh,fBalance⟩ := second
  have eValue : E=2 := by omega
  have fValue : F=10 := by omega
  exact ⟨eValue,fValue,by omega,by omega,by omega,by omega⟩

private theorem older_two_twelfth
    (E F el er fl fr : Nat)
    (first : thirteenFourOriginal[NgCell] E 0 1 2 el er)
    (second : thirteenFourOriginal[NgCell] F 1 1 E fl fr) :
    E=11 ∧ F=15 ∧ el=1 ∧ er=0 ∧
      fl=1 ∧ fr=0 := by
  obtain ⟨eBound,elBit,erBit,eLow,eHigh,eBalance⟩ := first
  obtain ⟨fBound,flBit,frBit,fLow,fHigh,fBalance⟩ := second
  have eValue : E=11 := by omega
  have fValue : F=15 := by omega
  exact ⟨eValue,fValue,by omega,by omega,by omega,by omega⟩

private theorem older_three_thirteenth
    (E F el er fl fr : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 0 3 el er)
    (second : thirteenFourOriginal[NgCell] F 1 0 E fl fr) :
    E=1 ∧ F=0 ∧ el=0 ∧ er=0 ∧
      fl=0 ∧ fr=0 := by
  obtain ⟨eBound,elBit,erBit,eLow,eHigh,eBalance⟩ := first
  obtain ⟨fBound,flBit,frBit,fLow,fHigh,fBalance⟩ := second
  have eValue : E=1 := by omega
  have fValue : F=0 := by omega
  exact ⟨eValue,fValue,by omega,by omega,by omega,by omega⟩

private theorem older_trace_terminal
    (G lo hi : Nat → Nat)
    (initial :
      (G 7=9 ∧ G 8=12 ∧ lo 9=1 ∧ hi 9=0) ∨
      (G 7=14 ∧ G 8=11 ∧ lo 9=1 ∧ hi 9=1))
    (ninth : thirteenFourOriginal[NgCell] (G 9) (lo 9) (hi 9) 15 (lo 10) (hi 10))
    (tenth : thirteenFourOriginal[NgCell] (G 10) (lo 10) (hi 10) 9 (lo 11) (hi 11))
    (eleventh : thirteenFourOriginal[NgCell] (G 11) (lo 11) (hi 11) 10 (lo 12) (hi 12))
    (twelfth : thirteenFourOriginal[NgCell] (G 12) (lo 12) (hi 12) 15 (lo 13) (hi 13))
    (thirteenth : thirteenFourOriginal[NgCell] (G 13) (lo 13) (hi 13) 0 (lo 14) (hi 14)) :
    (G 7=9 ∧ G 8=12 ∧ G 9=7 ∧ G 10=4 ∧ G 11=15 ∧ G 12=7 ∧ G 13=0 ∧
      lo 14=0 ∧ hi 14=0) ∨
    (G 7=14 ∧ G 8=11 ∧ G 9=17 ∧ G 10=4 ∧ G 11=5 ∧ G 12=7 ∧ G 13=10 ∧
      lo 14=1 ∧ hi 14=0) ∨
    (G 7=14 ∧ G 8=11 ∧ G 9=17 ∧ G 10=9 ∧ G 11=4 ∧ G 12=17 ∧ G 13=9 ∧
      lo 14=1 ∧ hi 14=1) := by
  obtain ⟨g9Bound,l10Bit,h10Bit,l10Eq,h9Eq,b9⟩ := ninth
  obtain ⟨g10Bound,l11Bit,h11Bit,l11Eq,h10Eq,b10⟩ := tenth
  obtain ⟨g11Bound,l12Bit,h12Bit,l12Eq,h11Eq,b11⟩ := eleventh
  obtain ⟨g12Bound,l13Bit,h13Bit,l13Eq,h12Eq,b12⟩ := twelfth
  obtain ⟨g13Bound,l14Bit,h14Bit,l14Eq,h13Eq,b13⟩ := thirteenth
  rcases initial with low | high
  · have g9 : G 9=7 := by omega
    have l10 : lo 10=0 := by omega
    have h10 : hi 10=0 := by omega
    have g10 : G 10=4 := by omega
    have l11 : lo 11=0 := by omega
    have h11 : hi 11=1 := by omega
    have g11 : G 11=15 := by omega
    have l12 : lo 12=1 := by omega
    have h12 : hi 12=0 := by omega
    have g12 : G 12=7 := by omega
    have l13 : lo 13=0 := by omega
    have h13 : hi 13=0 := by omega
    have g13 : G 13=0 := by omega
    exact Or.inl ⟨low.1,low.2.1,g9,g10,g11,g12,g13,by omega,by omega⟩
  · have g9 : G 9=17 := by omega
    have l10 : lo 10=1 := by omega
    have h10 : hi 10=0 := by omega
    have g10Cases : G 10=4 ∨ G 10=9 := by omega
    rcases g10Cases with four | nine
    · have l11 : lo 11=0 := by omega
      have h11 : hi 11=0 := by omega
      have g11 : G 11=5 := by omega
      have l12 : lo 12=0 := by omega
      have h12 : hi 12=0 := by omega
      have g12 : G 12=7 := by omega
      have l13 : lo 13=0 := by omega
      have h13 : hi 13=1 := by omega
      have g13 : G 13=10 := by omega
      exact Or.inr (Or.inl ⟨high.1,high.2.1,g9,four,g11,g12,g13,by omega,by omega⟩)
    · have l11 : lo 11=1 := by omega
      have h11 : hi 11=0 := by omega
      have g11 : G 11=4 := by omega
      have l12 : lo 12=0 := by omega
      have h12 : hi 12=1 := by omega
      have g12 : G 12=17 := by omega
      have l13 : lo 13=1 := by omega
      have h13 : hi 13=1 := by omega
      have g13 : G 13=9 := by omega
      exact Or.inr (Or.inr ⟨high.1,high.2.1,g9,nine,g11,g12,g13,by omega,by omega⟩)

theorem refine_supplied_fourteen_accepting_trace_earlier_ports
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (history : FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9)
    (selected : wordPrefix (columnSum e9 J) 14=
      [10,12,18,11,17,17,14,17,0,3,1,5,2,3]) :
    (((FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9 ∧
    columnSum f L 9=9 ∧ columnSum f L 10=9 ∧
    ((columnSum u (L-1) 10=9 ∧ columnSum g L 10=9 ∧
        DecimalDigits.carry (columnSum u (L-1)) (L-1-11)=1 ∧
        DecimalDigits.carry (columnSum g L) 11=1 ∧
        DecimalDigits.carry (columnSum g L) (L-11)=0) ∨
      (columnSum u (L-1) 10=14 ∧ columnSum g L 10=4 ∧
        DecimalDigits.carry (columnSum g L) 11=0 ∧
        DecimalDigits.carry (columnSum g L) (L-11)=0)) ∧
    9≤m ∧ 27≤L ∧
    ∃ n z, m=n+9 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::9::9::9::9::z ∧
      ((columnSum f L 11=4 ∧ (columnSum f L 12=4 ∨ columnSum f L 12=7)) ∨
        (columnSum f L 11=7 ∧ columnSum f L 12=2) ∨ columnSum f L 11=9)) ∧
    columnSum e9 J 7=17 ∧
    ((columnSum e9 J 8=0 ∧
        (columnSum e9 J 9=3 ∨ columnSum e9 J 9=4 ∨
          columnSum e9 J 9=12 ∨ columnSum e9 J 9=13)) ∨
      (columnSum e9 J 8=9 ∧
        (columnSum e9 J 9=12 ∨ columnSum e9 J 9=13))) ∧
    wordPrefix (columnSum e9 J) 10=
      [10,12,18,11,17,17,14,17,columnSum e9 J 8,columnSum e9 J 9]) ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      24≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      wordPrefix (columnSum gg J) 8=[1,6,9,11,9,4,1,columnSum gg J 7] ∧
      columnSum ee J 6=6 ∧ columnSum ff J 6=3 ∧ columnSum gg J 6=1 ∧
      DecimalDigits.carry (columnSum ee J) 7=0 ∧
      DecimalDigits.carry (columnSum ee J) (J-7)=1 ∧
      DecimalDigits.carry (columnSum ff J) 7=0 ∧
      DecimalDigits.carry (columnSum ff J) (J-7)=0 ∧
      DecimalDigits.carry (columnSum gg J) 7=0 ∧
      DecimalDigits.carry (columnSum gg J) (J-7)=1 ∧
      columnSum ee J 7=18 ∧ columnSum ff J 7=9 ∧
      DecimalDigits.carry (columnSum ee J) 8=1 ∧
      DecimalDigits.carry (columnSum ee J) (J-8)=1 ∧
      DecimalDigits.carry (columnSum ff J) 8=0 ∧
      DecimalDigits.carry (columnSum ff J) (J-8)=0 ∧
      DecimalDigits.carry (columnSum gg J) (J-8)=1 ∧
      ((columnSum gg J 7=9 ∧ DecimalDigits.carry (columnSum gg J) 8=0) ∨
        (columnSum gg J 7=14 ∧ DecimalDigits.carry (columnSum gg J) 8=1)) ∧
      (columnSum e9 J 8=0 →
        columnSum ee J 8=9 ∧ columnSum ff J 8=4 ∧
        DecimalDigits.carry (columnSum ee J) 9=1 ∧
        DecimalDigits.carry (columnSum ee J) (J-9)=1 ∧
        DecimalDigits.carry (columnSum ff J) 9=0 ∧
        DecimalDigits.carry (columnSum ff J) (J-9)=1 ∧
        DecimalDigits.carry (columnSum gg J) 9=1 ∧
        ((DecimalDigits.carry (columnSum gg J) 8=0 ∧ columnSum gg J 8=12 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=0) ∨
          (DecimalDigits.carry (columnSum gg J) 8=1 ∧ columnSum gg J 8=11 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=1))) ∧
      (columnSum e9 J 8=9 →
        columnSum ee J 8=14 ∧ columnSum ff J 8=7 ∧
        DecimalDigits.carry (columnSum ee J) 9=1 ∧
        DecimalDigits.carry (columnSum ee J) (J-9)=0 ∧
        DecimalDigits.carry (columnSum ff J) 9=0 ∧
        DecimalDigits.carry (columnSum ff J) (J-9)=0 ∧
        columnSum gg J 8=13 ∧ DecimalDigits.carry (columnSum gg J) 9=1 ∧
        ((DecimalDigits.carry (columnSum gg J) 8=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=1) ∨
          (DecimalDigits.carry (columnSum gg J) 8=1 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=0)))) ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      24≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      [columnSum ee J 9,columnSum ee J 10,columnSum ee J 11,
        columnSum ee J 12,columnSum ee J 13]=[11,0,2,11,1] ∧
      [columnSum ff J 9,columnSum ff J 10,columnSum ff J 11,
        columnSum ff J 12,columnSum ff J 13]=[15,9,10,15,0] ∧
      DecimalDigits.carry (columnSum ee J) 14=0 ∧
      DecimalDigits.carry (columnSum ee J) (J-14)=0 ∧
      DecimalDigits.carry (columnSum ff J) 14=0 ∧
      DecimalDigits.carry (columnSum ff J) (J-14)=0 ∧
      ((wordPrefix (columnSum gg J) 14=[1,6,9,11,9,4,1,9,12,7,4,15,7,0] ∧
          DecimalDigits.carry (columnSum gg J) 14=0 ∧
          DecimalDigits.carry (columnSum gg J) (J-14)=0) ∨
        (wordPrefix (columnSum gg J) 14=[1,6,9,11,9,4,1,14,11,17,4,5,7,10] ∧
          DecimalDigits.carry (columnSum gg J) 14=1 ∧
          DecimalDigits.carry (columnSum gg J) (J-14)=0) ∨
        (wordPrefix (columnSum gg J) 14=[1,6,9,11,9,4,1,14,11,17,9,4,17,9] ∧
          DecimalDigits.carry (columnSum gg J) 14=1 ∧
          DecimalDigits.carry (columnSum gg J) (J-14)=1)) := by
  have retained := refine_supplied_fourteen_twelve_ten_earlier_ports
    t L m J b j d e f g u v e6 e7 e8 e9 history
  obtain ⟨ee,ff,gg,held,roomJ,late,canG,wordEight,_eSix,_fThree,_gOne,
    _eLow7,_eHigh7,_fLow7,_fHigh7,_gLow7,_gHigh7,
    _eEighteen,_fNine,_eLow8,_eHigh8,_fLow8,_fHigh8,_gHigh8,gSeventh,
    eighthZero,_eighthNine⟩ := retained.2
  let qq := columnSum e9 J
  let qe := columnSum ee J
  let qf := columnSum ff J
  let qg := columnSum gg J
  have qZero : qq 8=0 := congrArg (fun xs : List Nat => xs.getD 8 0) selected
  have qThree9 : qq 9=3 := congrArg (fun xs : List Nat => xs.getD 9 0) selected
  have qOne10 : qq 10=1 := congrArg (fun xs : List Nat => xs.getD 10 0) selected
  have qFive11 : qq 11=5 := congrArg (fun xs : List Nat => xs.getD 11 0) selected
  have qTwo12 : qq 12=2 := congrArg (fun xs : List Nat => xs.getD 12 0) selected
  have qThree13 : qq 13=3 := congrArg (fun xs : List Nat => xs.getD 13 0) selected
  obtain ⟨_eNine,_fFour,eLow9,eHigh9,fLow9,fHigh9,gLow9,gEighth⟩ := eighthZero qZero
  obtain ⟨_u,_v,_uBound,_uValue,_vBound,firstRows,secondRows⟩ := held.original_two
  have thirdRows := held.original_third
  have adE : Admissible J qe := canonical_admissible _ _ _ firstRows.1
  have adF : Admissible J qf := canonical_admissible _ _ _ secondRows.1
  have adG : Admissible J qg := canonical_admissible _ _ _ canG
  have first9 := thirteenFourOriginal[ng_cell] qe J 9 1 1 3
    adE (by omega) firstRows.2.2.2.1 eLow9 eHigh9
    ((firstRows.2.2.1 9 (by omega)).trans qThree9)
  have second9 := thirteenFourOriginal[ng_cell] qf J 9 0 1 (qe 9)
    adF (by omega) secondRows.2.2.2.1 fLow9 fHigh9
    (secondRows.2.2.1 9 (by omega))
  obtain ⟨eValue9,fValue9,eLow10,eHigh10,fLow10,fHigh10⟩ :=
    older_three_ninth (qe 9) (qf 9)
      (DecimalDigits.carry qe 10) (DecimalDigits.carry qe (J-10))
      (DecimalDigits.carry qf 10) (DecimalDigits.carry qf (J-10))
      first9 second9
  have first10 := thirteenFourOriginal[ng_cell] qe J 10 1 0 1
    adE (by omega) firstRows.2.2.2.1 eLow10 eHigh10
    ((firstRows.2.2.1 10 (by omega)).trans qOne10)
  have second10 := thirteenFourOriginal[ng_cell] qf J 10 1 1 (qe 10)
    adF (by omega) secondRows.2.2.2.1 fLow10 fHigh10
    (secondRows.2.2.1 10 (by omega))
  obtain ⟨eValue10,fValue10,eLow11,eHigh11,fLow11,fHigh11⟩ :=
    older_one_tenth (qe 10) (qf 10)
      (DecimalDigits.carry qe 11) (DecimalDigits.carry qe (J-11))
      (DecimalDigits.carry qf 11) (DecimalDigits.carry qf (J-11))
      first10 second10
  have first11 := thirteenFourOriginal[ng_cell] qe J 11 0 0 5
    adE (by omega) firstRows.2.2.2.1 eLow11 eHigh11
    ((firstRows.2.2.1 11 (by omega)).trans qFive11)
  have second11 := thirteenFourOriginal[ng_cell] qf J 11 1 1 (qe 11)
    adF (by omega) secondRows.2.2.2.1 fLow11 fHigh11
    (secondRows.2.2.1 11 (by omega))
  obtain ⟨eValue11,fValue11,eLow12,eHigh12,fLow12,fHigh12⟩ :=
    older_five_eleventh (qe 11) (qf 11)
      (DecimalDigits.carry qe 12) (DecimalDigits.carry qe (J-12))
      (DecimalDigits.carry qf 12) (DecimalDigits.carry qf (J-12))
      first11 second11
  have first12 := thirteenFourOriginal[ng_cell] qe J 12 0 1 2
    adE (by omega) firstRows.2.2.2.1 eLow12 eHigh12
    ((firstRows.2.2.1 12 (by omega)).trans qTwo12)
  have second12 := thirteenFourOriginal[ng_cell] qf J 12 1 1 (qe 12)
    adF (by omega) secondRows.2.2.2.1 fLow12 fHigh12
    (secondRows.2.2.1 12 (by omega))
  obtain ⟨eValue12,fValue12,eLow13,eHigh13,fLow13,fHigh13⟩ :=
    older_two_twelfth (qe 12) (qf 12)
      (DecimalDigits.carry qe 13) (DecimalDigits.carry qe (J-13))
      (DecimalDigits.carry qf 13) (DecimalDigits.carry qf (J-13))
      first12 second12
  have first13 := thirteenFourOriginal[ng_cell] qe J 13 1 0 3
    adE (by omega) firstRows.2.2.2.1 eLow13 eHigh13
    ((firstRows.2.2.1 13 (by omega)).trans qThree13)
  have second13 := thirteenFourOriginal[ng_cell] qf J 13 1 0 (qe 13)
    adF (by omega) secondRows.2.2.2.1 fLow13 fHigh13
    (secondRows.2.2.1 13 (by omega))
  obtain ⟨eValue13,fValue13,eLow14,eHigh14,fLow14,fHigh14⟩ :=
    older_three_thirteenth (qe 13) (qf 13)
      (DecimalDigits.carry qe 14) (DecimalDigits.carry qe (J-14))
      (DecimalDigits.carry qf 14) (DecimalDigits.carry qf (J-14))
      first13 second13
  have initial :
      (qg 7=9 ∧ qg 8=12 ∧ DecimalDigits.carry qg 9=1 ∧
        DecimalDigits.carry qg (J-9)=0) ∨
      (qg 7=14 ∧ qg 8=11 ∧ DecimalDigits.carry qg 9=1 ∧
        DecimalDigits.carry qg (J-9)=1) := by
    rcases gSeventh with low | high
    · rcases gEighth with first | second
      · exact Or.inl ⟨low.1,first.2.1,gLow9,first.2.2⟩
      · omega
    · rcases gEighth with first | second
      · omega
      · exact Or.inr ⟨high.1,second.2.1,gLow9,second.2.2⟩
  have third9 := thirteenFourOriginal[ng_cell] qg J 9
    (DecimalDigits.carry qg 9) (DecimalDigits.carry qg (J-9)) (qf 9)
    adG (by omega) thirdRows.2.2.2.1 rfl rfl
    (thirdRows.2.2.1 9 (by omega))
  rw [fValue9] at third9
  have third10 := thirteenFourOriginal[ng_cell] qg J 10
    (DecimalDigits.carry qg 10) (DecimalDigits.carry qg (J-10)) (qf 10)
    adG (by omega) thirdRows.2.2.2.1 rfl rfl
    (thirdRows.2.2.1 10 (by omega))
  rw [fValue10] at third10
  have third11 := thirteenFourOriginal[ng_cell] qg J 11
    (DecimalDigits.carry qg 11) (DecimalDigits.carry qg (J-11)) (qf 11)
    adG (by omega) thirdRows.2.2.2.1 rfl rfl
    (thirdRows.2.2.1 11 (by omega))
  rw [fValue11] at third11
  have third12 := thirteenFourOriginal[ng_cell] qg J 12
    (DecimalDigits.carry qg 12) (DecimalDigits.carry qg (J-12)) (qf 12)
    adG (by omega) thirdRows.2.2.2.1 rfl rfl
    (thirdRows.2.2.1 12 (by omega))
  rw [fValue12] at third12
  have third13 := thirteenFourOriginal[ng_cell] qg J 13
    (DecimalDigits.carry qg 13) (DecimalDigits.carry qg (J-13)) (qf 13)
    adG (by omega) thirdRows.2.2.2.1 rfl rfl
    (thirdRows.2.2.1 13 (by omega))
  rw [fValue13] at third13
  have terminalPorts := older_trace_terminal qg (DecimalDigits.carry qg)
    (fun i => DecimalDigits.carry qg (J-i))
    initial third9 third10 third11 third12 third13
  have eValues : [qe 9,qe 10,qe 11,qe 12,qe 13]=[11,0,2,11,1] := by
    rw [eValue9,eValue10,eValue11,eValue12,eValue13]
  have fValues : [qf 9,qf 10,qf 11,qf 12,qf 13]=[15,9,10,15,0] := by
    rw [fValue9,fValue10,fValue11,fValue12,fValue13]
  have g0 : qg 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) wordEight
  have g1 : qg 1=6 := congrArg (fun xs : List Nat => xs.getD 1 0) wordEight
  have g2 : qg 2=9 := congrArg (fun xs : List Nat => xs.getD 2 0) wordEight
  have g3 : qg 3=11 := congrArg (fun xs : List Nat => xs.getD 3 0) wordEight
  have g4 : qg 4=9 := congrArg (fun xs : List Nat => xs.getD 4 0) wordEight
  have g5 : qg 5=4 := congrArg (fun xs : List Nat => xs.getD 5 0) wordEight
  have g6 : qg 6=1 := congrArg (fun xs : List Nat => xs.getD 6 0) wordEight
  have allWords : wordPrefix qg 14=
      [1,6,9,11,9,4,1,qg 7,qg 8,qg 9,qg 10,qg 11,qg 12,qg 13] := by
    change [qg 0,qg 1,qg 2,qg 3,qg 4,qg 5,qg 6,qg 7,qg 8,qg 9,qg 10,qg 11,qg 12,qg 13]=_
    rw [g0,g1,g2,g3,g4,g5,g6]
  refine ⟨retained,ee,ff,gg,held,roomJ,late,canG,eValues,fValues,
    eLow14,eHigh14,fLow14,fHigh14,?_⟩
  rcases terminalPorts with first | second | third
  · obtain ⟨g7,g8,g9,g10,g11,g12,g13,low14,high14⟩ := first
    exact Or.inl ⟨by rw [allWords,g7,g8,g9,g10,g11,g12,g13],low14,high14⟩
  · obtain ⟨g7,g8,g9,g10,g11,g12,g13,low14,high14⟩ := second
    exact Or.inr (Or.inl ⟨by rw [allWords,g7,g8,g9,g10,g11,g12,g13],low14,high14⟩)
  · obtain ⟨g7,g8,g9,g10,g11,g12,g13,low14,high14⟩ := third
    exact Or.inr (Or.inr ⟨by rw [allWords,g7,g8,g9,g10,g11,g12,g13],low14,high14⟩)

#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTraceEarlierPorts.refine_supplied_fourteen_accepting_trace_earlier_ports

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTraceEarlierPorts
