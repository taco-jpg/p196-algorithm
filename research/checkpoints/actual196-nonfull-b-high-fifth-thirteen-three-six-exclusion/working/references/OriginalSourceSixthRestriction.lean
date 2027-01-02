import P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalRankRefinement
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthSixthWindow
import Lean.PrivateName

/-!
SOURCE_ONLY_UNCOMPILED.
The complete original terminal-rank result stays first. The actual upstream
e6/e7/e8 maps and the same growing e9 row then remove three of its four
profiles. Every reflected inlet is the carry of that supplied row.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceSixthRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalRankRefinement
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSixthWindow
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

macro "highSourceOriginal[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let owner := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

macro "highSourceGrowing[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.GrowingNineFiniteBoundary
  let owner := `P196.Actual196NongrowthAdjacency.GrowingNineFiniteBoundary
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem prefix_seven (q : Nat → Nat) :
    wordPrefix q 7=[q 0,q 1,q 2,q 3,q 4,q 5,q 6] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem coupled_sixth_window
    (Q q E F G e f g el er fl fr gl gr ea eb fa fb ga gb w wn A : Nat)
    (choices : Q=7 ∨ Q=8 ∨ Q=16 ∨ Q=17)
    (first5 : highSourceOriginal[NgCell] E 1 1 Q el er)
    (second5 : highSourceOriginal[NgCell] F 0 0 E fl fr)
    (third5 : highSourceOriginal[NgCell] G 1 0 F gl gr)
    (first6 : highSourceOriginal[NgCell] e el er q ea eb)
    (second6 : highSourceOriginal[NgCell] f fl fr e fa fb)
    (third6 : highSourceOriginal[NgCell] g gl gr f ga gb)
    (remaining : ((G=2 ∨ G=3) ∧ g=9) ∨ (G=4 ∧ (g=1 ∨ g=2)))
    (wBit : w≤1) (wnBit : wn≤1) (reverse : w=(q+wn)/10)
    (grow : A=(q+(Q+1)/10)%10+(Q+w)%10)
    (lower : 9≤A) (upper : A≤14) :
    Q=17 ∧ G=4 ∧ g=1 ∧ 10≤q ∧ q≤15 := by
  obtain ⟨_e5Bound,_elBit,erBit,e5Low,e5High,e5Balance⟩ := first5
  obtain ⟨_f5Bound,_flBit,frBit,f5Low,f5High,f5Balance⟩ := second5
  obtain ⟨_g5Bound,_glBit,grBit,g5Low,g5High,g5Balance⟩ := third5
  obtain ⟨_e6Bound,_eaBit,ebBit,e6Low,e6High,e6Balance⟩ := first6
  obtain ⟨_f6Bound,_faBit,fbBit,f6Low,f6High,f6Balance⟩ := second6
  obtain ⟨_g6Bound,_gaBit,gbBit,g6Low,g6High,g6Balance⟩ := third6
  have wCases : w=0 ∨ w=1 := by omega
  rcases choices with seven | eight | sixteen | seventeen
  · have initial : E=13 ∧ F=6 ∧ G=2 ∧
        el=1 ∧ er=0 ∧ fl=0 ∧ fr=1 ∧ gl=0 ∧ gr=1 := by omega
    obtain ⟨e5,f5,g5,elOne,erZero,flZero,frOne,glZero,grOne⟩ := initial
    have gNine : g=9 := by rcases remaining with high | low <;> omega
    have qNine : q=9 := by omega
    rcases wCases with wZero | wOne
    · rw [seven,qNine,wZero] at grow
      change A=16 at grow
      omega
    · rw [seven,qNine,wOne] at grow
      change A=17 at grow
      omega
  · have initial : E=13 ∧ F=6 ∧ G=2 ∧
        el=1 ∧ er=1 ∧ fl=0 ∧ fr=1 ∧ gl=0 ∧ gr=1 := by omega
    obtain ⟨e5,f5,g5,elOne,erOne,flZero,frOne,glZero,grOne⟩ := initial
    have gNine : g=9 := by rcases remaining with high | low <;> omega
    have qZero : q=0 := by omega
    have wZero : w=0 := by omega
    rw [eight,qZero,wZero] at grow
    change A=8 at grow
    omega
  · have initial : E=17 ∧ F=8 ∧ G=3 ∧
        el=1 ∧ er=1 ∧ fl=0 ∧ fr=1 ∧ gl=0 ∧ gr=1 := by omega
    obtain ⟨e5,f5,g5,elOne,erOne,flZero,frOne,glZero,grOne⟩ := initial
    have gNine : g=9 := by rcases remaining with high | low <;> omega
    have qZero : q=0 := by omega
    have wZero : w=0 := by omega
    rw [sixteen,qZero,wZero] at grow
    change A=7 at grow
    omega
  · have initial : E=18 ∧ F=9 ∧ G=4 ∧
        el=1 ∧ er=0 ∧ fl=0 ∧ fr=0 ∧ gl=0 ∧ gr=0 := by
      rcases remaining with high | low <;> omega
    obtain ⟨e5,f5,g5,elOne,erZero,flZero,frZero,glZero,grZero⟩ := initial
    have gCases : g=1 ∨ g=2 := by
      rcases remaining with high | low
      · omega
      · exact low.2
    have gOne : g=1 := by
      rcases gCases with one | two
      · exact one
      · have qCases : q=9 ∨ q=17 ∨ q=18 := by omega
        rcases qCases with nine | high | eighteen
        · rcases wCases with wZero | wOne
          · rw [seventeen,nine,wZero] at grow
            change A=7 at grow
            omega
          · rw [seventeen,nine,wOne] at grow
            change A=8 at grow
            omega
        · have wOne : w=1 := by omega
          rw [seventeen,high,wOne] at grow
          change A=16 at grow
          omega
        · have wOne : w=1 := by omega
          rw [seventeen,eighteen,wOne] at grow
          change A=17 at grow
          omega
    have qBounds : 9≤q ∧ q≤16 := by omega
    have qNotNine : q≠9 := by
      intro nine
      rcases wCases with wZero | wOne
      · rw [seventeen,nine,wZero] at grow
        change A=7 at grow
        omega
      · rw [seventeen,nine,wOne] at grow
        change A=8 at grow
        omega
    have qNotSixteen : q≠16 := by
      intro sixteen
      have wOne : w=1 := by omega
      rw [seventeen,sixteen,wOne] at grow
      change A=15 at grow
      omega
    exact ⟨seventeen,g5,gOne,by omega,by omega⟩

theorem supplied_nonfull_B_high_fifth_source_sixth_restriction
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1) :
    NonfullBSixthHistory t L m d e f g u v ∧
    LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9 ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      7≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      ∃ C, wordPrefix (columnSum gg J) 6=[1,6,9,11,9,C] ∧
        (C=2 ∨ C=3 ∨ C=4 ∨ C=9) ∧
        (((C=2 ∨ C=3) ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=1 ∧ 9≤columnSum gg J 6 ∧
            (columnSum gg J 6=9 ∨ 14≤columnSum gg J 6)) ∨
          (C=4 ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤2) ∨
          (C=9 ∧ DecimalDigits.carry (columnSum gg J) 6=1 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤1)) ∧
        wordPrefix (columnSum gg J) 7=[1,6,9,11,9,C,columnSum gg J 6] ∧
        (((C=2 ∨ C=3) ∧ columnSum gg J 6=9) ∨
          (C=4 ∧ (columnSum gg J 6=1 ∨ columnSum gg J 6=2))) ∧
        C=4 ∧ columnSum gg J 6=1 ∧
        columnSum e9 J 5=17 ∧ 12≤columnSum e9 J 6 ∧ columnSum e9 J 6≤15 ∧
        columnSum v (L-2) 5=17 ∧
        wordPrefix (columnSum e9 J) 7=[10,12,18,11,17,17,columnSum e9 J 6] := by
  obtain ⟨_sixthHeld,_earlierHeld,ee,ff,gg,held,roomJ,late,canG,
    C,word6,choicesC,ports,word7,survivors⟩ :=
    supplied_nonfull_B_high_fifth_terminal_rank_refinement
      t L m J b j d e f g u v e6 e7 e8 e9
      sixth earlier largeRow bOne jZero kOne
  have terminal := earlier.previous.previous
  have low := terminal.previous.previous.previous.previous
  have rows := low.previous
  let qq := columnSum e9 J
  let qe := columnSum ee J
  let qf := columnSum ff J
  let qg := columnSum gg J
  let qa := columnSum e8 (L-2)
  have upstream := supplied_nonfull_B_k_one_source_sixth_window
    t L m J b j d e f g u v e6 e7 e8 e9 sixth low bOne jZero kOne
  obtain ⟨_sixthAgain,_lowHeld,_eLow6,_fLow6,_fHigh6,_aLow6,_aHigh6,
    aLower,aUpper,oldProfiles,highWindow⟩ := upstream
  obtain ⟨_u,_v,_uBound,_uValue,_vBound,firstRows,secondRows⟩ :=
    held.original_two
  have thirdRows := held.original_third
  have adQ : Admissible J qq := canonical_admissible _ _ _ rows.fourth.earlier
  have adE : Admissible J qe := canonical_admissible _ _ _ firstRows.1
  have adF : Admissible J qf := canonical_admissible _ _ _ secondRows.1
  have adG : Admissible J qg := canonical_admissible _ _ _ canG
  obtain ⟨_dHeld,_bHeld,_nHeld,_currentChoices,eFifth,_fFifth,_gFifth,
    eLow5,fLow5,fHigh5,_gLow4,_gHigh4,gLow5,gHigh5⟩ := held.third_nine rfl
  have q4 : qq 4=17 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) held.current_prefix
  have cellFour := highSourceOriginal[ng_cell] qe J 4 0 1 17
    adE (by omega) firstRows.2.2.2.1
    held.first_ports.2.2.1 held.first_ports.2.2.2
    ((firstRows.2.2.1 4 (by omega)).trans q4)
  have eHigh5 : DecimalDigits.carry qe (J-5)=1 := by
    obtain ⟨_bound,_lowBit,_highBit,_ordinary,_reverse,balance⟩ := cellFour
    rw [eFifth,eLow5] at balance
    omega
  have first5 := highSourceOriginal[ng_cell] qe J 5 1 1 (qq 5)
    adE (by omega) firstRows.2.2.2.1 eLow5 eHigh5
    (firstRows.2.2.1 5 (by omega))
  have second5 := highSourceOriginal[ng_cell] qf J 5 0 0 (qe 5)
    adF (by omega) secondRows.2.2.2.1 fLow5 fHigh5
    (secondRows.2.2.1 5 (by omega))
  have third5 := highSourceOriginal[ng_cell] qg J 5 1 0 (qf 5)
    adG (by omega) thirdRows.2.2.2.1 gLow5 gHigh5
    (thirdRows.2.2.1 5 (by omega))
  have first6 := highSourceOriginal[ng_cell] qe J 6
    (DecimalDigits.carry qe 6) (DecimalDigits.carry qe (J-6)) (qq 6)
    adE (by omega) firstRows.2.2.2.1 rfl rfl
    (firstRows.2.2.1 6 (by omega))
  have second6 := highSourceOriginal[ng_cell] qf J 6
    (DecimalDigits.carry qf 6) (DecimalDigits.carry qf (J-6)) (qe 6)
    adF (by omega) secondRows.2.2.2.1 rfl rfl
    (secondRows.2.2.1 6 (by omega))
  have third6 := highSourceOriginal[ng_cell] qg J 6
    (DecimalDigits.carry qg 6) (DecimalDigits.carry qg (J-6)) (qf 6)
    adG (by omega) thirdRows.2.2.2.1 rfl rfl
    (thirdRows.2.2.1 6 (by omega))
  have originalSixth := supplied_nonfull_B_one_zero_source_sixth
    t L m J b j d e f g u v e6 e7 e8 e9 sixth low bOne jZero
  have sourceBit := low.source_reflected_five_bit
  have choices : qq 5=7 ∨ qq 5=8 ∨ qq 5=16 ∨ qq 5=17 := by
    rw [kOne] at originalSixth
    omega
  have qHigh4 : DecimalDigits.carry qq (J-4)=1 := by
    have previous := low.source_fifth
    rw [bOne,jZero,kOne] at previous
    change qq 4=6+1+1*0+1+9*DecimalDigits.carry qq (J-4) at previous
    omega
  have qLow5 : DecimalDigits.carry qq 5=1 := low.source_lower_five.trans qHigh4
  have qLow6 : DecimalDigits.carry qq 6=(qq 5+1)/10 := by
    change (qq 5+DecimalDigits.carry qq 5)/10=(qq 5+1)/10
    rw [qLow5]
  have wBit := carry_bounded qq J adQ.2.2.1 (J-6) (by omega)
  have wnBit := carry_bounded qq J adQ.2.2.1 (J-7) (by omega)
  have qReverse := (folded_carry_transition qq J 6
    (by omega) adQ.2.2.2.1).2
  rw [show J-1-6=J-7 by omega] at qReverse
  have grow6 := highSourceGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step
    rows.fourth.mode rows.fourth.columns 6 (by omega) (by omega)
  change qa 6=(qq 6+DecimalDigits.carry qq 6)%10+
    (qq 5+DecimalDigits.carry qq (J-6))%10 at grow6
  rw [qLow6] at grow6
  have g5 : qg 5=C := congrArg (fun xs : List Nat => xs.getD 5 0) word6
  have remaining : ((qg 5=2 ∨ qg 5=3) ∧ qg 6=9) ∨
      (qg 5=4 ∧ (qg 6=1 ∨ qg 6=2)) := by
    simpa only [g5] using survivors
  obtain ⟨qSeventeen,gFour,gOne,qLower,qUpper⟩ := coupled_sixth_window
    (qq 5) (qq 6) (qe 5) (qf 5) (qg 5) (qe 6) (qf 6) (qg 6)
    (DecimalDigits.carry qe 6) (DecimalDigits.carry qe (J-6))
    (DecimalDigits.carry qf 6) (DecimalDigits.carry qf (J-6))
    (DecimalDigits.carry qg 6) (DecimalDigits.carry qg (J-6))
    (DecimalDigits.carry qe 7) (DecimalDigits.carry qe (J-7))
    (DecimalDigits.carry qf 7) (DecimalDigits.carry qf (J-7))
    (DecimalDigits.carry qg 7) (DecimalDigits.carry qg (J-7))
    (DecimalDigits.carry qq (J-6)) (DecimalDigits.carry qq (J-7)) (qa 6)
    choices first5 second5 third5 first6 second6 third6 remaining
    wBit wnBit qReverse grow6 aLower aUpper
  have qHigh5 : DecimalDigits.carry qq (J-5)=1 := by
    have previousReverse := (folded_carry_transition qq J 5
      (by omega) adQ.2.2.2.1).2
    rw [show J-1-5=J-6 by omega,qSeventeen] at previousReverse
    omega
  have grow5 := highSourceGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step
    rows.fourth.mode rows.fourth.columns 5 (by omega) (by omega)
  change qa 5=(qq 5+DecimalDigits.carry qq 5)%10+
    (qq 4+DecimalDigits.carry qq (J-5))%10 at grow5
  rw [qSeventeen,qLow5,q4,qHigh5] at grow5
  have aSixteen : qa 5=16 := grow5
  have vSeventeen : columnSum v (L-2) 5=17 := by
    rcases oldProfiles with eight | seventeen
    · have aFifteen := eight.2.2.2.1
      omega
    · exact seventeen.1
  have aStrong : 11≤qa 6 := highWindow vSeventeen
  have qHigh6 : DecimalDigits.carry qq (J-6)=1 := by omega
  have qNotTen : qq 6≠10 := by
    intro ten
    rw [qSeventeen,qHigh6,ten] at grow6
    change qa 6=9 at grow6
    omega
  have qNotEleven : qq 6≠11 := by
    intro eleven
    rw [qSeventeen,qHigh6,eleven] at grow6
    change qa 6=10 at grow6
    omega
  have finalLower : 12≤qq 6 := by omega
  have cFour : C=4 := by omega
  have q0 : qq 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) held.current_prefix
  have q1 : qq 1=12 := congrArg (fun xs : List Nat => xs.getD 1 0) held.current_prefix
  have q2 : qq 2=18 := congrArg (fun xs : List Nat => xs.getD 2 0) held.current_prefix
  have q3 : qq 3=11 := congrArg (fun xs : List Nat => xs.getD 3 0) held.current_prefix
  refine ⟨sixth,earlier,ee,ff,gg,held,roomJ,late,canG,C,
    word6,choicesC,ports,word7,survivors,cFour,gOne,qSeventeen,
    finalLower,qUpper,vSeventeen,?_⟩
  change wordPrefix qq 7=[10,12,18,11,17,17,qq 6]
  rw [prefix_seven,q0,q1,q2,q3,q4,qSeventeen]

#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceSixthRestriction.supplied_nonfull_B_high_fifth_source_sixth_restriction

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceSixthRestriction
