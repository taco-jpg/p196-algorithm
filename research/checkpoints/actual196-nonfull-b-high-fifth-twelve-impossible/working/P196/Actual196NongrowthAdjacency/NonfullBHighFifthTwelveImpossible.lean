import P196.Actual196NongrowthAdjacency.NonfullBHighFifthSixthWindow
import P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine
import Lean.PrivateName

/-!
SOURCE_ONLY_UNCOMPILED.
The actual q5=17, q6=12 arm contradicts the SAME growing q-to-A map.
Both possible next reflected bits are retained. No inverse rank, terminal
ancestry, largeRow=12, added room, or replacement predecessor is used.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthTwelveImpossible

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSixthWindow
open P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

macro "twelveOriginal[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let owner := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

macro "twelveGrowing[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.GrowingNineFiniteBoundary
  let owner := `P196.Actual196NongrowthAdjacency.GrowingNineFiniteBoundary
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

macro "twelveGrammar[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem grammar_after_nine_bounds
    (n : Nat) (z : List Nat)
    (member : z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10)
    (nine : z.getD 0 0=9) :
    4≤z.getD 1 0 ∧ z.getD 1 0≤9 := by
  cases n with
  | zero =>
    change z ∈ [[7,2]] at member
    have word := List.mem_singleton.mp member
    have seven : z.getD 0 0=7 := by rw [word]
    omega
  | succ k =>
    simp only [ZeroGapBSecond.language,ZeroGapBSecond.edges,
      List.flatMap_cons,List.flatMap_nil,List.append_nil] at member
    rcases List.mem_append.mp member with four | nineBranch
    · obtain ⟨tail,_memberTail,wordTail⟩ := List.mem_map.mp four
      have fourValue : z.getD 0 0=4 := by rw [←wordTail]
      omega
    · obtain ⟨tail,memberTail,wordTail⟩ := List.mem_map.mp nineBranch
      have tailChoices := twelveGrammar[grammar_ten_state_following] k tail memberTail
      rw [←wordTail]
      change 4≤tail.getD 0 0 ∧ tail.getD 0 0≤9
      rcases tailChoices with h | h | h <;> constructor <;> omega

theorem supplied_nonfull_B_low_fifth_eighth_bounds
    (t L m : Nat) (d e f g u v : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (lowFifth : columnSum v (L-2) 4=
      1+9*DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) :
    4≤columnSum f L 7 ∧ columnSum f L 7≤9 := by
  have fifth := sixth.previous.previous
  have fourth := fifth.previous.previous
  have original := fourth.previous.1
  let qt := columnSum f L
  have sixthNine := supplied_nonfull_B_second_sixth_nine t L m d e f g u v sixth
  have seventhNine := (supplied_nonfull_B_low_fifth_seventh_nine
    t L m d e f g u v sixth lowFifth).2.2
  obtain ⟨word,member,wordF⟩ := original.second_language
  have wordOne : word.getD 1 0=9 := by
    have value := ZeroGapBWhole.prefix_value qt (m+4) (2::17::word)
      wordF 3 (by have := original.gap; omega)
    change qt 3=word.getD 1 0 at value
    exact value.symm.trans fifth.second_fourth
  have wordTwo : word.getD 2 0=9 := by
    have value := ZeroGapBWhole.prefix_value qt (m+4) (2::17::word)
      wordF 4 (by have := original.gap; omega)
    change qt 4=word.getD 2 0 at value
    exact value.symm.trans sixth.second_fifth
  have wordThree : word.getD 3 0=9 := by
    have value := ZeroGapBWhole.prefix_value qt (m+4) (2::17::word)
      wordF 5 (by have := original.gap; omega)
    change qt 5=word.getD 3 0 at value
    exact value.symm.trans sixthNine
  obtain ⟨n,z,_length,memberZ,wordZ⟩ := twelveGrammar[grammar_after_three_nines_tail]
    m word original.gap member wordOne wordTwo wordThree
  have value6 := ZeroGapBWhole.prefix_value qt (m+4) (2::17::word)
    wordF 6 (by have := original.gap; omega)
  have value7 := ZeroGapBWhole.prefix_value qt (m+4) (2::17::word)
    wordF 7 (by have := original.gap; omega)
  change qt 6=word.getD 4 0 at value6
  change qt 7=word.getD 5 0 at value7
  rw [wordZ] at value6 value7
  have head6 : qt 6=z.getD 0 0 := value6
  have head7 : qt 7=z.getD 1 0 := value7
  have headNine : z.getD 0 0=9 := head6.symm.trans seventhNine
  have bounds := grammar_after_nine_bounds n z memberZ headNine
  change 4≤qt 7 ∧ qt 7≤9
  rw [head7]
  exact bounds

private theorem twelve_first_ports
    (G U V E F gl gr el er fl fr al ar s un vn : Nat)
    (uBound : U≤18) (vBound : V≤18)
    (sBit : s≤1) (unBit : un≤1) (vnBit : vn≤1)
    (uReverse : 1=(U+un)/10) (vReverse : s=(V+vn)/10)
    (uEmission : G=U%10)
    (vEmission : U=(V+1)%10+(17+s)%10)
    (gCell : twelveOriginal[NgCell] G 1 0 9 gl gr)
    (first : twelveOriginal[NgCell] E 0 1 V el er)
    (second : twelveOriginal[NgCell] F 1 0 E fl fr)
    (third : twelveOriginal[NgCell] 11 1 1 F al ar) :
    G=9 ∧ U=9 ∧ V=1 ∧ E=10 ∧ F=4 ∧
    gl=1 ∧ gr=0 ∧ el=1 ∧ er=1 ∧ fl=0 ∧ fr=1 ∧
    al=1 ∧ ar=1 ∧ s=0 ∧ un=1 := by
  obtain ⟨gBound,glBit,grBit,gLow,gHigh,gBalance⟩ := gCell
  obtain ⟨eBound,elBit,erBit,eLow,eHigh,eBalance⟩ := first
  obtain ⟨fBound,flBit,frBit,fLow,fHigh,fBalance⟩ := second
  obtain ⟨_aBound,alBit,arBit,aLow,aHigh,aBalance⟩ := third
  have fRange : 3≤F ∧ F≤4 := by constructor <;> omega
  have eRange : 7≤E ∧ E≤10 := by constructor <;> omega
  have vCases : V=0 ∨ V=1 ∨ V=9 := by omega
  have uCases : U=9 ∨ U=14 := by omega
  have vOne : V=1 := by omega
  refine ⟨?_,?_,vOne,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private theorem twelve_second_large
    (T G U V E F A gl gr el er fl fr al ar s un vn : Nat)
    (tLower : 4≤T) (tUpper : T≤9)
    (uBound : U≤18) (vBound : V≤18)
    (sBit : s≤1) (unBit : un≤1) (vnBit : vn≤1)
    (uReverse : 1=(U+un)/10) (vReverse : s=(V+vn)/10)
    (uEmission : G=U%10)
    (vEmission : U=V%10+(1+s)%10)
    (gCell : twelveOriginal[NgCell] G 1 0 T gl gr)
    (first : twelveOriginal[NgCell] E 1 1 V el er)
    (second : twelveOriginal[NgCell] F 0 1 E fl fr)
    (third : twelveOriginal[NgCell] A 1 1 F al ar) :
    17≤A := by
  obtain ⟨gBound,glBit,grBit,gLow,gHigh,gBalance⟩ := gCell
  obtain ⟨eBound,elBit,erBit,eLow,eHigh,eBalance⟩ := first
  obtain ⟨fBound,flBit,frBit,fLow,fHigh,fBalance⟩ := second
  obtain ⟨aBound,alBit,arBit,aLow,aHigh,aBalance⟩ := third
  have uSmall : U≤11 := by omega
  have uCases : U=9 ∨ U=11 := by omega
  have vCases : V=8 ∨ V=9 ∨ V=17 := by omega
  have eUpper : E≤17 := by omega
  have vSmallCases : V=8 ∨ V=9 := by omega
  omega

theorem supplied_nonfull_B_high_fifth_twelve_impossible
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneFifthEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (qSeventeen : columnSum e9 J 5=17)
    (qTwelve : columnSum e9 J 6=12) : False := by
  have fifth := sixth.previous.previous
  have fourth := fifth.previous.previous
  have original := fourth.previous.1
  have wide : 17≤L := by
    have := original.gap
    have := original.width_bound
    omega
  have rows := earlier.previous
  let qt := columnSum f L
  let qg := columnSum g L
  let qu := columnSum u (L-1)
  let qv := columnSum v (L-2)
  let qe := columnSum e6 (L-2)
  let qf := columnSum e7 (L-2)
  let qa := columnSum e8 (L-2)
  let qq := columnSum e9 J
  let r := DecimalDigits.carry qq (J-4)
  have adG : Admissible L qg := canonical_admissible _ _ _ original.third
  have adU : Admissible (L-1) qu := canonical_admissible _ _ _ original.fourth
  have adV : Admissible (L-2) qv := canonical_admissible _ _ _ original.fifth
  have adE : Admissible (L-2) qe := canonical_admissible _ _ _ rows.first
  have adF : Admissible (L-2) qf := canonical_admissible _ _ _ rows.second
  have adA : Admissible (L-2) qa := canonical_admissible _ _ _ rows.third
  have adQ : Admissible J qq := canonical_admissible _ _ _ rows.fourth.earlier
  have roomQ : 8≤J := by
    have width := rows.fourth.width_step
    omega
  obtain ⟨_sixthHeld,_earlierHeld,eLow6,fLow6,fHigh6,aLow6,aHigh6,
    _aLower,_aUpper,profiles,_highWindow⟩ :=
    supplied_nonfull_B_k_one_source_sixth_window
      t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier bOne jZero kOne
  have q4 : qq 4=8+9*r := by
    have previous := earlier.source_fifth
    rw [bOne,jZero,kOne] at previous
    change qq 4=6+1+1*0+1+9*r at previous
    omega
  have qLow5 : DecimalDigits.carry qq 5=r := earlier.source_lower_five
  have rBit : r<2 := earlier.source_reflected_four_bit
  have wBit := carry_bounded qq J adQ.2.2.1 (J-6) (by omega)
  have wnBit := carry_bounded qq J adQ.2.2.1 (J-7) (by omega)
  have reverse5 := (folded_carry_transition qq J 5
    (by omega) adQ.2.2.2.1).2
  rw [show J-1-5=J-6 by omega,qSeventeen] at reverse5
  have qHigh5 : DecimalDigits.carry qq (J-5)=1 := by omega
  have grow5 := twelveGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step
    rows.fourth.mode rows.fourth.columns 5 (by omega) (by omega)
  change qa 5=(qq 5+DecimalDigits.carry qq 5)%10+
    (qq 4+DecimalDigits.carry qq (J-5))%10 at grow5
  rw [qSeventeen,qLow5,q4,qHigh5] at grow5
  have aSixteen : qa 5=16 := by
    have rCases : r=0 ∨ r=1 := by omega
    rcases rCases with zero | one
    · rw [zero] at grow5
      change qa 5=16 at grow5
      exact grow5
    · rw [one] at grow5
      change qa 5=16 at grow5
      exact grow5
  have vSeventeen : qv 5=17 := by
    rcases profiles with eight | seventeen
    · have aFifteen := eight.2.2.2.1
      omega
    · exact seventeen.1
  have eHigh6 : DecimalDigits.carry qe (L-2-6)=1 := by
    rcases profiles with eight | seventeen
    · omega
    · exact seventeen.2.2.2.2
  have qLow6 : DecimalDigits.carry qq 6=1 := by
    change (qq 5+DecimalDigits.carry qq 5)/10=1
    rw [qSeventeen,qLow5]
    omega
  have reverse6 := (folded_carry_transition qq J 6
    (by omega) adQ.2.2.2.1).2
  rw [show J-1-6=J-7 by omega,qTwelve] at reverse6
  have qHigh6 : DecimalDigits.carry qq (J-6)=1 := by omega
  have grow6 := twelveGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step
    rows.fourth.mode rows.fourth.columns 6 (by omega) (by omega)
  change qa 6=(qq 6+DecimalDigits.carry qq 6)%10+
    (qq 5+DecimalDigits.carry qq (J-6))%10 at grow6
  rw [qTwelve,qLow6,qSeventeen,qHigh6] at grow6
  have aEleven : qa 6=11 := grow6
  have first6 := twelveOriginal[ng_cell] qe (L-2) 6 0 1 (qv 6)
    adE (by omega) rows.first_mode eLow6 eHigh6
    (rows.first_columns 6 (by omega))
  have second6 := twelveOriginal[ng_cell] qf (L-2) 6 1 0 (qe 6)
    adF (by omega) rows.second_mode fLow6 fHigh6
    (rows.second_columns 6 (by omega))
  have third6 := twelveOriginal[ng_cell] qa (L-2) 6 1 1 (qf 6)
    adA (by omega) rows.third_mode aLow6 aHigh6
    (rows.third_columns 6 (by omega))
  rw [aEleven] at third6
  have secondNine := supplied_nonfull_B_second_sixth_nine t L m d e f g u v sixth
  have lowFifth : qv 4=1+9*DecimalDigits.carry qv (L-2-4) := by
    simpa only [jZero,Nat.mul_zero,Nat.add_zero] using earlier.current_fifth
  obtain ⟨_gFive,uFive,gLow6,gHigh6,uLow6,uHigh6,
    vSixth,vLow6,_values⟩ :=
    supplied_nonfull_B_low_fifth_sixth_ports
      t L m d e f g u v sixth secondNine lowFifth
  have fSixNine : qt 6=9 := (supplied_nonfull_B_low_fifth_seventh_nine
    t L m d e f g u v sixth lowFifth).2.2
  have fSevenBounds := supplied_nonfull_B_low_fifth_eighth_bounds
    t L m d e f g u v sixth lowFifth
  have vUpper5 : DecimalDigits.carry qv (L-2-5)=1 := by omega
  have vLow6One : DecimalDigits.carry qv 6=1 := vLow6.trans vUpper5
  have gCell6 := twelveOriginal[ng_cell] qg L 6 1 0 9
    adG (by omega) original.third_mode gLow6 gHigh6
    ((original.third_columns 6 (by omega)).trans fSixNine)
  have growU6 := twelveGrowing[growing_row]
    (L-1) L qu qg adU (by omega) original.fourth_mode
    original.fourth_columns 6 (by omega) (by omega)
  change qg 6=(qu 6+DecimalDigits.carry qu 6)%10+
    (qu 5+DecimalDigits.carry qu (L-1-6))%10 at growU6
  rw [uLow6,uFive,uHigh6] at growU6
  change qg 6=qu 6%10 at growU6
  have growV6 := twelveGrowing[growing_row]
    (L-2) (L-1) qv qu adV (by omega) original.fifth_mode
    original.fifth_columns 6 (by omega) (by omega)
  change qu 6=(qv 6+DecimalDigits.carry qv 6)%10+
    (qv 5+DecimalDigits.carry qv (L-2-6))%10 at growV6
  rw [vLow6One,vSeventeen] at growV6
  have uReverse6 := (folded_carry_transition qu (L-1) 6
    (by omega) adU.2.2.2.1).2
  rw [uHigh6,show L-1-1-6=L-1-7 by omega] at uReverse6
  have vReverse6 := (folded_carry_transition qv (L-2) 6
    (by omega) adV.2.2.2.1).2
  rw [show L-2-1-6=L-2-7 by omega] at vReverse6
  have vBit6 := carry_bounded qv (L-2) adV.2.2.1 (L-2-6) (by omega)
  have uBit7 := carry_bounded qu (L-1) adU.2.2.1 (L-1-7) (by omega)
  have vBit7 := carry_bounded qv (L-2) adV.2.2.1 (L-2-7) (by omega)
  obtain ⟨gNine,uNine,vOne,_eTen,_fFour,gLow7,gHigh7,
    eLow7,eHigh7,fLow7,fHigh7,aLow7,aHigh7,_vHigh6Zero,uHigh7⟩ :=
    twelve_first_ports
      (qg 6) (qu 6) (qv 6) (qe 6) (qf 6)
      (DecimalDigits.carry qg 7) (DecimalDigits.carry qg (L-7))
      (DecimalDigits.carry qe 7) (DecimalDigits.carry qe (L-2-7))
      (DecimalDigits.carry qf 7) (DecimalDigits.carry qf (L-2-7))
      (DecimalDigits.carry qa 7) (DecimalDigits.carry qa (L-2-7))
      (DecimalDigits.carry qv (L-2-6))
      (DecimalDigits.carry qu (L-1-7)) (DecimalDigits.carry qv (L-2-7))
      (adU.2.2.1 6 (by omega)) (adV.2.2.1 6 (by omega))
      vBit6 uBit7 vBit7 uReverse6 vReverse6 growU6 growV6
      gCell6 first6 second6 third6
  have uLow7 : DecimalDigits.carry qu 7=0 := by
    change (qu 6+DecimalDigits.carry qu 6)/10=0
    rw [uNine,uLow6]
  have vLow7 : DecimalDigits.carry qv 7=0 := by
    change (qv 6+DecimalDigits.carry qv 6)/10=0
    rw [vOne,vLow6One]
  have growU7 := twelveGrowing[growing_row]
    (L-1) L qu qg adU (by omega) original.fourth_mode
    original.fourth_columns 7 (by omega) (by omega)
  change qg 7=(qu 7+DecimalDigits.carry qu 7)%10+
    (qu 6+DecimalDigits.carry qu (L-1-7))%10 at growU7
  rw [uLow7,uNine,uHigh7] at growU7
  change qg 7=qu 7%10 at growU7
  have growV7 := twelveGrowing[growing_row]
    (L-2) (L-1) qv qu adV (by omega) original.fifth_mode
    original.fifth_columns 7 (by omega) (by omega)
  change qu 7=(qv 7+DecimalDigits.carry qv 7)%10+
    (qv 6+DecimalDigits.carry qv (L-2-7))%10 at growV7
  rw [vLow7,vOne] at growV7
  change qu 7=qv 7%10+(1+DecimalDigits.carry qv (L-2-7))%10 at growV7
  have uReverse7 := (folded_carry_transition qu (L-1) 7
    (by omega) adU.2.2.2.1).2
  rw [uHigh7,show L-1-1-7=L-1-8 by omega] at uReverse7
  have vReverse7 := (folded_carry_transition qv (L-2) 7
    (by omega) adV.2.2.2.1).2
  rw [show L-2-1-7=L-2-8 by omega] at vReverse7
  have uBit8 := carry_bounded qu (L-1) adU.2.2.1 (L-1-8) (by omega)
  have vBit8 := carry_bounded qv (L-2) adV.2.2.1 (L-2-8) (by omega)
  have gCell7 := twelveOriginal[ng_cell] qg L 7 1 0 (qt 7)
    adG (by omega) original.third_mode gLow7 gHigh7
    (original.third_columns 7 (by omega))
  have first7 := twelveOriginal[ng_cell] qe (L-2) 7 1 1 (qv 7)
    adE (by omega) rows.first_mode eLow7 eHigh7
    (rows.first_columns 7 (by omega))
  have second7 := twelveOriginal[ng_cell] qf (L-2) 7 0 1 (qe 7)
    adF (by omega) rows.second_mode fLow7 fHigh7
    (rows.second_columns 7 (by omega))
  have third7 := twelveOriginal[ng_cell] qa (L-2) 7 1 1 (qf 7)
    adA (by omega) rows.third_mode aLow7 aHigh7
    (rows.third_columns 7 (by omega))
  have aLarge := twelve_second_large
    (qt 7) (qg 7) (qu 7) (qv 7) (qe 7) (qf 7) (qa 7)
    (DecimalDigits.carry qg 8) (DecimalDigits.carry qg (L-8))
    (DecimalDigits.carry qe 8) (DecimalDigits.carry qe (L-2-8))
    (DecimalDigits.carry qf 8) (DecimalDigits.carry qf (L-2-8))
    (DecimalDigits.carry qa 8) (DecimalDigits.carry qa (L-2-8))
    (DecimalDigits.carry qv (L-2-7))
    (DecimalDigits.carry qu (L-1-8)) (DecimalDigits.carry qv (L-2-8))
    fSevenBounds.1 fSevenBounds.2 (adU.2.2.1 7 (by omega)) (adV.2.2.1 7 (by omega))
    vBit7 uBit8 vBit8 uReverse7 vReverse7 growU7 growV7
    gCell7 first7 second7 third7
  have qLow7 : DecimalDigits.carry qq 7=1 := by
    change (qq 6+DecimalDigits.carry qq 6)/10=1
    rw [qTwelve,qLow6]
  have growQ7 := twelveGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step
    rows.fourth.mode rows.fourth.columns 7 (by omega) (by omega)
  change qa 7=(qq 7+DecimalDigits.carry qq 7)%10+
    (qq 6+DecimalDigits.carry qq (J-7))%10 at growQ7
  rw [qLow7,qTwelve] at growQ7
  have digitBound := Nat.mod_lt (qq 7+1) (by decide : 0<10)
  have delayedBound : (12+DecimalDigits.carry qq (J-7))%10≤3 := by omega
  omega

#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTwelveImpossible.supplied_nonfull_B_low_fifth_eighth_bounds
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTwelveImpossible.supplied_nonfull_B_high_fifth_twelve_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthTwelveImpossible
