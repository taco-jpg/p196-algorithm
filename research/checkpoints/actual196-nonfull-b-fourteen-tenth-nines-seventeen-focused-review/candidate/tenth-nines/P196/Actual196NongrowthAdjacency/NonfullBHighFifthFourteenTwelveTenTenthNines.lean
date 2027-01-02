import P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthPrefixes
import Lean.PrivateName

/-!
SOURCE_ONLY_UNCOMPILED.
Retain the complete SAME V8ten history. The original Q transition and the
true tenth/eleventh cells exclude f9four, then force f9=f10=nine.
The s00 terminal suffix is [7,12]; the distinct s10 suffix is [7,2].
No new room, return, ancestor, grammar letter or independent carry is assumed.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthPrefixes

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

private theorem ten_four_seven_terminal
    (n : Nat) (z : List Nat)
    (member : z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10)
    (four : z.getD 0 0=4) (seven : z.getD 1 0=7) :
    n=1 ∧ z=[4,7,12] := by
  cases n with
  | zero =>
    change z ∈ [[7,2]] at member
    have word := List.mem_singleton.mp member
    have firstSeven : z.getD 0 0=7 := by rw [word]
    omega
  | succ k =>
    simp only [ZeroGapBSecond.language,ZeroGapBSecond.edges,
      List.flatMap_cons,List.flatMap_nil,List.append_nil] at member
    rcases List.mem_append.mp member with fourBranch | nineBranch
    · obtain ⟨tail,memberTail,wordTail⟩ := List.mem_map.mp fourBranch
      have tailSeven : tail.getD 0 0=7 := by
        rw [←wordTail] at seven
        exact seven
      cases k with
      | zero =>
        change tail ∈ [[7,12]] at memberTail
        have word := List.mem_singleton.mp memberTail
        exact ⟨rfl,by rw [←wordTail,word]⟩
      | succ r =>
        simp only [ZeroGapBSecond.language,ZeroGapBSecond.edges,
          List.flatMap_cons,List.flatMap_nil,List.append_nil] at memberTail
        obtain ⟨rest,_memberRest,wordRest⟩ := List.mem_map.mp memberTail
        have tailFour : tail.getD 0 0=4 := by rw [←wordRest]
        omega
    · obtain ⟨tail,_memberTail,wordTail⟩ := List.mem_map.mp nineBranch
      have firstNine : z.getD 0 0=9 := by rw [←wordTail]
      omega

private theorem ten_q_ninth_coordinate
    (Q7 Q8 Q9 low8 low9 high9 next9 A : Nat)
    (choice :
      ((Q7=8 ∨ Q7=17) ∧ Q8=0 ∧
        (Q9=2 ∨ Q9=3 ∨ Q9=4 ∨ Q9=11 ∨ Q9=12 ∨ Q9=13)) ∨
      (Q7=17 ∧ Q8=9 ∧ (Q9=11 ∨ Q9=12 ∨ Q9=13)))
    (lower8 : low8=(Q7+1)/10)
    (lower9 : low9=(Q8+low8)/10)
    (nextBit : next9≤1) (highBit : high9≤1)
    (reverse9 : high9=(Q9+next9)/10)
    (growth9 : A=(Q9+low9)%10+(Q8+high9)%10) :
    (A=2 → Q9=2 ∨ Q9=11) ∧
      (A=3 → Q9=3 ∨ Q9=12) ∧
      (A=4 → Q9=4 ∨ Q9=13) := by
  have highCases : high9=0 ∨ high9=1 := by omega
  rcases choice with zero | nine
  · have lowZero : low9=0 := by omega
    rw [zero.2.1,lowZero] at growth9
    rcases highCases with low | high
    · rw [low] at growth9 reverse9
      change A=Q9%10 at growth9
      constructor
      · intro value
        omega
      · constructor <;> intro value <;> omega
    · rw [high] at growth9 reverse9
      change A=Q9%10+1 at growth9
      constructor
      · intro value
        omega
      · constructor <;> intro value <;> omega
  · have lowEight : low8=1 := by omega
    have lowNine : low9=1 := by omega
    rw [nine.2.1,lowNine] at growth9
    rcases highCases with low | high
    · rw [low] at reverse9
      omega
    · rw [high] at growth9 reverse9
      change A=(Q9+1)%10 at growth9
      constructor
      · intro value
        omega
      · constructor <;> intro value <;> omega

private theorem ten_q_tenth_bounds
    (Q9 Q10 low high A : Nat)
    (highBit : high≤1)
    (growth : A=(Q10+low)%10+(Q9+high)%10) :
    ((Q9=2 ∨ Q9=11) → A≤12) ∧
      ((Q9=4 ∨ Q9=13) → 3≤A) := by
  have highCases : high=0 ∨ high=1 := by omega
  constructor
  · intro values
    rcases values with twoCase | eleven
    · rcases highCases with lowCase | highCase
      · rw [twoCase,lowCase] at growth
        change A=(Q10+low)%10+2 at growth
        omega
      · rw [twoCase,highCase] at growth
        change A=(Q10+low)%10+3 at growth
        omega
    · rcases highCases with lowCase | highCase
      · rw [eleven,lowCase] at growth
        change A=(Q10+low)%10+1 at growth
        omega
      · rw [eleven,highCase] at growth
        change A=(Q10+low)%10+2 at growth
        omega
  · intro values
    rcases values with four | thirteen
    · rcases highCases with lowCase | highCase
      · rw [four,lowCase] at growth
        change A=(Q10+low)%10+4 at growth
        omega
      · rw [four,highCase] at growth
        change A=(Q10+low)%10+5 at growth
        omega
    · rcases highCases with lowCase | highCase
      · rw [thirteen,lowCase] at growth
        change A=(Q10+low)%10+3 at growth
        omega
      · rw [thirteen,highCase] at growth
        change A=(Q10+low)%10+4 at growth
        omega

private theorem ten_three_high_cells_small
    (E F A V el er fl fr al ar : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 1 V el er)
    (second : thirteenFourOriginal[NgCell] F 0 1 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 0 1 F al ar)
    (small : A≤12) : E=9 ∧ F=9 ∧ A=9 ∧ V=0 := by
  obtain ⟨_eBound,_elBit,erBit,eLow,eHigh,eBalance⟩ := first
  obtain ⟨_fBound,_flBit,frBit,fLow,fHigh,fBalance⟩ := second
  obtain ⟨_aBound,_alBit,arBit,aLow,aHigh,aBalance⟩ := third
  have fLarge : 9≤F := by omega
  have aNine : A=9 := by omega
  have fNine : F=9 := by omega
  have eNine : E=9 := by omega
  exact ⟨eNine,fNine,aNine,by omega⟩

private theorem ten_zero_chain_small
    (E F A V el er fl fr al ar : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 0 V el er)
    (second : thirteenFourOriginal[NgCell] F 0 0 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 0 0 F al ar) : A≤2 := by
  obtain ⟨_eBound,_elBit,_erBit,_eLow,eHigh,_eBalance⟩ := first
  obtain ⟨_fBound,_flBit,frBit,fLow,fHigh,fBalance⟩ := second
  obtain ⟨_aBound,_alBit,arBit,aLow,aHigh,aBalance⟩ := third
  have eSmall : E≤9 := by omega
  have fSmall : F≤9 := by omega
  have aSmall : A≤9 := by omega
  have fLower : fl=0 := by omega
  have aLower : al=0 := by omega
  omega

theorem supplied_fourteen_twelve_ten_ninth_four_impossible
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (history : FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9)
    (four : columnSum f L 9=4) : False := by
  have base := history.previous.1.1.1
  have sixth := base.1
  have earlier := base.2.1
  have terminal := earlier.previous.previous
  have low := terminal.previous.previous.previous.previous
  have rows := low.previous
  have fifth := sixth.previous.previous
  have fourth := fifth.previous.previous
  have original := fourth.previous.1
  obtain ⟨_sameSixth,_sameEarlier,gapSeven,wide,n,z,shift,member,word,_following⟩ :=
    history.tail
  have jWide : 20≤J := by
    have := rows.fourth.width_step
    omega
  let qq := columnSum e9 J
  let qe := columnSum e6 (L-2)
  let qf := columnSum e7 (L-2)
  let qa := columnSum e8 (L-2)
  let qv := columnSum v (L-2)
  let qu := columnSum u (L-1)
  let qg := columnSum g L
  have adQ : Admissible J qq := canonical_admissible _ _ _ rows.fourth.earlier
  have adE : Admissible (L-2) qe := canonical_admissible _ _ _ rows.first
  have adF : Admissible (L-2) qf := canonical_admissible _ _ _ rows.second
  have adA : Admissible (L-2) qa := canonical_admissible _ _ _ rows.third
  have adV : Admissible (L-2) qv := canonical_admissible _ _ _ original.fifth
  have adU : Admissible (L-1) qu := canonical_admissible _ _ _ original.fourth
  have adG : Admissible L qg := canonical_admissible _ _ _ original.third
  have qFourteen : qq 6=14 := history.selection.1
  have qLow7 : DecimalDigits.carry qq 7=1 := by
    change (qq 6+DecimalDigits.carry qq 6)/10=1
    rw [qFourteen]
    have := carry_bounded qq J adQ.2.2.1 6 (by omega)
    omega
  have qLow8Formula : DecimalDigits.carry qq 8=(qq 7+1)/10 := by
    change (qq 7+DecimalDigits.carry qq 7)/10=(qq 7+1)/10
    rw [qLow7]
  have qLow9Formula : DecimalDigits.carry qq 9=
      (qq 8+DecimalDigits.carry qq 8)/10 := rfl
  have projected := supplied_fourteen_twelve_ten_tenth_prefix
    t L m J b j d e f g u v e6 e7 e8 e9 history
  have qReverse9 := (folded_carry_transition qq J 9
    (by omega) adQ.2.2.2.1).2
  rw [show J-1-9=J-10 by omega] at qReverse9
  have aGrow9 := thirteenFourGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step rows.fourth.mode
    rows.fourth.columns 9 (by omega) (by omega)
  change qa 9=(qq 9+DecimalDigits.carry qq 9)%10+
    (qq 8+DecimalDigits.carry qq (J-9))%10 at aGrow9
  have qCoordinates := ten_q_ninth_coordinate
    (qq 7) (qq 8) (qq 9)
    (DecimalDigits.carry qq 8) (DecimalDigits.carry qq 9)
    (DecimalDigits.carry qq (J-9)) (DecimalDigits.carry qq (J-10)) (qa 9)
    projected.2.1 qLow8Formula qLow9Formula
    (carry_bounded qq J adQ.2.2.1 (J-10) (by omega))
    (carry_bounded qq J adQ.2.2.1 (J-9) (by omega))
    qReverse9 aGrow9
  have aGrow10 := thirteenFourGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step rows.fourth.mode
    rows.fourth.columns 10 (by omega) (by omega)
  change qa 10=(qq 10+DecimalDigits.carry qq 10)%10+
    (qq 9+DecimalDigits.carry qq (J-10))%10 at aGrow10
  have qBounds := ten_q_tenth_bounds
    (qq 9) (qq 10) (DecimalDigits.carry qq 10)
    (DecimalDigits.carry qq (J-10)) (qa 10)
    (carry_bounded qq J adQ.2.2.1 (J-10) (by omega)) aGrow10
  have outerFour :
      qu 9=7 ∧ DecimalDigits.carry qg (L-10)=1 ∧
        (qv 9=6 ∨ qv 9=15) := by
    rcases history.ninth_outer with lowCase | highCase
    · obtain ⟨_four,_following,uSeven,_gEleven,_uHigh,gHigh,vCases⟩ := lowCase
      refine ⟨uSeven,gHigh,?_⟩
      rcases vCases with six | fifteen
      · exact Or.inl six.1
      · exact Or.inr fifteen.1
    · omega
  obtain ⟨_eLow9,_eHigh9,_fLow9,_fHigh9,_aLow9,_aHigh9,
    vLow9,_uLow9,_gLow9,_gHigh9⟩ := history.next_eighth
  have uLow10 : DecimalDigits.carry qu 10=0 := history.ninth_ordinary.1
  have gLow10 : DecimalDigits.carry qg 10=1 := history.ninth_ordinary.2
  rcases history.ninth_inner with six | fifteen | eight | seventeen
  · obtain ⟨vSix,_eTwelve,_fFive,aTwo,eLow10,eHigh10,fLow10,fHigh10,
      aLow10,aHigh10⟩ := six
    have first10 := thirteenFourOriginal[ng_cell] qe (L-2) 10 1 1 (qv 10)
      adE (by omega) rows.first_mode eLow10 eHigh10
      (rows.first_columns 10 (by omega))
    have second10 := thirteenFourOriginal[ng_cell] qf (L-2) 10 0 1 (qe 10)
      adF (by omega) rows.second_mode fLow10 fHigh10
      (rows.second_columns 10 (by omega))
    have third10 := thirteenFourOriginal[ng_cell] qa (L-2) 10 0 1 (qf 10)
      adA (by omega) rows.third_mode aLow10 aHigh10
      (rows.third_columns 10 (by omega))
    have aUpper : qa 10≤12 := qBounds.1 (qCoordinates.1 aTwo)
    obtain ⟨_eNine,_fNine,_aNine,vZero⟩ := ten_three_high_cells_small
      (qe 10) (qf 10) (qa 10) (qv 10)
      (DecimalDigits.carry qe 11) (DecimalDigits.carry qe (L-2-11))
      (DecimalDigits.carry qf 11) (DecimalDigits.carry qf (L-2-11))
      (DecimalDigits.carry qa 11) (DecimalDigits.carry qa (L-2-11))
      first10 second10 third10 aUpper
    have vLow10 : DecimalDigits.carry qv 10=0 := by
      change (qv 9+DecimalDigits.carry qv 9)/10=0
      rw [vSix,vLow9]
    have vReverse10 := (folded_carry_transition qv (L-2) 10
      (by omega) adV.2.2.2.1).2
    rw [show L-2-1-10=L-2-11 by omega,vZero] at vReverse10
    have vNextBit := carry_bounded qv (L-2) adV.2.2.1 (L-2-11) (by omega)
    have vHigh10 : DecimalDigits.carry qv (L-2-10)=0 := by omega
    have vGrow10 := thirteenFourGrowing[growing_row]
      (L-2) (L-1) qv qu adV (by omega) original.fifth_mode
      original.fifth_columns 10 (by omega) (by omega)
    change qu 10=(qv 10+DecimalDigits.carry qv 10)%10+
      (qv 9+DecimalDigits.carry qv (L-2-10))%10 at vGrow10
    rw [vZero,vLow10,vSix,vHigh10] at vGrow10
    have uSix : qu 10=6 := by omega
    have uReverse10 := (folded_carry_transition qu (L-1) 10
      (by omega) adU.2.2.2.1).2
    rw [show L-1-1-10=L-1-11 by omega,uSix] at uReverse10
    have uNextBit := carry_bounded qu (L-1) adU.2.2.1 (L-1-11) (by omega)
    have uHigh10 : DecimalDigits.carry qu (L-1-10)=0 := by omega
    have uGrow10 := thirteenFourGrowing[growing_row]
      (L-1) L qu qg adU (by omega) original.fourth_mode
      original.fourth_columns 10 (by omega) (by omega)
    change qg 10=(qu 10+DecimalDigits.carry qu 10)%10+
      (qu 9+DecimalDigits.carry qu (L-1-10))%10 at uGrow10
    rw [uSix,uLow10,outerFour.1,uHigh10] at uGrow10
    have gThirteen : qg 10=13 := by omega
    have outer10 := thirteenFourOriginal[ng_cell] qg L 10 1 1 (columnSum f L 10)
      adG (by omega) original.third_mode gLow10 outerFour.2.1
      (original.third_columns 10 (by omega))
    obtain ⟨_gBound,_glBit,grBit,gLower,gReverse,gBalance⟩ := outer10
    have fSeven : columnSum f L 10=7 := by omega
    have gLow11 : DecimalDigits.carry qg 11=1 := by omega
    have gHigh11 : DecimalDigits.carry qg (L-11)=0 := by omega
    have value9 := ZeroGapBWhole.prefix_value (columnSum f L) (m+4)
      (2::17::14::9::9::9::9::9::9::z) word 9 (by omega)
    have value10 := ZeroGapBWhole.prefix_value (columnSum f L) (m+4)
      (2::17::14::9::9::9::9::9::9::z) word 10 (by omega)
    change columnSum f L 9=z.getD 0 0 at value9
    change columnSum f L 10=z.getD 1 0 at value10
    obtain ⟨nOne,zWord⟩ := ten_four_seven_terminal n z member
      (value9.symm.trans four) (value10.symm.trans fSeven)
    have value11 := ZeroGapBWhole.prefix_value (columnSum f L) (m+4)
      (2::17::14::9::9::9::9::9::9::z) word 11 (by omega)
    change columnSum f L 11=z.getD 2 0 at value11
    rw [zWord] at value11
    have fTwelve : columnSum f L 11=12 := value11
    have uLow11 : DecimalDigits.carry qu 11=0 := by
      change (qu 10+DecimalDigits.carry qu 10)/10=0
      rw [uSix,uLow10]
    have uGrow11 := thirteenFourGrowing[growing_row]
      (L-1) L qu qg adU (by omega) original.fourth_mode
      original.fourth_columns 11 (by omega) (by omega)
    change qg 11=(qu 11+DecimalDigits.carry qu 11)%10+
      (qu 10+DecimalDigits.carry qu (L-1-11))%10 at uGrow11
    rw [uLow11,uSix] at uGrow11
    have delayedSmall : 6+DecimalDigits.carry qu (L-1-11)<10 := by omega
    rw [Nat.mod_eq_of_lt delayedSmall] at uGrow11
    have gLarge : 6≤qg 11 := by omega
    have outer11 := thirteenFourOriginal[ng_cell] qg L 11 1 0 12
      adG (by omega) original.third_mode gLow11 gHigh11
      ((original.third_columns 11 (by omega)).trans fTwelve)
    obtain ⟨_gBound11,_glBit11,grBit11,gLower11,gReverse11,gBalance11⟩ := outer11
    omega
  · obtain ⟨_vFifteen,_eSeventeen,_fEight,aFour,eLow10,eHigh10,fLow10,fHigh10,
      aLow10,aHigh10⟩ := fifteen
    have first10 := thirteenFourOriginal[ng_cell] qe (L-2) 10 1 0 (qv 10)
      adE (by omega) rows.first_mode eLow10 eHigh10
      (rows.first_columns 10 (by omega))
    have second10 := thirteenFourOriginal[ng_cell] qf (L-2) 10 0 0 (qe 10)
      adF (by omega) rows.second_mode fLow10 fHigh10
      (rows.second_columns 10 (by omega))
    have third10 := thirteenFourOriginal[ng_cell] qa (L-2) 10 0 0 (qf 10)
      adA (by omega) rows.third_mode aLow10 aHigh10
      (rows.third_columns 10 (by omega))
    have aSmall := ten_zero_chain_small
      (qe 10) (qf 10) (qa 10) (qv 10)
      (DecimalDigits.carry qe 11) (DecimalDigits.carry qe (L-2-11))
      (DecimalDigits.carry qf 11) (DecimalDigits.carry qf (L-2-11))
      (DecimalDigits.carry qa 11) (DecimalDigits.carry qa (L-2-11))
      first10 second10 third10
    have aLarge : 3≤qa 10 := qBounds.2 (qCoordinates.2.2 aFour)
    omega
  · omega
  · omega

theorem refine_supplied_fourteen_twelve_ten_tenth_nines
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (history : FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9) :
    FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9 ∧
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
        (columnSum f L 11=7 ∧ columnSum f L 12=2) ∨ columnSum f L 11=9) := by
  have fNine : columnSum f L 9=9 := by
    rcases history.ninth_outer with fourCase | nineCase
    · exact False.elim (supplied_fourteen_twelve_ten_ninth_four_impossible
        t L m J b j d e f g u v e6 e7 e8 e9 history fourCase.1)
    · exact nineCase.1
  have base := history.previous.1.1.1
  have sixth := base.1
  have fifth := sixth.previous.previous
  have fourth := fifth.previous.previous
  have original := fourth.previous.1
  obtain ⟨_sameSixth,_sameEarlier,gapSeven,wide,n,z,shift,member,word,_following⟩ :=
    history.tail
  let qu := columnSum u (L-1)
  let qg := columnSum g L
  have adU : Admissible (L-1) qu := canonical_admissible _ _ _ original.fourth
  have adG : Admissible L qg := canonical_admissible _ _ _ original.third
  have outerNine :
      qu 9=9 ∧ DecimalDigits.carry qu (L-1-10)=1 ∧
        DecimalDigits.carry qg (L-10)=0 := by
    rcases history.ninth_outer with fourCase | nineCase
    · omega
    · obtain ⟨_nine,uNine,_gFourteen,_uHigh9,uHigh10,gHigh10,_vCases⟩ := nineCase
      exact ⟨uNine,uHigh10,gHigh10⟩
  have uLow10 : DecimalDigits.carry qu 10=0 := history.ninth_ordinary.1
  have gLow10 : DecimalDigits.carry qg 10=1 := history.ninth_ordinary.2
  have value9 := ZeroGapBWhole.prefix_value (columnSum f L) (m+4)
    (2::17::14::9::9::9::9::9::9::z) word 9 (by omega)
  change columnSum f L 9=z.getD 0 0 at value9
  obtain ⟨k,tail,step,memberTail,wordTail⟩ :=
    forwardTail[grammar_nine_tail] n z member (value9.symm.trans fNine)
  have gapEight : 8≤m := by omega
  have width25 : 25≤L := by
    have := original.width_bound
    omega
  have wordAfterNine : wordPrefix (columnSum f L) (m+4)=
      2::17::14::9::9::9::9::9::9::9::tail := by
    rw [word,wordTail]
  have value10 := ZeroGapBWhole.prefix_value (columnSum f L) (m+4)
    (2::17::14::9::9::9::9::9::9::9::tail) wordAfterNine 10 (by omega)
  have value11 := ZeroGapBWhole.prefix_value (columnSum f L) (m+4)
    (2::17::14::9::9::9::9::9::9::9::tail) wordAfterNine 11 (by omega)
  change columnSum f L 10=tail.getD 0 0 at value10
  change columnSum f L 11=tail.getD 1 0 at value11
  have nextLetters :
      (columnSum f L 10=4 ∧ (columnSum f L 11=4 ∨ columnSum f L 11=7)) ∨
      (columnSum f L 10=7 ∧ columnSum f L 11=2) ∨ columnSum f L 10=9 := by
    rw [value10,value11]
    exact forwardGrammar[grammar_ten_state_following] k tail memberTail
  have uBound := adU.2.2.1 10 (by omega)
  have uNextBit := carry_bounded qu (L-1) adU.2.2.1 (L-1-11) (by omega)
  have uReverse10 := (folded_carry_transition qu (L-1) 10
    (by omega) adU.2.2.2.1).2
  rw [show L-1-1-10=L-1-11 by omega,outerNine.2.1] at uReverse10
  have uGrow10 := thirteenFourGrowing[growing_row]
    (L-1) L qu qg adU (by omega) original.fourth_mode
    original.fourth_columns 10 (by omega) (by omega)
  change qg 10=(qu 10+DecimalDigits.carry qu 10)%10+
    (qu 9+DecimalDigits.carry qu (L-1-10))%10 at uGrow10
  rw [uLow10,outerNine.1,outerNine.2.1] at uGrow10
  change qg 10=qu 10%10 at uGrow10
  have fTenthNine : columnSum f L 10=9 := by
    rcases nextLetters with fourCase | sevenCase | nineCase
    · have outer10 := thirteenFourOriginal[ng_cell] qg L 10 1 0 4
        adG (by omega) original.third_mode gLow10 outerNine.2.2
        ((original.third_columns 10 (by omega)).trans fourCase.1)
      obtain ⟨_gBound,_glBit,grBit,gLower,gReverse,gBalance⟩ := outer10
      have gOne : qg 10=1 := by omega
      have uEleven : qu 10=11 := by omega
      have gLow11 : DecimalDigits.carry qg 11=0 := by omega
      have gHigh11 : DecimalDigits.carry qg (L-11)=1 := by omega
      have uLow11 : DecimalDigits.carry qu 11=1 := by
        change (qu 10+DecimalDigits.carry qu 10)/10=1
        rw [uEleven,uLow10]
      have uGrow11 := thirteenFourGrowing[growing_row]
        (L-1) L qu qg adU (by omega) original.fourth_mode
        original.fourth_columns 11 (by omega) (by omega)
      change qg 11=(qu 11+DecimalDigits.carry qu 11)%10+
        (qu 10+DecimalDigits.carry qu (L-1-11))%10 at uGrow11
      rw [uLow11,uEleven] at uGrow11
      have delayBound : (11+DecimalDigits.carry qu (L-1-11))%10≤2 := by
        have highCases : DecimalDigits.carry qu (L-1-11)=0 ∨
            DecimalDigits.carry qu (L-1-11)=1 := by omega
        rcases highCases with lowCase | highCase
        · rw [lowCase] <;> decide
        · rw [highCase] <;> decide
      have gUpper : qg 11≤11 := by omega
      have outer11 := thirteenFourOriginal[ng_cell] qg L 11 0 1 (columnSum f L 11)
        adG (by omega) original.third_mode gLow11 gHigh11
        (original.third_columns 11 (by omega))
      obtain ⟨_gBound11,_glBit11,grBit11,gLower11,gReverse11,gBalance11⟩ := outer11
      have fLetters := fourCase.2
      omega
    · have outer10 := thirteenFourOriginal[ng_cell] qg L 10 1 0 7
        adG (by omega) original.third_mode gLow10 outerNine.2.2
        ((original.third_columns 10 (by omega)).trans sevenCase.1)
      obtain ⟨_gBound,_glBit,grBit,gLower,gReverse,gBalance⟩ := outer10
      have gThree : qg 10=3 := by omega
      have uThirteen : qu 10=13 := by omega
      have gLow11 : DecimalDigits.carry qg 11=0 := by omega
      have gHigh11 : DecimalDigits.carry qg (L-11)=0 := by omega
      have uLow11 : DecimalDigits.carry qu 11=1 := by
        change (qu 10+DecimalDigits.carry qu 10)/10=1
        rw [uThirteen,uLow10]
      have uGrow11 := thirteenFourGrowing[growing_row]
        (L-1) L qu qg adU (by omega) original.fourth_mode
        original.fourth_columns 11 (by omega) (by omega)
      change qg 11=(qu 11+DecimalDigits.carry qu 11)%10+
        (qu 10+DecimalDigits.carry qu (L-1-11))%10 at uGrow11
      rw [uLow11,uThirteen] at uGrow11
      have delayLower : 3≤(13+DecimalDigits.carry qu (L-1-11))%10 := by
        have highCases : DecimalDigits.carry qu (L-1-11)=0 ∨
            DecimalDigits.carry qu (L-1-11)=1 := by omega
        rcases highCases with lowCase | highCase
        · rw [lowCase] <;> decide
        · rw [highCase] <;> decide
      have gLowerBound : 3≤qg 11 := by omega
      have outer11 := thirteenFourOriginal[ng_cell] qg L 11 0 0 2
        adG (by omega) original.third_mode gLow11 gHigh11
        ((original.third_columns 11 (by omega)).trans sevenCase.2)
      obtain ⟨_gBound11,_glBit11,grBit11,gLower11,gReverse11,gBalance11⟩ := outer11
      omega
    · exact nineCase
  have outer10 := thirteenFourOriginal[ng_cell] qg L 10 1 0 9
    adG (by omega) original.third_mode gLow10 outerNine.2.2
    ((original.third_columns 10 (by omega)).trans fTenthNine)
  obtain ⟨_gBound,_glBit,grBit,gLower,gReverse,gBalance⟩ := outer10
  have gCases : qg 10=9 ∨ qg 10=4 := by omega
  have tenthProfile :
      (qu 10=9 ∧ qg 10=9 ∧ DecimalDigits.carry qu (L-1-11)=1 ∧
          DecimalDigits.carry qg 11=1 ∧ DecimalDigits.carry qg (L-11)=0) ∨
      (qu 10=14 ∧ qg 10=4 ∧ DecimalDigits.carry qg 11=0 ∧
          DecimalDigits.carry qg (L-11)=0) := by
    rcases gCases with nineCase | fourCase
    · have uNine : qu 10=9 := by omega
      exact Or.inl ⟨uNine,nineCase,by omega,by omega,by omega⟩
    · have uFourteen : qu 10=14 := by omega
      exact Or.inr ⟨uFourteen,fourCase,by omega,by omega⟩
  obtain ⟨r,rest,stepAgain,memberRest,wordRest⟩ :=
    forwardTail[grammar_nine_tail] k tail memberTail (value10.symm.trans fTenthNine)
  have gapNine : 9≤m := by omega
  have width27 : 27≤L := by
    have := original.width_bound
    omega
  have finalWord : wordPrefix (columnSum f L) (m+4)=
      2::17::14::9::9::9::9::9::9::9::9::rest := by
    rw [wordAfterNine,wordRest]
  have final11 := ZeroGapBWhole.prefix_value (columnSum f L) (m+4)
    (2::17::14::9::9::9::9::9::9::9::9::rest) finalWord 11 (by omega)
  have final12 := ZeroGapBWhole.prefix_value (columnSum f L) (m+4)
    (2::17::14::9::9::9::9::9::9::9::9::rest) finalWord 12 (by omega)
  change columnSum f L 11=rest.getD 0 0 at final11
  change columnSum f L 12=rest.getD 1 0 at final12
  have finalLetters :
      (columnSum f L 11=4 ∧ (columnSum f L 12=4 ∨ columnSum f L 12=7)) ∨
      (columnSum f L 11=7 ∧ columnSum f L 12=2) ∨ columnSum f L 11=9 := by
    rw [final11,final12]
    exact forwardGrammar[grammar_ten_state_following] r rest memberRest
  exact ⟨history,fNine,fTenthNine,tenthProfile,gapNine,width27,
    r,rest,by omega,memberRest,finalWord,finalLetters⟩

#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines.supplied_fourteen_twelve_ten_ninth_four_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines.refine_supplied_fourteen_twelve_ten_tenth_nines

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines
