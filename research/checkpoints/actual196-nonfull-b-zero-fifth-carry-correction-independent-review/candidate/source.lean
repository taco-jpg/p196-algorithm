import P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
import Lean.PrivateName

/-!
SOURCE_ONLY_UNCOMPILED.
A physical next-column restriction on the SAME b1/j0 earlier history.
No inverse-rank result or replacement actual predecessor is used.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBZeroFifthCarrySixthRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBActualLowOneAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLargeOneBitRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

private theorem grammar_state_ten_head_small
    (m : Nat) (w : List Nat)
    (member : w ∈ ZeroGapBSecond.language m ZeroGapBSecond.State.s10) :
    w.getD 0 0≤9 := by
  cases m with
  | zero =>
    change w ∈ [[7,2]] at member
    have word := List.mem_singleton.mp member
    rw [word] <;> decide
  | succ n =>
    simp only [ZeroGapBSecond.language,ZeroGapBSecond.edges,
      List.flatMap_cons,List.flatMap_nil,List.append_nil] at member
    rcases List.mem_append.mp member with four | nine
    · obtain ⟨v,_tail,word⟩ := List.mem_map.mp four
      rw [←word] <;> decide
    · obtain ⟨v,_tail,word⟩ := List.mem_map.mp nine
      rw [←word] <;> decide

private theorem grammar_after_three_nines_small
    (m : Nat) (w : List Nat) (room : 4≤m)
    (member : w ∈ ZeroGapBSecond.language m ZeroGapBSecond.State.s11)
    (firstNine : w.getD 1 0=9) (secondNine : w.getD 2 0=9)
    (thirdNine : w.getD 3 0=9) : w.getD 4 0≤9 := by
  cases m with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ k =>
      simp only [ZeroGapBSecond.language,ZeroGapBSecond.edges,
        List.flatMap_cons,List.flatMap_nil,List.append_nil] at member
      obtain ⟨v,memberV,wordV⟩ := List.mem_map.mp member
      rcases List.mem_append.mp memberV with firstFour | firstNineBranch
      · obtain ⟨a,_memberA,wordA⟩ := List.mem_map.mp firstFour
        have wrong : w.getD 1 0=4 := by
          rw [←wordV,←wordA]
          rfl
        omega
      · obtain ⟨a,memberA,wordA⟩ := List.mem_map.mp firstNineBranch
        cases k with
        | zero => omega
        | succ l =>
          simp only [ZeroGapBSecond.language,ZeroGapBSecond.edges,
            List.flatMap_cons,List.flatMap_nil,List.append_nil] at memberA
          rcases List.mem_append.mp memberA with secondFour | secondNineBranch
          · obtain ⟨z,_memberZ,wordZ⟩ := List.mem_map.mp secondFour
            have wrong : w.getD 2 0=4 := by
              rw [←wordV,←wordA,←wordZ]
              rfl
            omega
          · obtain ⟨z,memberZ,wordZ⟩ := List.mem_map.mp secondNineBranch
            cases l with
            | zero => omega
            | succ r =>
              simp only [ZeroGapBSecond.language,ZeroGapBSecond.edges,
                List.flatMap_cons,List.flatMap_nil,List.append_nil] at memberZ
              rcases List.mem_append.mp memberZ with thirdFour | thirdNineBranch
              · obtain ⟨c,_memberC,wordC⟩ := List.mem_map.mp thirdFour
                have wrong : w.getD 3 0=4 := by
                  rw [←wordV,←wordA,←wordZ,←wordC]
                  rfl
                omega
              · obtain ⟨c,memberC,wordC⟩ := List.mem_map.mp thirdNineBranch
                have next := grammar_state_ten_head_small r c memberC
                rw [←wordV,←wordA,←wordZ,←wordC]
                exact next

private theorem backward_zero_seventeen_sixth_ports
    (E F A el er fl fr al ar : Nat)
    (first : nonfullLargeOneCell[NgCell] E 0 1 17 el er)
    (second : nonfullLargeOneCell[NgCell] F 0 0 E fl fr)
    (third : nonfullLargeOneCell[NgCell] A 1 1 F al ar) :
    E=18 ∧ el=1 ∧ er=1 ∧ F=9 ∧ fl=0 ∧ fr=0 ∧
      A=14 ∧ al=1 ∧ ar=0 := by
  obtain ⟨eBound,_elBit,erBit,eLow,eHigh,eBalance⟩ := first
  obtain ⟨fBound,_flBit,frBit,fLow,fHigh,fBalance⟩ := second
  obtain ⟨aBound,_alBit,arBit,aLow,aHigh,aBalance⟩ := third
  omega

private theorem coupled_seventh_upper
    (T G U V E F A gl gr el er fl fr al ar s : Nat)
    (tSmall : T≤9) (uBound : U≤18) (vBound : V≤18) (sBit : s≤1)
    (gCell : nonfullLargeOneCell[NgCell] G 1 0 T gl gr)
    (uEmission : G=U%10)
    (vEmission : U=(V+1)%10+(17+s)%10)
    (first : nonfullLargeOneCell[NgCell] E 1 1 V el er)
    (second : nonfullLargeOneCell[NgCell] F 0 0 E fl fr)
    (third : nonfullLargeOneCell[NgCell] A 1 0 F al ar) : A≤3 := by
  obtain ⟨gBound,_glBit,grBit,gLow,gHigh,gBalance⟩ := gCell
  have uSmall : U≤14 := by omega
  have vSmall : V≤16 := by omega
  obtain ⟨eBound,_elBit,erBit,eLow,eHigh,eBalance⟩ := first
  have eSmall : E≤17 := by omega
  obtain ⟨fBound,_flBit,frBit,fLow,fHigh,fBalance⟩ := second
  have fSmall : F≤8 := by omega
  obtain ⟨aBound,_alBit,arBit,aLow,aHigh,aBalance⟩ := third
  omega

private theorem supplied_zero_carry_seventeen_impossible
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneFifthEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (bOne : b=1) (jZero : j=0)
    (lowCarry : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=0)
    (seventeen : columnSum v (L-2) 5=17) : False := by
  have fifth := sixth.previous.previous
  have fourth := fifth.previous.previous
  have original := fourth.previous.1
  have wide : 17≤L := by
    have := original.gap
    have := original.width_bound
    omega
  have earlierRows := earlier.previous
  let qf := columnSum f L
  let qg := columnSum g L
  let qu := columnSum u (L-1)
  let qv := columnSum v (L-2)
  let qe6 := columnSum e6 (L-2)
  let qe7 := columnSum e7 (L-2)
  let qe8 := columnSum e8 (L-2)
  let qq := columnSum e9 J
  let r := DecimalDigits.carry qq (J-4)
  let z := DecimalDigits.carry qq (J-5)
  let n := DecimalDigits.carry qq (J-6)
  have adG : Admissible L qg := canonical_admissible _ _ _ original.third
  have adU : Admissible (L-1) qu := canonical_admissible _ _ _ original.fourth
  have adV : Admissible (L-2) qv := canonical_admissible _ _ _ original.fifth
  have adE6 : Admissible (L-2) qe6 := canonical_admissible _ _ _ earlierRows.first
  have adE7 : Admissible (L-2) qe7 := canonical_admissible _ _ _ earlierRows.second
  have adE8 : Admissible (L-2) qe8 := canonical_admissible _ _ _ earlierRows.third
  have adQ : Admissible J qq := canonical_admissible _ _ _ earlierRows.fourth.earlier
  have roomQ : 7≤J := by
    have width := earlierRows.fourth.width_step
    omega
  have fNine := supplied_nonfull_B_second_sixth_nine t L m d e f g u v sixth
  have lowFifth : qv 4=
      1+9*DecimalDigits.carry qv (L-2-4) := by
    simpa only [jZero,Nat.mul_zero,Nat.add_zero] using earlier.current_fifth
  obtain ⟨_gNine,uNine,gLow6,gHigh6,uLow6,uHigh6,vSixth,vLow6,_values⟩ :=
    supplied_nonfull_B_low_fifth_sixth_ports
      t L m d e f g u v sixth fNine lowFifth
  have vUpper5 : DecimalDigits.carry qv (L-2-5)=1 := by omega
  have vLow6One : DecimalDigits.carry qv 6=1 := vLow6.trans vUpper5
  obtain ⟨word,member,wordF⟩ := original.second_language
  have wordOne : word.getD 1 0=9 := by
    have value := ZeroGapBWhole.prefix_value qf (m+4) (2::17::word)
      wordF 3 (by have := original.gap; omega)
    change qf 3=word.getD 1 0 at value
    exact value.symm.trans fifth.second_fourth
  have wordTwo : word.getD 2 0=9 := by
    have value := ZeroGapBWhole.prefix_value qf (m+4) (2::17::word)
      wordF 4 (by have := original.gap; omega)
    change qf 4=word.getD 2 0 at value
    exact value.symm.trans sixth.second_fifth
  have wordThree : word.getD 3 0=9 := by
    have value := ZeroGapBWhole.prefix_value qf (m+4) (2::17::word)
      wordF 5 (by have := original.gap; omega)
    change qf 5=word.getD 3 0 at value
    exact value.symm.trans fNine
  have fNextSmall : qf 6≤9 := by
    have value := ZeroGapBWhole.prefix_value qf (m+4) (2::17::word)
      wordF 6 (by have := original.gap; omega)
    change qf 6=word.getD 4 0 at value
    rw [value]
    exact grammar_after_three_nines_small m word original.gap member wordOne wordTwo wordThree
  have eLow5 : DecimalDigits.carry qe6 5=0 := by
    simpa only [bOne] using earlier.first_next.1
  have eHigh5 : DecimalDigits.carry qe6 (L-2-5)=1 := by
    simpa only [jZero,lowCarry] using earlier.first_next.2
  have fLow5 : DecimalDigits.carry qe7 5=0 := by
    simpa only [bOne] using earlier.second_next.1
  have fHigh5 : DecimalDigits.carry qe7 (L-2-5)=0 := by
    simpa only [bOne,jZero,lowCarry] using earlier.second_next.2
  have aLow5 : DecimalDigits.carry qe8 5=1 := earlier.third_next.1.trans bOne
  have aHigh5 : DecimalDigits.carry qe8 (L-2-5)=1 := by
    simpa only [bOne,jZero,if_neg (by decide : ¬ (1:Nat)=0)] using earlier.third_next.2
  have cellE5 := nonfullLargeOneCell[ng_cell] qe6 (L-2) 5 0 1 17
    adE6 (by omega) earlierRows.first_mode eLow5 eHigh5
    ((earlierRows.first_columns 5 (by omega)).trans seventeen)
  have cellF5 := nonfullLargeOneCell[ng_cell] qe7 (L-2) 5 0 0 (qe6 5)
    adE7 (by omega) earlierRows.second_mode fLow5 fHigh5
    (earlierRows.second_columns 5 (by omega))
  have cellA5 := nonfullLargeOneCell[ng_cell] qe8 (L-2) 5 1 1 (qe7 5)
    adE8 (by omega) earlierRows.third_mode aLow5 aHigh5
    (earlierRows.third_columns 5 (by omega))
  obtain ⟨_eValue,eLow6,eHigh6,_fValue,fLow6,fHigh6,aValue,aLow6,aHigh6⟩ :=
    backward_zero_seventeen_sixth_ports
      (qe6 5) (qe7 5) (qe8 5)
      (DecimalDigits.carry qe6 6) (DecimalDigits.carry qe6 (L-2-6))
      (DecimalDigits.carry qe7 6) (DecimalDigits.carry qe7 (L-2-6))
      (DecimalDigits.carry qe8 6) (DecimalDigits.carry qe8 (L-2-6))
      cellE5 cellF5 cellA5
  have gCell := nonfullLargeOneCell[ng_cell] qg L 6 1 0 (qf 6)
    adG (by omega) original.third_mode gLow6 gHigh6
    (original.third_columns 6 (by omega))
  have growU := nonfullLargeOneGrowing[growing_row]
    (L-1) L qu qg adU (by omega) original.fourth_mode
    original.fourth_columns 6 (by omega) (by omega)
  change qg 6=(qu 6+DecimalDigits.carry qu 6)%10+
    (qu 5+DecimalDigits.carry qu (L-1-6))%10 at growU
  rw [uLow6,uNine,uHigh6] at growU
  have uEmission : qg 6=qu 6%10 := by simpa using growU
  have growV := nonfullLargeOneGrowing[growing_row]
    (L-2) (L-1) qv qu adV (by omega) original.fifth_mode
    original.fifth_columns 6 (by omega) (by omega)
  change qu 6=(qv 6+DecimalDigits.carry qv 6)%10+
    (qv 5+DecimalDigits.carry qv (L-2-6))%10 at growV
  rw [vLow6One,seventeen] at growV
  have cellE6 := nonfullLargeOneCell[ng_cell] qe6 (L-2) 6 1 1 (qv 6)
    adE6 (by omega) earlierRows.first_mode eLow6 eHigh6
    (earlierRows.first_columns 6 (by omega))
  have cellF6 := nonfullLargeOneCell[ng_cell] qe7 (L-2) 6 0 0 (qe6 6)
    adE7 (by omega) earlierRows.second_mode fLow6 fHigh6
    (earlierRows.second_columns 6 (by omega))
  have cellA6 := nonfullLargeOneCell[ng_cell] qe8 (L-2) 6 1 0 (qe7 6)
    adE8 (by omega) earlierRows.third_mode aLow6 aHigh6
    (earlierRows.third_columns 6 (by omega))
  have smallA := coupled_seventh_upper
    (qf 6) (qg 6) (qu 6) (qv 6) (qe6 6) (qe7 6) (qe8 6)
    (DecimalDigits.carry qg 7) (DecimalDigits.carry qg (L-7))
    (DecimalDigits.carry qe6 7) (DecimalDigits.carry qe6 (L-2-7))
    (DecimalDigits.carry qe7 7) (DecimalDigits.carry qe7 (L-2-7))
    (DecimalDigits.carry qe8 7) (DecimalDigits.carry qe8 (L-2-7))
    (DecimalDigits.carry qv (L-2-6))
    fNextSmall (adU.2.2.1 6 (by omega)) (adV.2.2.1 6 (by omega))
    (carry_bounded qv (L-2) adV.2.2.1 (L-2-6) (by omega))
    gCell uEmission growV cellE6 cellF6 cellA6
  have q4 : qq 4=7+9*r := by
    simpa only [bOne,jZero,lowCarry,Nat.mul_zero,Nat.add_zero] using earlier.source_fifth
  have qLow5 : DecimalDigits.carry qq 5=r := earlier.source_lower_five
  have rBit : r<2 := earlier.source_reflected_four_bit
  have zBit : z<2 := earlier.source_reflected_five_bit
  have nBit : n<2 := by
    have := carry_bounded qq J adQ.2.2.1 (J-6) (by omega)
    omega
  have growQ5 := nonfullLargeOneGrowing[growing_row]
    J (L-2) qq qe8 adQ earlierRows.fourth.width_step
    earlierRows.fourth.mode earlierRows.fourth.columns 5 (by omega) (by omega)
  change qe8 5=(qq 5+DecimalDigits.carry qq 5)%10+
    (qq 4+DecimalDigits.carry qq (J-5))%10 at growQ5
  rw [aValue,qLow5,q4] at growQ5
  have previousReverse := (folded_carry_transition qq J 4
    (by omega) adQ.2.2.2.1).2
  rw [q4,show J-1-4=J-5 by omega] at previousReverse
  have previousCarry : SevenColumn.carry (7+9*r) z=r := previousReverse.symm
  have currentReverse := (folded_carry_transition qq J 5
    (by omega) adQ.2.2.2.1).2
  rw [show J-1-5=J-6 by omega] at currentReverse
  have currentCarry : SevenColumn.carry (qq 5) n=z := currentReverse.symm
  have balance := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
    7 7 r (qq 5) z n (by decide) (by decide) rBit
    (by have := adQ.2.2.1 5 (by omega); omega) zBit nBit
    previousCarry growQ5 currentCarry
  have qLow6 : DecimalDigits.carry qq 6=z := by
    change (qq 5+DecimalDigits.carry qq 5)/10=z
    rw [qLow5]
    exact balance.2
  have previousSix : SevenColumn.carry (7+9*z) n=z := by
    rw [←balance.1]
    exact currentCarry
  have growQ6 := nonfullLargeOneGrowing[growing_row]
    J (L-2) qq qe8 adQ earlierRows.fourth.width_step
    earlierRows.fourth.mode earlierRows.fourth.columns 6 (by omega) (by omega)
  change qe8 6=(qq 6+DecimalDigits.carry qq 6)%10+
    (qq 5+DecimalDigits.carry qq (J-6))%10 at growQ6
  rw [qLow6,balance.1] at growQ6
  have bounds := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
    7 z (qe8 6) (qq 6) n zBit nBit previousSix growQ6
  have lower := bounds.1
  omega

theorem supplied_nonfull_B_one_zero_low_carry_sixth_eight
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneFifthEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (bOne : b=1) (jZero : j=0)
    (lowCarry : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=0) :
    columnSum v (L-2) 5=8 := by
  have nine := supplied_nonfull_B_second_sixth_nine t L m d e f g u v sixth
  have lowFifth : columnSum v (L-2) 4=
      1+9*DecimalDigits.carry (columnSum v (L-2)) (L-2-4) := by
    simpa only [jZero,Nat.mul_zero,Nat.add_zero] using earlier.current_fifth
  obtain ⟨_g,_u,_gl,_gr,_ul,_ur,_v,_vl,values⟩ :=
    supplied_nonfull_B_low_fifth_sixth_ports t L m d e f g u v sixth nine lowFifth
  rcases values with eight | seventeen
  · exact eight
  · exact False.elim (supplied_zero_carry_seventeen_impossible
      t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier bOne jZero lowCarry seventeen)


private theorem backward_zero_eight_sixth_ports
    (E F A el er fl fr al ar : Nat)
    (first : nonfullLargeOneCell[NgCell] E 0 1 8 el er)
    (second : nonfullLargeOneCell[NgCell] F 0 0 E fl fr)
    (third : nonfullLargeOneCell[NgCell] A 1 1 F al ar) :
    E=14 ∧ el=1 ∧ er=0 ∧ F=7 ∧ fl=0 ∧ fr=0 ∧
      A=13 ∧ al=1 ∧ ar=0 := by
  have inverseE := nonfullLargeOneCell[ng_old_inverse] E 0 1 8 el er first
    (by decide) (by decide) (by decide) (by decide)
  have eValue : E=14 := inverseE.1
  rw [eValue] at second
  have inverseF := nonfullLargeOneCell[ng_old_inverse] F 0 0 14 fl fr second
    (by decide) (by decide) (by decide) (by decide)
  have fValue : F=7 := inverseF.1
  rw [fValue] at third
  have inverseA := nonfullLargeOneCell[ng_old_inverse] A 1 1 7 al ar third
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨eValue,inverseE.2.2,inverseE.2.1,fValue,inverseF.2.2,inverseF.2.1,
    inverseA.1,inverseA.2.2,inverseA.2.1⟩

private theorem coupled_zero_eight_seventh_range
    (T G U V E F A gl gr el er fl fr al ar s : Nat)
    (tSmall : T≤9) (uBound : U≤18) (_vBound : V≤18) (sBit : s≤1)
    (gCell : nonfullLargeOneCell[NgCell] G 1 0 T gl gr)
    (uEmission : G=U%10)
    (vEmission : U=V%10+(8+s)%10)
    (first : nonfullLargeOneCell[NgCell] E 1 0 V el er)
    (second : nonfullLargeOneCell[NgCell] F 0 0 E fl fr)
    (third : nonfullLargeOneCell[NgCell] A 1 1 F al ar) :
    A=9 ∨ A=10 ∨ A=11 := by
  obtain ⟨gBound,_glBit,grBit,gLow,gHigh,gBalance⟩ := gCell
  have uSmall : U≤14 := by omega
  have vResidue : V%10≤6 := by omega
  obtain ⟨eBound,_elBit,erBit,eLow,eHigh,eBalance⟩ := first
  have eSmall : E≤7 := by omega
  obtain ⟨fBound,_flBit,frBit,fLow,fHigh,fBalance⟩ := second
  have fSmall : F≤3 := by omega
  obtain ⟨aBound,_alBit,arBit,aLow,aHigh,aBalance⟩ := third
  omega

private theorem coupled_zero_eight_seventh_small
    (T G U V E F A gl gr el er fl fr al ar s : Nat)
    (tSmall : T≤9) (uBound : U≤18) (_vBound : V≤18) (sBit : s≤1)
    (gCell : nonfullLargeOneCell[NgCell] G 1 0 T gl gr)
    (uEmission : G=U%10)
    (vEmission : U=V%10+(8+s)%10)
    (first : nonfullLargeOneCell[NgCell] E 1 0 V el er)
    (second : nonfullLargeOneCell[NgCell] F 0 0 E fl fr)
    (third : nonfullLargeOneCell[NgCell] A 1 0 F al ar) :
    A≤1 := by
  obtain ⟨gBound,_glBit,grBit,gLow,gHigh,gBalance⟩ := gCell
  have uSmall : U≤14 := by omega
  have vResidue : V%10≤6 := by omega
  obtain ⟨eBound,_elBit,erBit,eLow,eHigh,eBalance⟩ := first
  have eSmall : E≤7 := by omega
  obtain ⟨fBound,_flBit,frBit,fLow,fHigh,fBalance⟩ := second
  have fSmall : F≤3 := by omega
  obtain ⟨aBound,_alBit,arBit,aLow,aHigh,aBalance⟩ := third
  omega

theorem supplied_nonfull_B_one_zero_low_carry_impossible
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneFifthEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (bOne : b=1) (jZero : j=0)
    (lowCarry : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=0) :
    False := by
  have fifth := sixth.previous.previous
  have fourth := fifth.previous.previous
  have original := fourth.previous.1
  have wide : 17≤L := by
    have := original.gap
    have := original.width_bound
    omega
  have earlierRows := earlier.previous
  let qf := columnSum f L
  let qg := columnSum g L
  let qu := columnSum u (L-1)
  let qv := columnSum v (L-2)
  let qe6 := columnSum e6 (L-2)
  let qe7 := columnSum e7 (L-2)
  let qe8 := columnSum e8 (L-2)
  let qq := columnSum e9 J
  let r := DecimalDigits.carry qq (J-4)
  let z := DecimalDigits.carry qq (J-5)
  let n := DecimalDigits.carry qq (J-6)
  have adG : Admissible L qg := canonical_admissible _ _ _ original.third
  have adU : Admissible (L-1) qu := canonical_admissible _ _ _ original.fourth
  have adV : Admissible (L-2) qv := canonical_admissible _ _ _ original.fifth
  have adE6 : Admissible (L-2) qe6 := canonical_admissible _ _ _ earlierRows.first
  have adE7 : Admissible (L-2) qe7 := canonical_admissible _ _ _ earlierRows.second
  have adE8 : Admissible (L-2) qe8 := canonical_admissible _ _ _ earlierRows.third
  have adQ : Admissible J qq := canonical_admissible _ _ _ earlierRows.fourth.earlier
  have roomQ : 8≤J := by
    have width := earlierRows.fourth.width_step
    omega
  have vEight := supplied_nonfull_B_one_zero_low_carry_sixth_eight
    t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier bOne jZero lowCarry
  have fNine := supplied_nonfull_B_second_sixth_nine t L m d e f g u v sixth
  have lowFifth : qv 4=
      1+9*DecimalDigits.carry qv (L-2-4) := by
    simpa only [jZero,Nat.mul_zero,Nat.add_zero] using earlier.current_fifth
  obtain ⟨_gNine,uNine,gLow6,gHigh6,uLow6,uHigh6,vSixth,vLow6,_values⟩ :=
    supplied_nonfull_B_low_fifth_sixth_ports
      t L m d e f g u v sixth fNine lowFifth
  have vUpper5 : DecimalDigits.carry qv (L-2-5)=0 := by omega
  have vLow6Zero : DecimalDigits.carry qv 6=0 := vLow6.trans vUpper5
  obtain ⟨word,member,wordF⟩ := original.second_language
  have wordOne : word.getD 1 0=9 := by
    have value := ZeroGapBWhole.prefix_value qf (m+4) (2::17::word)
      wordF 3 (by have := original.gap; omega)
    change qf 3=word.getD 1 0 at value
    exact value.symm.trans fifth.second_fourth
  have wordTwo : word.getD 2 0=9 := by
    have value := ZeroGapBWhole.prefix_value qf (m+4) (2::17::word)
      wordF 4 (by have := original.gap; omega)
    change qf 4=word.getD 2 0 at value
    exact value.symm.trans sixth.second_fifth
  have wordThree : word.getD 3 0=9 := by
    have value := ZeroGapBWhole.prefix_value qf (m+4) (2::17::word)
      wordF 5 (by have := original.gap; omega)
    change qf 5=word.getD 3 0 at value
    exact value.symm.trans fNine
  have fNextSmall : qf 6≤9 := by
    have value := ZeroGapBWhole.prefix_value qf (m+4) (2::17::word)
      wordF 6 (by have := original.gap; omega)
    change qf 6=word.getD 4 0 at value
    rw [value]
    exact grammar_after_three_nines_small m word original.gap member wordOne wordTwo wordThree
  have eLow5 : DecimalDigits.carry qe6 5=0 := by
    simpa only [bOne] using earlier.first_next.1
  have eHigh5 : DecimalDigits.carry qe6 (L-2-5)=1 := by
    simpa only [jZero,lowCarry] using earlier.first_next.2
  have fLow5 : DecimalDigits.carry qe7 5=0 := by
    simpa only [bOne] using earlier.second_next.1
  have fHigh5 : DecimalDigits.carry qe7 (L-2-5)=0 := by
    simpa only [bOne,jZero,lowCarry] using earlier.second_next.2
  have aLow5 : DecimalDigits.carry qe8 5=1 := earlier.third_next.1.trans bOne
  have aHigh5 : DecimalDigits.carry qe8 (L-2-5)=1 := by
    simpa only [bOne,jZero,if_neg (by decide : ¬ (1:Nat)=0)] using earlier.third_next.2
  have cellE5 := nonfullLargeOneCell[ng_cell] qe6 (L-2) 5 0 1 8
    adE6 (by omega) earlierRows.first_mode eLow5 eHigh5
    ((earlierRows.first_columns 5 (by omega)).trans vEight)
  have cellF5 := nonfullLargeOneCell[ng_cell] qe7 (L-2) 5 0 0 (qe6 5)
    adE7 (by omega) earlierRows.second_mode fLow5 fHigh5
    (earlierRows.second_columns 5 (by omega))
  have cellA5 := nonfullLargeOneCell[ng_cell] qe8 (L-2) 5 1 1 (qe7 5)
    adE8 (by omega) earlierRows.third_mode aLow5 aHigh5
    (earlierRows.third_columns 5 (by omega))
  obtain ⟨_eValue,eLow6,eHigh6,_fValue,fLow6,fHigh6,aValue,aLow6,aHigh6⟩ :=
    backward_zero_eight_sixth_ports
      (qe6 5) (qe7 5) (qe8 5)
      (DecimalDigits.carry qe6 6) (DecimalDigits.carry qe6 (L-2-6))
      (DecimalDigits.carry qe7 6) (DecimalDigits.carry qe7 (L-2-6))
      (DecimalDigits.carry qe8 6) (DecimalDigits.carry qe8 (L-2-6))
      cellE5 cellF5 cellA5
  have gCell := nonfullLargeOneCell[ng_cell] qg L 6 1 0 (qf 6)
    adG (by omega) original.third_mode gLow6 gHigh6
    (original.third_columns 6 (by omega))
  have growU := nonfullLargeOneGrowing[growing_row]
    (L-1) L qu qg adU (by omega) original.fourth_mode
    original.fourth_columns 6 (by omega) (by omega)
  change qg 6=(qu 6+DecimalDigits.carry qu 6)%10+
    (qu 5+DecimalDigits.carry qu (L-1-6))%10 at growU
  rw [uLow6,uNine,uHigh6] at growU
  have uEmission : qg 6=qu 6%10 := by simpa using growU
  have growV := nonfullLargeOneGrowing[growing_row]
    (L-2) (L-1) qv qu adV (by omega) original.fifth_mode
    original.fifth_columns 6 (by omega) (by omega)
  change qu 6=(qv 6+DecimalDigits.carry qv 6)%10+
    (qv 5+DecimalDigits.carry qv (L-2-6))%10 at growV
  rw [vLow6Zero,vEight] at growV
  have vEmission : qu 6=qv 6%10+(8+DecimalDigits.carry qv (L-2-6))%10 := by
    simpa using growV
  have cellE6 := nonfullLargeOneCell[ng_cell] qe6 (L-2) 6 1 0 (qv 6)
    adE6 (by omega) earlierRows.first_mode eLow6 eHigh6
    (earlierRows.first_columns 6 (by omega))
  have cellF6 := nonfullLargeOneCell[ng_cell] qe7 (L-2) 6 0 0 (qe6 6)
    adE7 (by omega) earlierRows.second_mode fLow6 fHigh6
    (earlierRows.second_columns 6 (by omega))
  have cellA6 := nonfullLargeOneCell[ng_cell] qe8 (L-2) 6 1 0 (qe7 6)
    adE8 (by omega) earlierRows.third_mode aLow6 aHigh6
    (earlierRows.third_columns 6 (by omega))
  have aSmall := coupled_zero_eight_seventh_small
    (qf 6) (qg 6) (qu 6) (qv 6) (qe6 6) (qe7 6) (qe8 6)
    (DecimalDigits.carry qg 7) (DecimalDigits.carry qg (L-7))
    (DecimalDigits.carry qe6 7) (DecimalDigits.carry qe6 (L-2-7))
    (DecimalDigits.carry qe7 7) (DecimalDigits.carry qe7 (L-2-7))
    (DecimalDigits.carry qe8 7) (DecimalDigits.carry qe8 (L-2-7))
    (DecimalDigits.carry qv (L-2-6))
    fNextSmall (adU.2.2.1 6 (by omega)) (adV.2.2.1 6 (by omega))
    (carry_bounded qv (L-2) adV.2.2.1 (L-2-6) (by omega))
    gCell uEmission vEmission cellE6 cellF6 cellA6
  have q4 : qq 4=7+9*r := by
    simpa only [bOne,jZero,lowCarry,Nat.mul_zero,Nat.add_zero] using earlier.source_fifth
  have qLow5 : DecimalDigits.carry qq 5=r := earlier.source_lower_five
  have rBit : r<2 := earlier.source_reflected_four_bit
  have zBit : z<2 := earlier.source_reflected_five_bit
  have nBit : n<2 := by
    have := carry_bounded qq J adQ.2.2.1 (J-6) (by omega)
    omega
  have growQ5 := nonfullLargeOneGrowing[growing_row]
    J (L-2) qq qe8 adQ earlierRows.fourth.width_step
    earlierRows.fourth.mode earlierRows.fourth.columns 5 (by omega) (by omega)
  change qe8 5=(qq 5+DecimalDigits.carry qq 5)%10+
    (qq 4+DecimalDigits.carry qq (J-5))%10 at growQ5
  rw [aValue,qLow5,q4] at growQ5
  have previousReverse := (folded_carry_transition qq J 4
    (by omega) adQ.2.2.2.1).2
  rw [q4,show J-1-4=J-5 by omega] at previousReverse
  have previousCarry : SevenColumn.carry (7+9*r) z=r := previousReverse.symm
  have currentReverse := (folded_carry_transition qq J 5
    (by omega) adQ.2.2.2.1).2
  rw [show J-1-5=J-6 by omega] at currentReverse
  have currentCarry : SevenColumn.carry (qq 5) n=z := currentReverse.symm
  have balance := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
    7 6 r (qq 5) z n (by decide) (by decide) rBit
    (by have := adQ.2.2.1 5 (by omega); omega) zBit nBit
    previousCarry growQ5 currentCarry
  have qLow6 : DecimalDigits.carry qq 6=z := by
    change (qq 5+DecimalDigits.carry qq 5)/10=z
    rw [qLow5]
    exact balance.2
  have previousSix : SevenColumn.carry (6+9*z) n=z := by
    rw [←balance.1]
    exact currentCarry
  have growQ6 := nonfullLargeOneGrowing[growing_row]
    J (L-2) qq qe8 adQ earlierRows.fourth.width_step
    earlierRows.fourth.mode earlierRows.fourth.columns 6 (by omega) (by omega)
  change qe8 6=(qq 6+DecimalDigits.carry qq 6)%10+
    (qq 5+DecimalDigits.carry qq (J-6))%10 at growQ6
  rw [qLow6,balance.1] at growQ6
  have bounds := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
    6 z (qe8 6) (qq 6) n zBit nBit previousSix growQ6
  have lower := bounds.1
  omega


theorem supplied_nonfull_B_one_zero_low_carry_seventh_ports
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneFifthEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (bOne : b=1) (jZero : j=0)
    (lowCarry : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=0) :
    columnSum v (L-2) 5=8 ∧
    columnSum e9 J 5=6+9*DecimalDigits.carry (columnSum e9 J) (J-5) ∧
    DecimalDigits.carry (columnSum e9 J) 6=
      DecimalDigits.carry (columnSum e9 J) (J-5) ∧
    (columnSum e9 J 6=3+9*DecimalDigits.carry (columnSum e9 J) (J-6) ∨
     columnSum e9 J 6=4+9*DecimalDigits.carry (columnSum e9 J) (J-6) ∨
     columnSum e9 J 6=5+9*DecimalDigits.carry (columnSum e9 J) (J-6)) ∧
    DecimalDigits.carry (columnSum e9 J) 7=
      DecimalDigits.carry (columnSum e9 J) (J-6) := by
  exact False.elim (supplied_nonfull_B_one_zero_low_carry_impossible
    t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier bOne jZero lowCarry)


#print axioms P196.Actual196NongrowthAdjacency.NonfullBZeroFifthCarrySixthRestriction.supplied_nonfull_B_one_zero_low_carry_sixth_eight
#print axioms P196.Actual196NongrowthAdjacency.NonfullBZeroFifthCarrySixthRestriction.supplied_nonfull_B_one_zero_low_carry_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBZeroFifthCarrySixthRestriction.supplied_nonfull_B_one_zero_low_carry_seventh_ports

end P196.Actual196NongrowthAdjacency.NonfullBZeroFifthCarrySixthRestriction
