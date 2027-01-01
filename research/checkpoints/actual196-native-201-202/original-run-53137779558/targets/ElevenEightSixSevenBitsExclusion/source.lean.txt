import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingContinuation
import P196.Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion
import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail
import P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory

/-! SOURCE_ONLY_NATIVE_PENDING.
Exclude the remaining v=0 growing-seven actual family. The original
ThirdGrowingFour and Continuation theorems supply all first-four-column
transport. A structural projection joins the new fifth cells on those
SAME canonical rows. The terminal growing bound reuses the complete
original three-cell source theorem, including its terminal reverse port.
-/
namespace P196.Actual196NongrowthAdjacency.ElevenEightSixSevenBitsExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingFour
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingContinuation
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "growingSevenFourOld[" n:ident "]" : term => do
  let supplier := `P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingFour
  let owner := `Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingFour
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

macro "growingSevenZeroOld[" n:ident "]" : term => do
  let supplier := `P196.Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion
  let owner := `Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

macro "growingSevenTailOld[" n:ident "]" : term => do
  let supplier := `P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail
  let owner := `Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

/-- Project only the fourth and fifth constructor equations from the
supplied first-four source prefix; no inverse arithmetic is repeated. -/
private theorem fourth_fifth_from_known_four
    (v0 v1 v2 v3 v4 a0 a1 a2 a3 : Nat) (q : Nat → Nat)
    (first : wordPrefix q 4=[a0,a1,a2,a3])
    (history : NoOverflow [v0,v1,v2,v3,v4] (wordPrefix q 5) 0 0) :
    ∃ z r, z<2 ∧ r<2 ∧ q 4<19 ∧
      v3=lowDigit a3 (SevenColumn.carry a2
        (SevenColumn.carry a1 (SevenColumn.carry a0 0)))+lowDigit a3 z ∧
      SevenColumn.carry (q 4) r=z ∧
      v4=lowDigit (q 4) (SevenColumn.carry a3 (SevenColumn.carry a2
        (SevenColumn.carry a1 (SevenColumn.carry a0 0))))+lowDigit (q 4) r := by
  have e0 : q 0=a0 := congrArg (fun xs : List Nat => xs.getD 0 0) first
  have e1 : q 1=a1 := congrArg (fun xs : List Nat => xs.getD 1 0) first
  have e2 : q 2=a2 := congrArg (fun xs : List Nat => xs.getD 2 0) first
  have e3 : q 3=a3 := congrArg (fun xs : List Nat => xs.getD 3 0) first
  change NoOverflow [v0,v1,v2,v3,v4] [q 0,q 1,q 2,q 3,q 4] 0 0 at history
  rw [e0,e1,e2,e3] at history
  obtain ⟨x0,z0,s1,word0,_hx0,_hz0,_hy0,_hv0,tail0⟩ :=
    fourThirteenOld[nongrowing_uncons] history
  rcases List.cons.inj word0 with ⟨rfl,rfl⟩
  obtain ⟨x1,z1,s2,word1,_hx1,_hz1,_hy1,_hv1,tail1⟩ :=
    fourThirteenOld[nongrowing_uncons] tail0
  rcases List.cons.inj word1 with ⟨rfl,rfl⟩
  obtain ⟨x2,z2,s3,word2,_hx2,_hz2,_hy2,_hv2,tail2⟩ :=
    fourThirteenOld[nongrowing_uncons] tail1
  rcases List.cons.inj word2 with ⟨rfl,rfl⟩
  obtain ⟨x3,z3,s4,word3,_hx3,hz3,_hy3,hv3,tail3⟩ :=
    fourThirteenOld[nongrowing_uncons] tail2
  rcases List.cons.inj word3 with ⟨rfl,rfl⟩
  obtain ⟨x4,z4,s5,word4,hx4,hz4,hy4,hv4,_tail4⟩ :=
    fourThirteenOld[nongrowing_uncons] tail3
  rcases List.cons.inj word4 with ⟨rfl,rfl⟩
  exact ⟨z3,z4,hz3,hz4,hx4,hv3,hy4,hv4⟩

private theorem extend_known_four
    (q : Nat → Nat) (a b c d e : Nat)
    (first : wordPrefix q 4=[a,b,c,d]) (last : q 4=e) :
    wordPrefix q 5=[a,b,c,d,e] := by
  have e0 : q 0=a := congrArg (fun xs : List Nat => xs.getD 0 0) first
  have e1 : q 1=b := congrArg (fun xs : List Nat => xs.getD 1 0) first
  have e2 : q 2=c := congrArg (fun xs : List Nat => xs.getD 2 0) first
  have e3 : q 3=d := congrArg (fun xs : List Nat => xs.getD 3 0) first
  change [q 0,q 1,q 2,q 3,q 4]=[a,b,c,d,e]
  rw [e0,e1,e2,e3,last]

private theorem one_eight_ten_seven_growing_bound
    (V : Nat) (s : List Nat)
    (history : OverflowTail [8,10,7,V] s 10 1 1) : V≤14 := by
  obtain ⟨a,p,_s1,_word1,ha,hp,hy1,hv1,tail1⟩ :=
    fourThirteenOld[overflow_uncons] history
  obtain ⟨b,q,_s2,_word2,hb,hq,hy2,hv2,tail2⟩ :=
    fourThirteenOld[overflow_uncons] tail1
  obtain ⟨c,r,_s3,_word3,hc,hr,hy3,hv3,tail3⟩ :=
    fourThirteenOld[overflow_uncons] tail2
  have short : OverflowTail [8,10,7] [a,b,c] 10 1 1 :=
    .cons ha hp hy1 hv1
      (.cons hb hq hy2 hv2 (.cons hc hr hy3 hv3 (.nil tail3.outer_carry)))
  obtain ⟨A,B,C,abit,bbit,cbit,source⟩ :=
    one_eight_ten_plus_growing_source 0 0 (by decide) (by decide) [a,b,c] short
  have ea : a=7+9*A := congrArg (fun xs : List Nat => xs.getD 0 0) source
  have eb : b=3+9*B := congrArg (fun xs : List Nat => xs.getD 1 0) source
  have ec : c=4+9*C := congrArg (fun xs : List Nat => xs.getD 2 0) source
  obtain ⟨d,z,_s4,_word4,_hd,hz,_hy4,hv4,_tail4⟩ :=
    fourThirteenOld[overflow_uncons] tail3
  have lower : SevenColumn.carry c
      (SevenColumn.carry b (SevenColumn.carry a 1))=C := by
    rw [ea,eb,ec]
    simp only [SevenColumn.carry]
    omega
  have reverse : SevenColumn.carry (4+9*C) z=C := by
    simp only [SevenColumn.carry]
    omega
  have emitted : V=lowDigit d C+lowDigit (4+9*C) z := by
    rw [lower,ec] at hv4
    exact hv4
  exact (growing_output_bounds 4 C V d z cbit hz reverse emitted).2

/-- Exclude the own five-column actual family without a caller clock bound.
The original first-four transport determines every selected row's mode. -/
theorem actual_eleven_eight_six_seven_bits_impossible
    (t L w u : Nat) (d : Nat → Nat)
    (wBit : w<2) (uBit : u<2) (order : u≤w) (room : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[11,8,6,7+9*w,9*u]) : False := by
  have wide : 6≤L := by
    apply Classical.byContradiction
    intro narrow
    have five : L=5 := by omega
    have first : columnSum d L 0=11 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) word
    have last : columnSum d L 4=9*u :=
      congrArg (fun xs : List Nat => xs.getD 4 0) word
    have reflected := DecimalDigits.columnSum_symmetric d L 0 (by omega)
    have index : L-1-0=4 := by omega
    rw [index] at reflected
    omega
  have positive := actual_width_four_positive t L d (by omega) can
  obtain ⟨e,K,canE,widthE,columnsE⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d positive can
  let qE := columnSum e K
  have adE : Admissible K qE := canonical_admissible _ _ _ canE
  change nextWidth qE K=L at widthE
  have capE : nextWidth qE K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have roomE : 5≤K := by omega
  have imageE := (fourThirteenOld[image_five] qE K L d room columnsE).trans word
  have imageE4 : wordPrefix (nextColumns qE K) 4=[11,8,6,7+9*w] :=
    growingSevenFourOld[first_four_of_five] _ _ _ _ _ _ imageE
  obtain ⟨zeroE,shapeE⟩ := eleven_eight_four_forward_source
    1 0 w (by decide) (by decide) (by omega) qE K adE (by omega) imageE4
  have sameE : K=L := by simpa [nextWidth,zeroE] using widthE
  have wordE4 : wordPrefix qE 4=[5,14,2,13+5*w] := by simpa using shapeE
  have positiveE := actual_width_four_positive (t-1) K e (by omega) canE
  obtain ⟨f,H,canF,sameF,widthF,columnsF,zeroF,bound,shapeF⟩ :=
    actual_five_fourteen_small_previous 1 0 w (t-1) K e
      (by decide) (by decide) (by omega) (by omega) (by omega) canE wordE4
  have wZero : w=0 := by omega
  have uZero : u=0 := by omega
  subst w
  subst u
  have fixedE4 : wordPrefix qE 4=[5,14,2,13] := by simpa using wordE4
  have noE := fourThirteenOld[nongrowing_five] qE K [11,8,6,7,0]
    adE roomE zeroE imageE
  obtain ⟨zE,rE,zEbit,rEbit,fifthEbound,fourthE,reverseE,emittedE⟩ :=
    fourth_fifth_from_known_four 11 8 6 7 0 5 14 2 13 qE fixedE4 noE
  have zEOne : zE=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at fourthE
    omega
  have revE : SevenColumn.carry (qE 4) rE=1 := by
    simpa only [zEOne] using reverseE
  have emitE : 0=lowDigit (qE 4) 1+lowDigit (qE 4) rE := by
    simpa only [SevenColumn.carry] using emittedE
  have fifthE : qE 4=9 :=
    (growingSevenZeroOld[zero_one_one_ports] (qE 4) rE
      fifthEbound rEbit revE emitE).1
  have wordE5 := extend_known_four qE 5 14 2 13 9 fixedE4 fifthE
  let qF := columnSum f H
  have adF : Admissible H qF := canonical_admissible _ _ _ canF
  have fixedF4 : wordPrefix qF 4=[2,17,0,16] := by simpa using shapeF
  have imageF := (fourThirteenOld[image_five] qF H K e (by omega) columnsF).trans wordE5
  have noF := fourThirteenOld[nongrowing_five] qF H [5,14,2,13,9]
    adF (by omega) zeroF imageF
  obtain ⟨zF,rF,zFbit,rFbit,fifthFbound,fourthF,reverseF,emittedF⟩ :=
    fourth_fifth_from_known_four 5 14 2 13 9 2 17 0 16 qF fixedF4 noF
  have zFOne : zF=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at fourthF
    omega
  have revF : SevenColumn.carry (qF 4) rF=1 := by
    simpa only [zFOne] using reverseF
  have emitF : 9=lowDigit (qF 4) 1+lowDigit (qF 4) rF := by
    simpa only [SevenColumn.carry] using emittedF
  have fifthF : qF 4=14 :=
    growingSevenTailOld[nine_one_one_source] (qF 4) rF fifthFbound rFbit revF emitF
  have wordF5 := extend_known_four qF 2 17 0 16 14 fixedF4 fifthF
  have positiveF := actual_width_four_positive ((t-1)-1) H f (by omega) canF
  obtain ⟨g,J,canG,sameG,widthG,columnsG,zeroG,shapeG⟩ :=
    actual_two_seventeen_zero_three_previous 1 0 0 ((t-1)-1) H f
      (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) canF fixedF4
  let qG := columnSum g J
  have adG : Admissible J qG := canonical_admissible _ _ _ canG
  have fixedG4 : wordPrefix qG 4=[1,8,10,7] := by simpa using shapeG
  have imageG := (fourThirteenOld[image_five] qG J H f (by omega) columnsG).trans wordF5
  have noG := fourThirteenOld[nongrowing_five] qG J [2,17,0,16,14]
    adG (by omega) zeroG imageG
  obtain ⟨zG,rG,zGbit,rGbit,fifthGbound,fourthG,reverseG,emittedG⟩ :=
    fourth_fifth_from_known_four 2 17 0 16 14 1 8 10 7 qG fixedG4 noG
  have zGOne : zG=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at fourthG
    omega
  have revG : SevenColumn.carry (qG 4) rG=1 := by
    simpa only [zGOne] using reverseG
  have emitG : 14=lowDigit (qG 4) 0+lowDigit (qG 4) rG := by
    simpa only [SevenColumn.carry] using emittedG
  have fifthG : qG 4=17 := by
    have result := nongrowing_inverse_unique 14 (qG 4) 0 1 rG
      (by decide) (by decide) (by decide) fifthGbound (by decide) rGbit revG emitG
    simpa using result.1
  have wordG5 := extend_known_four qG 1 8 10 7 17 fixedG4 fifthG
  have positiveG := actual_width_four_positive (((t-1)-1)-1) J g (by omega) canG
  have headG : columnSum g J 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) wordG5
  obtain ⟨h,N,canH,widthH,columnsH,oneH⟩ :=
    actual_head_one_growing_predecessor (((t-1)-1)-1) J g positiveG
      (by omega) canG headG
  let qH := columnSum h N
  have adH : Admissible N qH := canonical_admissible _ _ _ canH
  change nextWidth qH N=J at widthH
  change DecimalDigits.carry qH N=1 at oneH
  have sameH : N+1=J := by simpa [nextWidth,oneH] using widthH
  have imageH := (fourThirteenOld[image_five] qH N J g (by omega) columnsH).trans wordG5
  obtain ⟨_headH,tailH⟩ := fourThirteenOld[growing_five_frame]
    1 8 10 7 17 (by decide) (by decide) qH N adH (by omega) oneH imageH
  have impossible := one_eight_ten_seven_growing_bound 17 _ tailH
  omega

#print axioms actual_eleven_eight_six_seven_bits_impossible
end P196.Actual196NongrowthAdjacency.ElevenEightSixSevenBitsExclusion
