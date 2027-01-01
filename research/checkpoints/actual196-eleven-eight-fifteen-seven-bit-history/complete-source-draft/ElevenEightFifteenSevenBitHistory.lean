import P196.Actual196NongrowthAdjacency.ElevenEightSixSevenBitsExclusion

/-! SOURCE_ONLY_UNCOMPILED.
The surviving v=1 growing-seven branch. These new fifth-cell joins reuse
the original structural projection and scalar port contracts. Original
first-four theorems attach them to the SAME supplied actual rows.
No existing first-four or scalar proof is duplicated.
-/
namespace P196.Actual196NongrowthAdjacency.ElevenEightFifteenSevenBitHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingFour
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingContinuation
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.ElevenEightSixSevenBitsExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "vonePreviousOld[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.ElevenEightSixSevenBitsExclusion
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

private theorem first_fifth
    (w u : Nat) (wBit : w<2) (uBit : u<2) (order : u≤w)
    (q : Nat → Nat) (first : wordPrefix q 4=[5,14,7,3+5*w])
    (history : NoOverflow [11,8,15,7+9*w,9*u] (wordPrefix q 5) 0 0) :
    q 4=10*(1-w)+4*u := by
  obtain ⟨z,r,zbit,rbit,bound,fourth,reverse,emitted⟩ :=
    vonePreviousOld[fourth_fifth_from_known_four]
      11 8 15 (7+9*w) (9*u) 5 14 7 (3+5*w) q first history
  have zValue : z=1-w := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at fourth
    omega
  have lower : SevenColumn.carry (3+5*w)
      (SevenColumn.carry 7 (SevenColumn.carry 14 (SevenColumn.carry 5 0)))=0 := by
    simp only [SevenColumn.carry]
    omega
  have rev : SevenColumn.carry (q 4) r=1-w := reverse.trans zValue
  have emit : 9*u=lowDigit (q 4) 0+lowDigit (q 4) r := by
    rw [lower] at emitted
    exact emitted
  by_cases wZero : w=0
  · subst w
    have uZero : u=0 := by omega
    subst u
    have value := (growingSevenZeroOld[zero_zero_one_ports] (q 4) r
      bound rbit (by simpa using rev) (by simpa using emit)).1
    exact value
  · have wOne : w=1 := by omega
    subst w
    by_cases uZero : u=0
    · subst u
      have value := (growingSevenZeroOld[zero_zero_ports] (q 4) r
        bound rbit (by simpa using rev) (by simpa using emit)).1
      exact value
    · have uOne : u=1 := by omega
      subst u
      have value := (nine_zero_ports (q 4) r
        bound rbit (by simpa using rev) (by simpa using emit)).1
      exact value

private theorem second_fifth
    (w u : Nat) (wBit : w<2) (uBit : u<2) (order : u≤w)
    (q : Nat → Nat) (first : wordPrefix q 4=[2,17,3,1+3*w])
    (history : NoOverflow [5,14,7,3+5*w,10*(1-w)+4*u] (wordPrefix q 5) 0 0) :
    q 4=15*(1-w)+2*u := by
  obtain ⟨z,r,zbit,rbit,bound,fourth,reverse,emitted⟩ :=
    vonePreviousOld[fourth_fifth_from_known_four]
      5 14 7 (3+5*w) (10*(1-w)+4*u) 2 17 3 (1+3*w) q first history
  have zValue : z=1-w := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at fourth
    omega
  have lower : SevenColumn.carry (1+3*w)
      (SevenColumn.carry 3 (SevenColumn.carry 17 (SevenColumn.carry 2 0)))=0 := by
    simp only [SevenColumn.carry]
    omega
  have rev : SevenColumn.carry (q 4) r=1-w := reverse.trans zValue
  have emit : 10*(1-w)+4*u=lowDigit (q 4) 0+lowDigit (q 4) r := by
    rw [lower] at emitted
    exact emitted
  by_cases wZero : w=0
  · subst w
    have uZero : u=0 := by omega
    subst u
    have value := (nongrowing_inverse_unique 10 (q 4) 0 1 r
      (by decide) (by decide) (by decide) bound (by decide) rbit
      (by simpa using rev) (by simpa using emit)).1
    exact value
  · have wOne : w=1 := by omega
    subst w
    by_cases uZero : u=0
    · subst u
      have value := (growingSevenZeroOld[zero_zero_ports] (q 4) r
        bound rbit (by simpa using rev) (by simpa using emit)).1
      exact value
    · have uOne : u=1 := by omega
      subst u
      have value := (nongrowing_inverse_unique 4 (q 4) 0 0 r
        (by decide) (by decide) (by decide) bound (by decide) rbit
        (by simpa using rev) (by simpa using emit)).1
      exact value

private theorem third_fifth
    (w u : Nat) (wBit : w<2) (uBit : u<2) (order : u≤w)
    (q : Nat → Nat) (first : wordPrefix q 4=[1,8,11,10+w])
    (history : NoOverflow [2,17,3,1+3*w,15*(1-w)+2*u] (wordPrefix q 5) 0 0) :
    q 4=7+2*w+u := by
  obtain ⟨z,r,zbit,rbit,bound,fourth,reverse,emitted⟩ :=
    vonePreviousOld[fourth_fifth_from_known_four]
      2 17 3 (1+3*w) (15*(1-w)+2*u) 1 8 11 (10+w) q first history
  have zValue : z=w := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at fourth
    omega
  have lower : SevenColumn.carry (10+w)
      (SevenColumn.carry 11 (SevenColumn.carry 8 (SevenColumn.carry 1 0)))=1 := by
    simp only [SevenColumn.carry]
    omega
  have rev : SevenColumn.carry (q 4) r=w := reverse.trans zValue
  have emit : 15*(1-w)+2*u=lowDigit (q 4) 1+lowDigit (q 4) r := by
    rw [lower] at emitted
    exact emitted
  by_cases wZero : w=0
  · subst w
    have uZero : u=0 := by omega
    subst u
    have value := (nongrowing_inverse_unique 15 (q 4) 1 0 r
      (by decide) (by decide) (by decide) bound (by decide) rbit
      (by simpa using rev) (by simpa using emit)).1
    exact value
  · have wOne : w=1 := by omega
    subst w
    by_cases uZero : u=0
    · subst u
      have value := (growingSevenZeroOld[zero_one_one_ports] (q 4) r
        bound rbit (by simpa using rev) (by simpa using emit)).1
      exact value
    · have uOne : u=1 := by omega
      subst u
      have value := (nongrowing_inverse_unique 2 (q 4) 1 1 r
        (by decide) (by decide) (by decide) bound (by decide) rbit
        (by simpa using rev) (by simpa using emit)).1
      exact value

theorem vone_growing_source
    (w u : Nat) (wBit : w<2) (uBit : u<2) (s : List Nat)
    (history : OverflowTail [8,11,10+w,7+2*w+u] s 10 1 1) :
    ∃ a b c z, a<2 ∧ b<2 ∧ c<2 ∧ z<2 ∧
      s=[7+9*a,4+9*b,6+w+9*c,1+w+u+9*z] := by
  obtain ⟨a,p,_s1,word1,ha,hp,hy1,hv1,tail1⟩ :=
    fourThirteenOld[overflow_uncons] history
  obtain ⟨b,q,_s2,word2,hb,hq,hy2,hv2,tail2⟩ :=
    fourThirteenOld[overflow_uncons] tail1
  obtain ⟨c,r,_s3,word3,hc,hr,hy3,hv3,tail3⟩ :=
    fourThirteenOld[overflow_uncons] tail2
  have short : OverflowTail [8,11,10+w] [a,b,c] 10 1 1 :=
    .cons ha hp hy1 hv1
      (.cons hb hq hy2 hv2 (.cons hc hr hy3 hv3 (.nil tail3.outer_carry)))
  obtain ⟨A,B,C,abit,bbit,cbit,source⟩ :=
    one_eight_ten_plus_growing_source 1 w (by decide) (by omega) [a,b,c] short
  have ea : a=7+9*A := congrArg (fun xs : List Nat => xs.getD 0 0) source
  have eb : b=4+9*B := congrArg (fun xs : List Nat => xs.getD 1 0) source
  have ec : c=6+w+9*C := congrArg (fun xs : List Nat => xs.getD 2 0) source
  obtain ⟨d,z,_s4,word4,hd,hz,_hy4,hv4,tail4⟩ :=
    fourThirteenOld[overflow_uncons] tail3
  have lower : SevenColumn.carry c
      (SevenColumn.carry b (SevenColumn.carry a 1))=C := by
    rw [ea,eb,ec]
    simp only [SevenColumn.carry]
    omega
  have reverse : SevenColumn.carry (6+w+9*C) z=C := by
    simp only [SevenColumn.carry]
    omega
  rw [lower,ec] at hv4
  have emitted : (6+w)+(1+w+u)=lowDigit d C+lowDigit (6+w+9*C) z := by
    omega
  obtain ⟨nextPort,nextBit,nextReverse⟩ := tail4.outer_carry
  obtain ⟨ed,_lastLower⟩ := growing_source_balance (6+w) (1+w+u) C d z nextPort
    (by omega) (by omega) cbit hd hz nextBit reverse emitted nextReverse
  cases tail4
  refine ⟨A,B,C,z,abit,bbit,cbit,hz,?_⟩
  rw [word1,word2,word3,word4,ea,eb,ec,ed]

/-- Complete SAME-row incoming history, including every actual map and mode. -/
def VoneIncomingHistory
    (t L w u : Nat) (d e : Nat → Nat) (K : Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 10≤L ∧ w<2 ∧ u<2 ∧ u≤w ∧
  wordPrefix (columnSum d L) 5=[11,8,15,7+9*w,9*u] ∧
  PreviousColumnRow t L d e K 0 ∧ K=L ∧
  wordPrefix (columnSum e K) 5=[5,14,7,3+5*w,10*(1-w)+4*u] ∧
  NoOverflow [11,8,15,7+9*w,9*u] (wordPrefix (columnSum e K) 5) 0 0 ∧
  ∃ f H g J h N,
    PreviousColumnRow (t-1) K e f H 0 ∧ H=K ∧
    wordPrefix (columnSum f H) 5=[2,17,3,1+3*w,15*(1-w)+2*u] ∧
    NoOverflow [5,14,7,3+5*w,10*(1-w)+4*u]
      (wordPrefix (columnSum f H) 5) 0 0 ∧
    PreviousColumnRow ((t-1)-1) H f g J 0 ∧ J=H ∧
    wordPrefix (columnSum g J) 5=[1,8,11,10+w,7+2*w+u] ∧
    NoOverflow [2,17,3,1+3*w,15*(1-w)+2*u]
      (wordPrefix (columnSum g J) 5) 0 0 ∧
    PreviousColumnRow (((t-1)-1)-1) J g h N 1 ∧ N+1=J ∧ 9≤N ∧
    OverflowTail [8,11,10+w,7+2*w+u]
      (segment (columnSum h N) 1 4) 10 1 1 ∧
    ∃ a b c z, a<2 ∧ b<2 ∧ c<2 ∧ z<2 ∧
      wordPrefix (columnSum h N) 5=[10,7+9*a,4+9*b,6+w+9*c,1+w+u+9*z]


/-- Extend the supplied first nongrowing predecessor. All further rows are
actual predecessors of that SAME row; every width bound is derived internally. -/
theorem refine_supplied_vone_history
    (t L w u : Nat) (d e : Nat → Nat) (K : Nat)
    (wBit : w<2) (uBit : u<2) (order : u≤w) (room : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[11,8,15,7+9*w,9*u])
    (previous : PreviousColumnRow t L d e K 0) :
    VoneIncomingHistory t L w u d e K := by
  have retained := previous
  have six : 6≤L := by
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
  obtain ⟨canE,widthE,columnsE,zeroE⟩ := previous
  let qE := columnSum e K
  have adE : Admissible K qE := canonical_admissible _ _ _ canE
  change nextWidth qE K=L at widthE
  change DecimalDigits.carry qE K=0 at zeroE
  have sameE : K=L := by simpa [nextWidth,zeroE] using widthE
  have imageE := (fourThirteenOld[image_five] qE K L d room columnsE).trans word
  have imageE4 : wordPrefix (nextColumns qE K) 4=[11,8,15,7+9*w] :=
    growingSevenFourOld[first_four_of_five] _ _ _ _ _ _ imageE
  obtain ⟨_originalModeE,shapeE⟩ := eleven_eight_four_forward_source
    1 1 w (by decide) (by decide) (by omega) qE K adE (by omega) imageE4
  have normalizeE : 12+1+5*w-10*1=3+5*w := by omega
  have wordE4 : wordPrefix qE 4=[5,14,7,3+5*w] := by
    simpa only [normalizeE] using shapeE
  have noE := fourThirteenOld[nongrowing_five] qE K [11,8,15,7+9*w,9*u]
    adE (by omega) zeroE imageE
  have fifthE := first_fifth w u wBit uBit order qE wordE4 noE
  have wordE5 := vonePreviousOld[extend_known_four]
    qE 5 14 7 (3+5*w) (10*(1-w)+4*u) wordE4 fifthE
  have positiveE := actual_width_four_positive (t-1) K e (by omega) canE
  obtain ⟨f,H,canF,sameF,widthF,columnsF,zeroF,bound,shapeF⟩ :=
    actual_five_fourteen_small_previous 1 1 w (t-1) K e
      (by decide) (by decide) (by omega) (by omega) (by omega) canE shapeE
  let qF := columnSum f H
  have adF : Admissible H qF := canonical_admissible _ _ _ canF
  have normalizeF : 10*(1-1)+(12+1+5*w-10*1)/2=1+3*w := by omega
  have wordF4 : wordPrefix qF 4=[2,17,3,1+3*w] := by
    simpa only [normalizeF] using shapeF
  have imageF := (fourThirteenOld[image_five] qF H K e (by omega) columnsF).trans wordE5
  have noF := fourThirteenOld[nongrowing_five]
    qF H [5,14,7,3+5*w,10*(1-w)+4*u] adF (by omega) zeroF imageF
  have fifthF := second_fifth w u wBit uBit order qF wordF4 noF
  have wordF5 := vonePreviousOld[extend_known_four]
    qF 2 17 3 (1+3*w) (15*(1-w)+2*u) wordF4 fifthF
  have positiveF := actual_width_four_positive ((t-1)-1) H f (by omega) canF
  obtain ⟨g,J,canG,sameG,widthG,columnsG,zeroG,shapeG⟩ :=
    actual_two_seventeen_zero_three_previous 1 1 w ((t-1)-1) H f
      (by decide) (by decide) (by omega) bound
      (by omega) (by omega) canF shapeF
  let qG := columnSum g J
  have adG : Admissible J qG := canonical_admissible _ _ _ canG
  have wordG4 : wordPrefix qG 4=[1,8,11,10+w] := shapeG
  have imageG := (fourThirteenOld[image_five] qG J H f (by omega) columnsG).trans wordF5
  have noG := fourThirteenOld[nongrowing_five]
    qG J [2,17,3,1+3*w,15*(1-w)+2*u] adG (by omega) zeroG imageG
  have fifthG := third_fifth w u wBit uBit order qG wordG4 noG
  have wordG5 := vonePreviousOld[extend_known_four]
    qG 1 8 11 (10+w) (7+2*w+u) wordG4 fifthG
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
  have fiveH : 5≤N := by omega
  have imageH := (fourThirteenOld[image_five] qH N J g (by omega) columnsH).trans wordG5
  obtain ⟨headH,tailH⟩ := fourThirteenOld[growing_five_frame]
    1 8 11 (10+w) (7+2*w+u) (by decide) (by decide) qH N adH fiveH oneH imageH
  obtain ⟨a,b,c,z,abit,bbit,cbit,zbit,sourceTail⟩ :=
    vone_growing_source w u wBit uBit _ tailH
  have sourceH : wordPrefix qH 5=[10,7+9*a,4+9*b,6+w+9*c,1+w+u+9*z] := by
    change [qH 1,qH 2,qH 3,qH 4]=[7+9*a,4+9*b,6+w+9*c,1+w+u+9*z] at sourceTail
    change [qH 0,qH 1,qH 2,qH 3,qH 4]=[10,7+9*a,4+9*b,6+w+9*c,1+w+u+9*z]
    rw [headH]
    exact congrArg (List.cons 10) sourceTail
  have h0 : columnSum h N 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) sourceH
  have h1 : columnSum h N 1=7+9*a :=
    congrArg (fun xs : List Nat => xs.getD 1 0) sourceH
  have h2 : columnSum h N 2=4+9*b :=
    congrArg (fun xs : List Nat => xs.getD 2 0) sourceH
  have h3 : columnSum h N 3=6+w+9*c :=
    congrArg (fun xs : List Nat => xs.getD 3 0) sourceH
  have h4 : columnSum h N 4=1+w+u+9*z :=
    congrArg (fun xs : List Nat => xs.getD 4 0) sourceH
  have wideH : 9≤N := by
    apply Classical.byContradiction
    intro short
    have casesN : N=5 ∨ N=6 ∨ N=7 ∨ N=8 := by omega
    rcases casesN with n5 | n6 | n7 | n8
    · have reflected0 := DecimalDigits.columnSum_symmetric h N 0 (by omega)
      have reflected1 := DecimalDigits.columnSum_symmetric h N 1 (by omega)
      have index0 : N-1-0=4 := by omega
      have index1 : N-1-1=3 := by omega
      rw [index0] at reflected0
      rw [index1] at reflected1
      omega
    · have reflected := DecimalDigits.columnSum_symmetric h N 1 (by omega)
      have index : N-1-1=4 := by omega
      rw [index] at reflected
      omega
    · have reflected := DecimalDigits.columnSum_symmetric h N 2 (by omega)
      have index : N-1-2=4 := by omega
      rw [index] at reflected
      omega
    · have reflected := DecimalDigits.columnSum_symmetric h N 3 (by omega)
      have index : N-1-3=4 := by omega
      rw [index] at reflected
      omega
  have wide : 10≤L := by omega
  exact ⟨can,wide,wBit,uBit,order,word,retained,sameE,wordE5,noE,
    f,H,g,J,h,N,⟨canF,widthF,columnsF,zeroF⟩,sameF,wordF5,noF,
    ⟨canG,widthG,columnsG,zeroG⟩,sameG,wordG5,noG,
    ⟨canH,widthH,columnsH,oneH⟩,sameH,wideH,tailH,
    a,b,c,z,abit,bbit,cbit,zbit,sourceH⟩

#print axioms vone_growing_source
#print axioms refine_supplied_vone_history
end P196.Actual196NongrowthAdjacency.ElevenEightFifteenSevenBitHistory
