import P196.Actual196NongrowthAdjacency.ElevenEightSixSevenBitsExclusion

/-! SOURCE_ONLY_PARTIAL_ACTUAL_ATTACHMENT_PENDING.
The surviving v=1 growing-seven branch. These new fifth-cell joins reuse
the original structural projection and scalar port contracts. Original
first-four theorems will attach them to the SAME supplied actual rows.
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
    simpa using value
  · have wOne : w=1 := by omega
    subst w
    by_cases uZero : u=0
    · subst u
      have value := (growingSevenZeroOld[zero_zero_ports] (q 4) r
        bound rbit (by simpa using rev) (by simpa using emit)).1
      simpa using value
    · have uOne : u=1 := by omega
      subst u
      have value := (nine_zero_ports (q 4) r
        bound rbit (by simpa using rev) (by simpa using emit)).1
      simpa using value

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
    simpa using value
  · have wOne : w=1 := by omega
    subst w
    by_cases uZero : u=0
    · subst u
      have value := (growingSevenZeroOld[zero_zero_ports] (q 4) r
        bound rbit (by simpa using rev) (by simpa using emit)).1
      simpa using value
    · have uOne : u=1 := by omega
      subst u
      have value := (nongrowing_inverse_unique 4 (q 4) 0 0 r
        (by decide) (by decide) (by decide) bound (by decide) rbit
        (by simpa using rev) (by simpa using emit)).1
      simpa using value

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
    simpa using value
  · have wOne : w=1 := by omega
    subst w
    by_cases uZero : u=0
    · subst u
      have value := (growingSevenZeroOld[zero_one_one_ports] (q 4) r
        bound rbit (by simpa using rev) (by simpa using emit)).1
      simpa using value
    · have uOne : u=1 := by omega
      subst u
      have value := (nongrowing_inverse_unique 2 (q 4) 1 1 r
        (by decide) (by decide) (by decide) bound (by decide) rbit
        (by simpa using rev) (by simpa using emit)).1
      simpa using value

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
  obtain ⟨next,nextBit,nextReverse⟩ := tail4.outer_carry
  obtain ⟨ed,_lastLower⟩ := growing_source_balance (6+w) (1+w+u) C d z next
    (by omega) (by omega) cbit hd hz nextBit reverse emitted nextReverse
  cases tail4
  refine ⟨A,B,C,z,abit,bbit,cbit,hz,?_⟩
  rw [word1,word2,word3,word4,ea,eb,ec,ed]

/-- Intended complete actual attachment. Its proof is the remaining work in
this partial checkpoint; this definition is not an assertion of existence. -/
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

#print axioms vone_growing_source
end P196.Actual196NongrowthAdjacency.ElevenEightFifteenSevenBitHistory
