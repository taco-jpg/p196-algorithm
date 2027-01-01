import P196.Actual196NongrowthAdjacency.TenSevenFourGrowingCZeroRestriction

/-! SOURCE_ONLY_UNCOMPILED.
Extend the SAME original growing history through both remaining constructors.
The NEXT reverse carry is retained. Actual symmetry then derives source width
at least nine; no supplied clock or extra width premise is introduced.
-/
namespace P196.Actual196NongrowthAdjacency.VoneNextGrowingFiveColumnHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196BSecondNongrowingRootOneGrowingRestriction
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.TenSevenFourBitGrowingRestriction
open P196.Actual196NongrowthAdjacency.TenSevenFourGrowingCZeroRestriction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def LastCases (w u z q last r : Nat) : Prop :=
  (u=0 ∧ z=0 ∧ last=9*r ∧ r≤q) ∨
  (u=1 ∧ z=0 ∧ w=1 ∧ last=1+9*r) ∨
  (u=0 ∧ z=1 ∧ last=9+9*r ∧ q≤r) ∨
  (u=1 ∧ z=1 ∧ w=1 ∧ q=0 ∧ r=1 ∧ last=9)

private theorem last_cases_from_ports
    (w u z q last r n : Nat)
    (wBit : w<2) (uBit : u<2) (zBit : z<2) (qBit : q<2)
    (rBit : r<2) (nBit : n<2) (order : u≤w) (lastBound : last<19)
    (previous : SevenColumn.carry (1+w+9*q) r=q)
    (emitted : 1+w+u+9*z=lowDigit last q+lowDigit (1+w+9*q) r)
    (following : SevenColumn.carry last n=r) : LastCases w u z q last r := by
  have previousDiv := previous
  have followingDiv := following
  have emittedMod := emitted
  simp only [SevenColumn.carry] at previousDiv followingDiv
  simp only [SevenColumn.lowDigit] at emittedMod
  have lastDivision := Nat.mod_add_div (last+q) 10
  have previousDivision := Nat.mod_add_div (1+w+9*q+r) 10
  rw [previousDiv] at previousDivision
  have balance : last+r=u+9*z+10*((last+q)/10) := by omega
  unfold LastCases
  by_cases nine : last=9
  · have lastCarry : (last+q)/10=q := by omega
    rw [lastCarry] at balance
    rcases (show q=0 ∨ q=1 by omega) with qZero | qOne
    · rcases (show r=0 ∨ r=1 by omega) with rZero | rOne
      · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega⟩))
      · exact Or.inr (Or.inr (Or.inr
          ⟨by omega,by omega,by omega,qZero,rOne,nine⟩))
    · rcases (show r=0 ∨ r=1 by omega) with rZero | rOne
      · omega
      · exact Or.inl ⟨by omega,by omega,by omega,by omega⟩
  · have lastCarry : (last+q)/10=r := by omega
    rw [lastCarry] at balance
    have lastValue : last=u+9*z+9*r := by omega
    rcases (show u=0 ∨ u=1 by omega) with uZero | uOne
    · rcases (show z=0 ∨ z=1 by omega) with zZero | zOne
      · exact Or.inl ⟨uZero,zZero,by omega,by omega⟩
      · exact Or.inr (Or.inr (Or.inl ⟨uZero,zOne,by omega,by omega⟩))
    · rcases (show z=0 ∨ z=1 by omega) with zZero | zOne
      · exact Or.inr (Or.inl ⟨uOne,zZero,by omega,by omega⟩)
      · omega

theorem vone_czero_last_two
    (w u z p : Nat) (wBit : w<2) (uBit : u<2) (zBit : z<2)
    (pBit : p<2) (order : u≤w) (s : List Nat)
    (history : OverflowTail [6+w,1+w+u+9*z] s (5+9*p) p p) :
    ∃ q last r n, q<2 ∧ last<19 ∧ r<2 ∧ n<2 ∧
      s=[1+w+9*q,last] ∧
      SevenColumn.carry (1+w+9*q) r=q ∧
      1+w+u+9*z=lowDigit last q+lowDigit (1+w+9*q) r ∧
      SevenColumn.carry last n=r ∧ LastCases w u z q last r := by
  obtain ⟨first,q,s1,list1,firstBound,qBit,reverse1,emitted1,tail1⟩ :=
    fourThirteenOld[overflow_uncons] history
  obtain ⟨next,nextBit,nextReverse⟩ := tail1.outer_carry
  have emission : 5+(1+w)=lowDigit first p+lowDigit (5+9*p) q := by
    omega
  obtain ⟨firstValue,lower1⟩ := growing_source_balance 5 (1+w) p first q next
    (by omega) (by omega) pBit firstBound qBit nextBit
    reverse1 emission nextReverse
  rw [lower1,firstValue] at tail1
  obtain ⟨last,r,s2,list2,lastBound,rBit,reverse2,emitted2,tail2⟩ :=
    fourThirteenOld[overflow_uncons] tail1
  obtain ⟨n,nBit,finalReverse⟩ := tail2.outer_carry
  have cases : LastCases w u z q last r :=
    last_cases_from_ports w u z q last r n
      wBit uBit zBit qBit rBit nBit order lastBound reverse2 emitted2 finalReverse
  refine ⟨q,last,r,n,qBit,lastBound,rBit,nBit,?_,
    reverse2,emitted2,finalReverse,cases⟩
  cases tail2
  rw [list1,list2,firstValue]

def FiveColumnGrowingHistory
    (t L a b c w u z : Nat) (d e : Nat → Nat) (K : Nat) : Prop :=
  VoneNextGrowingHistory t L a b c w u z d e K ∧
  9≤K ∧ 10≤L ∧
  ∃ p q last r n, p<2 ∧ q<2 ∧ last<19 ∧ r<2 ∧ n<2 ∧
    wordPrefix (columnSum e K) 5=[9,17,5+9*p,1+w+9*q,last] ∧
    SevenColumn.carry (1+w+9*q) r=q ∧
    1+w+u+9*z=lowDigit last q+lowDigit (1+w+9*q) r ∧
    SevenColumn.carry last n=r ∧ LastCases w u z q last r ∧
    OverflowTail [6+w,1+w+u+9*z] [1+w+9*q,last] (5+9*p) p p

theorem refine_supplied_vone_next_five_column_history
    (t L a b c w u z : Nat) (d e : Nat → Nat) (K : Nat)
    (history : VoneNextGrowingHistory t L a b c w u z d e K) :
    FiveColumnGrowingHistory t L a b c w u z d e K := by
  have retained := history
  obtain ⟨base,uBit,zBit,order,cZero⟩ := history
  obtain ⟨_can,room,_aBit,_bBit,_cBit,wBit,_word,previous,width,
      _aZero,_bOne,_cOne,head,_tail,p,rest,pBit,_word3,sourceTail,restTail⟩ := base
  have restrictedTail : OverflowTail [6+w,1+w+u+9*z] rest (5+9*p) p p := by
    simpa only [cZero,Nat.mul_zero,Nat.add_zero] using restTail
  obtain ⟨q,last,r,n,qBit,lastBound,rBit,nBit,restList,
      reverse,emitted,nextReverse,terminalCases⟩ :=
    vone_czero_last_two w u z p wBit uBit zBit pBit order rest restrictedTail
  let row := columnSum e K
  have ad : Admissible K row := canonical_admissible _ _ _ previous.1
  have word5 : wordPrefix row 5=[9,17,5+9*p,1+w+9*q,last] := by
    change columnSum e K 0 :: segment (columnSum e K) 1 4=
      [9,17,5+9*p,1+w+9*q,last]
    rw [head,sourceTail,restList]
  have d1 : row 1=17 := congrArg (fun xs : List Nat => xs.getD 1 0) word5
  have d2 : row 2=5+9*p := congrArg (fun xs : List Nat => xs.getD 2 0) word5
  have d3 : row 3=1+w+9*q := congrArg (fun xs : List Nat => xs.getD 3 0) word5
  have d4 : row 4=last := congrArg (fun xs : List Nat => xs.getD 4 0) word5
  have lastDifferent : last≠5+9*p ∧ last≠1+w+9*q := by
    unfold LastCases at terminalCases
    rcases terminalCases with h | h | h | h <;> omega
  have wide : 9≤K := by
    rcases (show K=5 ∨ K=6 ∨ K=7 ∨ K=8 ∨ 9≤K by omega) with h | h | h | h | h
    · have symmetry := ad.2.2.2.1 1 (by omega)
      rw [h] at symmetry
      change row 1=row 3 at symmetry
      rw [d1,d3] at symmetry
      omega
    · have symmetry := ad.2.2.2.1 2 (by omega)
      rw [h] at symmetry
      change row 2=row 3 at symmetry
      rw [d2,d3] at symmetry
      omega
    · have symmetry := ad.2.2.2.1 2 (by omega)
      rw [h] at symmetry
      change row 2=row 4 at symmetry
      rw [d2,d4] at symmetry
      omega
    · have symmetry := ad.2.2.2.1 3 (by omega)
      rw [h] at symmetry
      change row 3=row 4 at symmetry
      rw [d3,d4] at symmetry
      omega
    · exact h
  refine ⟨retained,wide,by omega,p,q,last,r,n,pBit,qBit,lastBound,rBit,nBit,
    word5,reverse,emitted,nextReverse,terminalCases,?_⟩
  simpa only [restList] using restrictedTail

#print axioms last_cases_from_ports
#print axioms vone_czero_last_two
#print axioms refine_supplied_vone_next_five_column_history
end P196.Actual196NongrowthAdjacency.VoneNextGrowingFiveColumnHistory
