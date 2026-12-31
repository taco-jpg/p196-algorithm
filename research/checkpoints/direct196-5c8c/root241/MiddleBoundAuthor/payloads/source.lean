import P196.Direct196Overflow.COneAOneG42MiddleKPorts

/-! SOURCE_ONLY_UNCOMPILED.
The complete SAME middle-K L/M/N ancestry is retained.
The next J coefficient is expressed as nextColumns of this very K.
A dual nine state is advanced only through physical positions of the
same growing M and target L; terminal ordinary carry0 contradicts M's
growing carry1. No Profile assumption, earlier N exclusion, raw inverse
enumeration, pruning, actual attainment, or strict return is claimed. -/
namespace Direct196Overflow.COneAOneG42MiddleKNext
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneAOneG42MiddleKPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem growing_next_bound
    (previous x low b out : Nat)
    (remainder : previous%10≤8) (bit : b≤1)
    (emitted : out=(x+low)%10+(previous+b)%10) :
    out≤previous%10+10 := by
  have first : (x+low)%10<10 := Nat.mod_lt _ (by decide)
  have bSmall : b<10 := by omega
  have sumSmall : previous%10+b<10 := by omega
  have second : (previous+b)%10=previous%10+b := by
    rw [Nat.add_mod,Nat.mod_eq_of_lt bSmall,Nat.mod_eq_of_lt sumSmall]
  rw [second] at emitted
  omega

private theorem two_flat_bounds
    (r l k j b c : Nat)
    (rBound : r≤8) (bBit : b≤1) (cBit : c≤1)
    (lBound : l≤r+10)
    (reverseL : 1=(l+b)/10)
    (emittedL : k=(l+1)%10+(l+b)%10)
    (emittedK : j=k%10+(k+c)%10) :
    k≤2*r+2 ∧ j≤4*r+5 := by
  have lower : 9≤l := by omega
  have upper : l≤18 := by omega
  have kBound : k≤2*r+2 := by
    by_cases edge : l=9
    · subst l
      have one : b=1 := by omega
      rw [one] at emittedL
      omega
    · have interior : 10≤l := by omega
      omega
  have first := Nat.mod_le k 10
  have second := Nat.mod_le (k+c) 10
  exact ⟨kBound,by omega⟩


private def DualNineState (m l : Nat → Nat) (M L i : Nat) : Prop :=
  m (i-1)=9 ∧ carry m i=0 ∧ carry m (M-i)=1 ∧ carry l (L-i)=1

private theorem dual_nine_step
    (m l : Nat → Nat) (M L : Nat) (width : M+1=L)
    (adM : Admissible M m) (adL : Admissible L l)
    (growing : carry m M=1)
    (image : ∀ j,j<L → nextColumns m M j=l j)
    (i : Nat) (positive : 0<i) (inside : i<M)
    (state : DualNineState m l M L i) :
    DualNineState m l M L (i+1) := by
  rcases state with ⟨previous,low,far,targetFar⟩
  have reverseL := (folded_carry_transition l L i
    (by omega) adL.2.2.2.1).2
  rw [targetFar,show L-1-i=L-(i+1) by omega] at reverseL
  have targetBit := carry_bounded l L adL.2.2.1 (L-(i+1)) (by omega)
  have lowerL : 9≤l i := by omega
  have emitted := reuseG42MiddlePortsLift[growing_emission]
    m M i adM positive inside growing
  rw [image i (by omega),previous,low,far] at emitted
  simp only [Nat.add_zero,show (9+1:Nat)%10=0 by decide] at emitted
  have residue := Nat.mod_lt (m i) (show 0<10 by decide)
  have upperM := adM.2.2.1 i inside
  have sourceNine : m i=9 := by omega
  have targetNine : l i=9 := by omega
  have ordinaryM := (folded_carry_transition m M i
    inside adM.2.2.2.1).1
  rw [sourceNine,low] at ordinaryM
  have reverseM := (folded_carry_transition m M i
    inside adM.2.2.2.1).2
  rw [far,sourceNine,show M-1-i=M-(i+1) by omega] at reverseM
  have sourceBit := carry_bounded m M adM.2.2.1 (M-(i+1)) (by omega)
  have sourceFar : carry m (M-(i+1))=1 := by omega
  rw [targetNine] at reverseL
  have targetFarNext : carry l (L-(i+1))=1 := by omega
  change m (i+1-1)=9 ∧ carry m (i+1)=0 ∧
    carry m (M-(i+1))=1 ∧ carry l (L-(i+1))=1
  rw [show i+1-1=i by omega]
  exact ⟨sourceNine,by omega,sourceFar,targetFarNext⟩

private theorem dual_nine_impossible
    (m l : Nat → Nat) (M L start : Nat) (width : M+1=L)
    (adM : Admissible M m) (adL : Admissible L l)
    (growing : carry m M=1)
    (image : ∀ j,j<L → nextColumns m M j=l j)
    (positive : 0<start) (room : start≤M)
    (initial : DualNineState m l M L start) : False := by
  have advanced : ∀ k,start+k≤M → DualNineState m l M L (start+k) := by
    intro k
    induction k with
    | zero =>
        intro within
        simpa only [Nat.add_zero] using initial
    | succ k ih =>
        intro within
        have prior := ih (by omega)
        have step := dual_nine_step m l M L width adM adL growing image
          (start+k) (by omega) (by omega) prior
        simpa only [Nat.add_succ,Nat.add_zero] using step
  have finalState := advanced (M-start) (by omega)
  rw [show start+(M-start)=M by omega] at finalState
  have finalLow : carry m M=0 := finalState.2.1
  omega

private theorem maximal_small_next_forces_nine
    (previous x b l c k d out : Nat)
    (choice : previous=2 ∨ previous=3)
    (xBound : x≤18) (bBit : b≤1) (cBit : c≤1) (dBit : d≤1)
    (lBound : l≤previous+10) (kBound : k≤2*previous+2)
    (reverseL : 1=(l+c)/10)
    (emittedM : l=x%10+(previous+b)%10)
    (emittedL : k=(l+1)%10+(l+c)%10)
    (emittedK : out=k%10+(k+d)%10)
    (extreme : out=4*previous+5) :
    x=9 ∧ b=1 ∧ c=1 := by
  have previousBound : 2≤previous ∧ previous≤3 := by omega
  have kSmall : k<10 := by omega
  have kdSmall : k+d<10 := by omega
  rw [Nat.mod_eq_of_lt kSmall,Nat.mod_eq_of_lt kdSmall] at emittedK
  have kValue : k=2*previous+2 ∧ d=1 := by omega
  have lowerL : 9≤l := by omega
  have interiorL : 10≤l := by
    by_cases edge : l=9
    · rw [edge] at emittedL
      omega
    · omega
  have lValue : l=previous+10 ∧ c=1 := by omega
  have delayedSmall : previous+b<10 := by omega
  rw [Nat.mod_eq_of_lt delayedSmall] at emittedM
  have residue := Nat.mod_lt x (show 0<10 by decide)
  exact ⟨by omega,by omega,lValue.2⟩


def MiddleNextBounds (k l m : Nat → Nat) (n : Nat) : Prop :=
  11≤n ∧ l 9≤m 8%10+10 ∧ k 9≤2*(m 8%10)+2 ∧
  nextColumns k n 9≤4*(m 8%10)+5 ∧
  (m 8=2 → nextColumns k n 9≤12) ∧
  (m 8=3 → nextColumns k n 9≤16) ∧
  (m 8=11 → nextColumns k n 9≤9) ∧
  (m 8=12 → nextColumns k n 9≤13) ∧
  (k 8=0 → nextColumns k n 9≤12) ∧
  nextColumns k n 9≤16

theorem actual_middle_k_next_bounds
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[7,1,4,9,2,1,18])
    (fourteen : columnSum d n 7=14)
    (small : columnSum d n 8=0 ∨ columnSum d n 8=2) :
    10≤n ∧ 13≤t ∧
    ∃ (l m v : Nat → Nat) (L M V : Nat),
      Canonical (orbit 196 (t-1)) l L ∧
      Canonical (orbit 196 (t-2)) m M ∧
      Canonical (orbit 196 (t-3)) v V ∧
      nextWidth (columnSum l L) L=n ∧
      nextWidth (columnSum m M) M=L ∧
      nextWidth (columnSum v V) V=M ∧
      (∀ i,i<n → nextColumns (columnSum l L) L i=columnSum d n i) ∧
      (∀ i,i<L → nextColumns (columnSum m M) M i=columnSum l L i) ∧
      (∀ i,i<M → nextColumns (columnSum v V) V i=columnSum m M i) ∧
      L=n ∧ M+1=L ∧ V=M ∧
      wordPrefix (columnSum l L) 7=[3,10,11,14,0,10,18] ∧
      wordPrefix (columnSum m M) 7=[12,7,4,9,10,18,18] ∧
      wordPrefix (columnSum v V) 7=[6,3,12,4,5,9,9] ∧
      carry (columnSum l L) L=0 ∧
      carry (columnSum m M) M=1 ∧
      carry (columnSum v V) V=0 ∧
      MiddlePortsAt (columnSum d n) (columnSum l L)
        (columnSum m M) (columnSum v V) L M V ∧
      MiddleNextBounds (columnSum d n) (columnSum l L) (columnSum m M) n
 := by
  obtain ⟨room,clock,l,m,v,L,M,V,canL,canM,canV,nextL,nextM,nextV,
    mapL,mapM,mapV,exactL,exactM,exactV,headL,headM,headV,zeroL,oneM,zeroV,ports⟩ :=
    actual_middle_k_ports t n d can head fourteen small
  have adK := canonical_admissible _ _ _ can
  have adL := canonical_admissible _ _ _ canL
  have adM := canonical_admissible _ _ _ canM
  have k0 : columnSum d n 0=7 :=
    congrArg (fun w : List Nat => w.getD 0 0) head
  have k1 : columnSum d n 1=1 :=
    congrArg (fun w : List Nat => w.getD 1 0) head
  have k2 : columnSum d n 2=4 :=
    congrArg (fun w : List Nat => w.getD 2 0) head
  have k3 : columnSum d n 3=9 :=
    congrArg (fun w : List Nat => w.getD 3 0) head
  have k4 : columnSum d n 4=2 :=
    congrArg (fun w : List Nat => w.getD 4 0) head
  have k5 : columnSum d n 5=1 :=
    congrArg (fun w : List Nat => w.getD 5 0) head
  have k6 : columnSum d n 6=18 :=
    congrArg (fun w : List Nat => w.getD 6 0) head
  have roomEleven : 11≤n := by
    by_cases enough : 11≤n
    · exact enough
    · have ten : n=10 := by omega
      have reflected := adK.2.2.2.1 3 (by omega)
      rw [show n-1-3=6 by omega,k3,k6] at reflected
      omega
  have zeroK := outer_small_no_overflow (columnSum d n) n adK (by omega)
  have low7K : carry (columnSum d n) 7=1 := by
    simp only [DecimalDigits.carry,k0,k1,k2,k3,k4,k5,k6]
  have low8K : carry (columnSum d n) 8=1 := by
    change (columnSum d n 7+carry (columnSum d n) 7)/10=1
    rw [fourteen,low7K]
  have low9K : carry (columnSum d n) 9=0 := by
    change (columnSum d n 8+carry (columnSum d n) 8)/10=0
    rw [low8K]
    omega
  have retainedPorts := ports
  obtain ⟨lSeven,lEight,low7L,far7L,low8L,far8L,low9L,far9L,
    low7M,low8M,far7M,low9M,far8M,low7V,low8V,far7V,cut8V,
    low9V,far9V,casesM⟩ := ports
  have mEight : columnSum m M 8=2 ∨ columnSum m M 8=3 ∨
      columnSum m M 8=11 ∨ columnSum m M 8=12 := by
    unfold MiddlePortCases at casesM
    omega
  have lowArm : columnSum d n 8=0 →
      columnSum m M 8=2 ∨ columnSum m M 8=11 := by
    unfold MiddlePortCases at casesM
    omega
  have remainder : columnSum m M 8%10≤8 := by omega
  have far9MBit := carry_bounded (columnSum m M) M adM.2.2.1 (M-9) (by omega)
  have far10MBit := carry_bounded (columnSum m M) M adM.2.2.1 (M-10) (by omega)
  have far10LBit := carry_bounded (columnSum l L) L adL.2.2.1 (L-10) (by omega)
  have far10KBit := carry_bounded (columnSum d n) n adK.2.2.1 (n-10) (by omega)
  have emittedM := reuseG42MiddlePortsLift[growing_emission]
    (columnSum m M) M 9 adM (by decide) (by omega) oneM
  rw [mapM 9 (by omega),show (9:Nat)-1=8 by decide] at emittedM
  have lBound := growing_next_bound (columnSum m M 8) (columnSum m M 9)
    (carry (columnSum m M) 9) (carry (columnSum m M) (M-9))
    (columnSum l L 9) remainder far9MBit emittedM
  have reverseL := (folded_carry_transition (columnSum l L) L 9
    (by omega) adL.2.2.2.1).2
  rw [far9L,show L-1-9=L-10 by omega] at reverseL
  have emittedL := folded_emission_no_overflow (columnSum l L) L 9
    (by omega) adL.2.2.2.1 zeroL
  rw [mapL 9 (by omega),low9L,show L-1-9=L-10 by omega] at emittedL
  have emittedK := folded_emission_no_overflow (columnSum d n) n 9
    (by omega) adK.2.2.2.1 zeroK
  rw [low9K,show n-1-9=n-10 by omega] at emittedK
  simp only [Nat.add_zero] at emittedK
  obtain ⟨kBound,nextBound⟩ := two_flat_bounds (columnSum m M 8%10)
    (columnSum l L 9) (columnSum d n 9)
    (nextColumns (columnSum d n) n 9) (carry (columnSum l L) (L-10))
    (carry (columnSum d n) (n-10)) remainder far10LBit far10KBit
    lBound reverseL emittedL emittedK

  have notMaximal : (columnSum m M 8=2 ∨ columnSum m M 8=3) →
      nextColumns (columnSum d n) n 9≠4*columnSum m M 8+5 := by
    intro previous extreme
    have previousSmall : columnSum m M 8<10 := by omega
    have lowZero : carry (columnSum m M) 9=0 := by omega
    have emittedMZero := emittedM
    rw [lowZero,Nat.add_zero] at emittedMZero
    have lBoundSmall : columnSum l L 9≤columnSum m M 8+10 := by
      simpa only [Nat.mod_eq_of_lt previousSmall] using lBound
    have kBoundSmall : columnSum d n 9≤2*columnSum m M 8+2 := by
      simpa only [Nat.mod_eq_of_lt previousSmall] using kBound
    obtain ⟨mNine,far9M,far10L⟩ := maximal_small_next_forces_nine
      (columnSum m M 8) (columnSum m M 9) (carry (columnSum m M) (M-9))
      (columnSum l L 9) (carry (columnSum l L) (L-10))
      (columnSum d n 9) (carry (columnSum d n) (n-10))
      (nextColumns (columnSum d n) n 9)
      previous (adM.2.2.1 9 (by omega)) far9MBit far10LBit far10KBit
      lBoundSmall kBoundSmall reverseL emittedMZero emittedL emittedK extreme
    have reverseM := (folded_carry_transition (columnSum m M) M 9
      (by omega) adM.2.2.2.1).2
    rw [far9M,mNine,show M-1-9=M-10 by omega] at reverseM
    have far10M : carry (columnSum m M) (M-10)=1 := by omega
    have low10M : carry (columnSum m M) 10=0 := by
      change (columnSum m M 9+carry (columnSum m M) 9)/10=0
      rw [mNine,lowZero]
    apply dual_nine_impossible (columnSum m M) (columnSum l L) M L 10
      exactM adM adL oneM mapM (by decide) (by omega)
    exact ⟨mNine,low10M,far10M,far10L⟩
  have atTwo : columnSum m M 8=2 → nextColumns (columnSum d n) n 9≤12 := by
    intro two
    have notThirteen := notMaximal (Or.inl two)
    omega
  have atThree : columnSum m M 8=3 → nextColumns (columnSum d n) n 9≤16 := by
    intro three
    have notSeventeen := notMaximal (Or.inr three)
    omega
  have atEleven : columnSum m M 8=11 → nextColumns (columnSum d n) n 9≤9 := by
    intro eleven
    omega
  have atTwelve : columnSum m M 8=12 → nextColumns (columnSum d n) n 9≤13 := by
    intro twelve
    omega
  have atZero : columnSum d n 8=0 → nextColumns (columnSum d n) n 9≤12 := by
    intro zero
    rcases lowArm zero with two | eleven
    · exact atTwo two
    · have bound := atEleven eleven
      omega
  have atMostSixteen : nextColumns (columnSum d n) n 9≤16 := by
    rcases mEight with two | three | eleven | twelve
    · have bound := atTwo two
      omega
    · exact atThree three
    · have bound := atEleven eleven
      omega
    · have bound := atTwelve twelve
      omega
  have bounds : MiddleNextBounds (columnSum d n) (columnSum l L)
      (columnSum m M) n :=
    ⟨roomEleven,lBound,kBound,nextBound,atTwo,atThree,atEleven,atTwelve,atZero,atMostSixteen⟩
  exact ⟨room,clock,l,m,v,L,M,V,canL,canM,canV,nextL,nextM,nextV,
    mapL,mapM,mapV,exactL,exactM,exactV,headL,headM,headV,zeroL,oneM,zeroV,retainedPorts,bounds⟩

#print axioms MiddleNextBounds
#print axioms actual_middle_k_next_bounds
end Direct196Overflow.COneAOneG42MiddleKNext
