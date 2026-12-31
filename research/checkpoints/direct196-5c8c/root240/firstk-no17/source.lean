import P196.Direct196Overflow.COneAOneG47FirstKOlder

/-!
SOURCE_ONLY_UNCOMPILED.
For the actual first K with K7/8=0/9, K9=17 creates a finite physical
nine tail in its SAME growing M ancestor. The tail reaches M's last
column, contradicting symmetry with M0=12. No inverse row is recomputed.
The propagation requires the SAME target L reflected carry zero;
it is not an unrestricted nongrowing nine-run claim.
-/
namespace Direct196Overflow.COneAOneG47FirstKSeventeen
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private def NineState (m l : Nat → Nat) (M L i : Nat) : Prop :=
  m (i-1)=9 ∧ carry m i=1 ∧ carry m (M-i)=0 ∧ carry l (L-i)=0

private theorem nine_state_step
    (m l : Nat → Nat) (M L : Nat)
    (width : M+1=L)
    (adM : Admissible M m) (adL : Admissible L l)
    (growing : carry m M=1)
    (image : ∀ j,j<L → nextColumns m M j=l j)
    (i : Nat) (positive : 0<i) (inside : i<M)
    (state : NineState m l M L i) :
    NineState m l M L (i+1) := by
  rcases state with ⟨previous,low,far,targetFar⟩
  have reverseL := (folded_carry_transition l L i
    (by omega) adL.2.2.2.1).2
  rw [targetFar,show L-1-i=L-(i+1) by omega] at reverseL
  have upperL : l i≤9 := by omega
  have emitted := reuseG47FirstKLift[growing_emission]
    m M i adM positive inside growing
  rw [image i (by omega),previous,low,far] at emitted
  simp only [Nat.add_zero,show (9:Nat)%10=9 by decide] at emitted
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
  have sourceFar : carry m (M-(i+1))=0 := by omega
  rw [targetNine] at reverseL
  have targetBit := carry_bounded l L adL.2.2.1 (L-(i+1)) (by omega)
  have targetFarNext : carry l (L-(i+1))=0 := by omega
  change m (i+1-1)=9 ∧ carry m (i+1)=1 ∧
    carry m (M-(i+1))=0 ∧ carry l (L-(i+1))=0
  rw [show i+1-1=i by omega]
  exact ⟨sourceNine,by omega,sourceFar,targetFarNext⟩

private theorem growing_zero_nine_tail_impossible
    (m l : Nat → Nat) (M L : Nat)
    (width : M+1=L)
    (adM : Admissible M m) (adL : Admissible L l)
    (growing : carry m M=1)
    (image : ∀ j,j<L → nextColumns m M j=l j)
    (room : 10≤M) (head : m 0=12)
    (initial : NineState m l M L 10) : False := by
  have advanced : ∀ k,10+k≤M → NineState m l M L (10+k) := by
    intro k
    induction k with
    | zero =>
        intro within
        simpa only [Nat.add_zero] using initial
    | succ k ih =>
        intro within
        have prior := ih (by omega)
        have step := nine_state_step m l M L width adM adL growing image
          (10+k) (by omega) (by omega) prior
        simpa only [Nat.add_succ,Nat.add_zero] using step
  have finalState := advanced (M-10) (by omega)
  rw [show 10+(M-10)=M by omega] at finalState
  have lastNine : m (M-1)=9 := finalState.1
  have reflected := adM.2.2.2.1 0 (by omega)
  rw [head,show M-1-0=M-1 by omega] at reflected
  omega

theorem actual_first_k_tenth_ne_seventeen
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[7,1,4,9,4,9,3])
    (zero : columnSum d n 7=0) (nine : columnSum d n 8=9) :
    columnSum d n 9≠17 := by
  intro seventeen
  obtain ⟨room,clock,l,m,L,M,canL,canM,nextL,nextM,mapL,mapM,
    sameL,growingWidth,headL,memberM,mZero,mSix,zeroL,oneM,
    lSeven,lEight,lNine,lowL9,farL9,mSeven,mEight,mNine,
    farM8,farM9,farM10,lowM9,lowM10⟩ :=
    Direct196Overflow.COneAOneG47FirstKOlder.actual_first_k_high_middle_state
      t n d can head zero nine (by omega)
  have adL := canonical_admissible _ _ _ canL
  have adM := canonical_admissible _ _ _ canM
  have emitted := folded_emission_no_overflow (columnSum l L) L 9
    (by omega) adL.2.2.2.1 zeroL
  rw [mapL 9 (by omega),seventeen,lNine,lowL9,
    show L-1-9=L-10 by omega] at emitted
  have bit := carry_bounded (columnSum l L) L adL.2.2.1 (L-10) (by omega)
  have farL10 : carry (columnSum l L) (L-10)=0 := by omega
  apply growing_zero_nine_tail_impossible
    (columnSum m M) (columnSum l L) M L growingWidth adM adL oneM mapM
    (by omega) mZero
  exact ⟨mNine,lowM10,farM10,farL10⟩

theorem actual_first_k_tenth_eighteen
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[7,1,4,9,4,9,3])
    (zero : columnSum d n 7=0) (nine : columnSum d n 8=9)
    (high : 15≤columnSum d n 9) :
    columnSum d n 9=18 := by
  have choices :=
    Direct196Overflow.COneAOneG47FirstKTenth.actual_first_k_zero_nine_tenth_cases
      t n d can head zero nine
  have excluded := actual_first_k_tenth_ne_seventeen t n d can head zero nine
  omega

#print axioms actual_first_k_tenth_ne_seventeen
#print axioms actual_first_k_tenth_eighteen
end Direct196Overflow.COneAOneG47FirstKSeventeen
