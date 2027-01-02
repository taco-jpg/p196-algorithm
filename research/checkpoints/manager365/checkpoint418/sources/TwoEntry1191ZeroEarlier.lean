import P196.Direct196Nongrowth.TwoEntry1191Deviation
import P196.Direct196Overflow.ForwardPrefix

/-!
SOURCE_ONLY_UNCOMPILED.
The two requested existing FwdW3 memberships survive. The additional result
uses the SAME actual predecessor at t-4 of the retained t-3 row5/9/10/9.
It keeps both actual width modes. No alternating family or new occurrence
premise is supplied, and no entire zero-third or G_K2 exclusion is claimed.
-/
namespace Direct196Nongrowth.TwoEntry1191ZeroEarlier

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196History100 Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualPrefixBoundary
open Direct196Nongrowth.TwoEntry1191Deviation
open Direct196Overflow.ForwardPrefix
open SevenColumn.Certificate SevenColumnProjection
open Agent124.CodeCert Agent124.Forward

set_option autoImplicit false
set_option Elab.async false

/-- Exactly the two requested lookups in the unchanged original invariant. -/
theorem retained_predecessor_prefixes :
    lookupC Agent124.FwdW3.fset (wordCode [5,9,10])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [5,14,10])=some 0 := by
  constructor <;> rfl

/-- The source of an actual flat edge into5/9/10/9 has a forced
fourth reflected inlet0. Its coefficient9 alternative remains explicit. -/
def FlatFiveNineTenNineAt (v : Nat → Nat) (K : Nat) : Prop :=
  v 0=2 ∧ carry v 1=0 ∧ carry v (K-1)=1 ∧
  carry v (K-2)=1 ∧ carry v 3=1 ∧ carry v (K-4)=0 ∧
  ((v 1=9 ∧ carry v 2=0 ∧ v 2=15 ∧ carry v (K-3)=0 ∧
      ((v 3=4 ∧ carry v 4=0) ∨ (v 3=9 ∧ carry v 4=1))) ∨
   (v 1=14 ∧ carry v 2=1 ∧ v 2=14 ∧ carry v (K-3)=1 ∧
      v 3=14 ∧ carry v 4=1))

/-- Every displayed bit is an actual reflected carry of the SAME growing
source. Ordinary outlets are tied to those bits rather than chosen anew. -/
def GrowingFiveNineTenNineAt (v : Nat → Nat) (K : Nat) : Prop :=
  v 0=14 ∧ carry v 1=1 ∧
  carry v (K-1)≤1 ∧ carry v (K-2)≤1 ∧ carry v (K-3)≤1 ∧
  v 1=4+9*carry v (K-1) ∧ carry v 2=carry v (K-1) ∧
  v 2=6+9*carry v (K-2) ∧ carry v 3=carry v (K-2) ∧
  v 3=3+9*carry v (K-3) ∧ carry v 4=carry v (K-3)

/-- Canonical clocks, complete original digit/column map, true width mode
and the existing late-prefix invariant are all attached to the supplied w. -/
def ActualEarlierFiveNineTenNineAt
    (t W : Nat) (w : Nat → Nat) : Prop :=
  Mem Agent124.FwdW3.fset (wordPrefix (columnSum w W) 3) ∧
  ∃ (v : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (t-4)) v K ∧
    SameIncomingDigits v w K W ∧ 5≤K ∧
    Mem Agent124.FwdW3.fset (wordPrefix (columnSum v K) 3) ∧
    ((K=W ∧ carry (columnSum v K) K=0 ∧
        FlatFiveNineTenNineAt (columnSum v K) K) ∨
     (K+1=W ∧ carry (columnSum v K) K=1 ∧
        GrowingFiveNineTenNineAt (columnSum v K) K))

/-- The flat-mode restriction uses four genuine paired emissions and
their two original quotient equations. No independent reflected port is used. -/
theorem same_flat_five_nine_ten_nine
    (v p : Nat → Nat) (K : Nat)
    (admissible : Admissible K v) (room : 4≤K)
    (flat : carry v K=0)
    (same : ∀ j, j<K → nextColumns v K j=p j)
    (head : p 0=5) (second : p 1=9)
    (third : p 2=10) (fourth : p 3=9) :
    FlatFiveNineTenNineAt v K := by
  have bounded (j : Nat) (hj : j<K) : v j≤18 :=
    admissible.2.2.1 j hj
  have bit (j : Nat) (hj : j≤K) : carry v j≤1 :=
    carry_bounded v K admissible.2.2.1 j hj
  have emit (j : Nat) (hj : j<K) :
      (v j+carry v j)%10+(v j+carry v (K-1-j))%10=p j :=
    (folded_emission_no_overflow v K j hj admissible.2.2.2.1 flat).symm.trans
      (same j hj)
  have zero : carry v 0=0 := rfl
  have headRow := emit 0 (by omega)
  have headHigh := (folded_carry_transition v K 0 (by omega)
    admissible.2.2.2.1).2
  rw [Nat.sub_zero,zero,Nat.add_zero,head] at headRow
  rw [Nat.sub_zero,flat] at headHigh
  have h0 := bounded 0 (by omega)
  have hFarOne := bit (K-1) (by omega)
  have vHead : v 0=2 := by omega
  have farOne : carry v (K-1)=1 := by omega
  have lowOne : carry v 1=0 := by
    change (v 0+0)/10=0
    rw [vHead]
  have secondRow := emit 1 (by omega)
  have secondStep := folded_carry_transition v K 1 (by omega)
    admissible.2.2.2.1
  rw [show K-1-1=K-2 by omega,lowOne,Nat.add_zero,second] at secondRow
  rw [show K-1-1=K-2 by omega,lowOne,Nat.add_zero,farOne] at secondStep
  have h1 := bounded 1 (by omega)
  have hFarTwo := bit (K-2) (by omega)
  have farTwo : carry v (K-2)=1 := by omega
  have secondCases :
      (v 1=9 ∧ carry v 2=0) ∨ (v 1=14 ∧ carry v 2=1) := by omega
  have thirdRow := emit 2 (by omega)
  have thirdStep := folded_carry_transition v K 2 (by omega)
    admissible.2.2.2.1
  rw [show K-1-2=K-3 by omega,third] at thirdRow
  rw [show K-1-2=K-3 by omega,farTwo] at thirdStep
  have h2 := bounded 2 (by omega)
  have hFarThree := bit (K-3) (by omega)
  have fourthRow := emit 3 (by omega)
  have fourthStep := folded_carry_transition v K 3 (by omega)
    admissible.2.2.2.1
  rw [show K-1-3=K-4 by omega,fourth] at fourthRow
  rw [show K-1-3=K-4 by omega] at fourthStep
  have h3 := bounded 3 (by omega)
  have hFarFour := bit (K-4) (by omega)
  rcases secondCases with ⟨vSecond,lowTwo⟩ | ⟨vSecond,lowTwo⟩
  · rw [lowTwo] at thirdRow thirdStep
    have vThird : v 2=15 := by omega
    have farThree : carry v (K-3)=0 := by omega
    have lowThree : carry v 3=1 := by omega
    rw [lowThree] at fourthRow
    rw [lowThree,farThree] at fourthStep
    have farFour : carry v (K-4)=0 := by omega
    have fourthCases :
        (v 3=4 ∧ carry v 4=0) ∨ (v 3=9 ∧ carry v 4=1) := by omega
    exact ⟨vHead,lowOne,farOne,farTwo,lowThree,farFour,
      Or.inl ⟨vSecond,lowTwo,vThird,farThree,fourthCases⟩⟩
  · rw [lowTwo] at thirdRow thirdStep
    have vThird : v 2=14 := by omega
    have farThree : carry v (K-3)=1 := by omega
    have lowThree : carry v 3=1 := by omega
    rw [lowThree] at fourthRow
    rw [lowThree,farThree] at fourthStep
    have farFour : carry v (K-4)=0 := by omega
    have vFourth : v 3=14 := by omega
    have lowFour : carry v 4=1 := by omega
    exact ⟨vHead,lowOne,farOne,farTwo,lowThree,farFour,
      Or.inr ⟨vSecond,lowTwo,vThird,farThree,vFourth,lowFour⟩⟩

/-- The growing edge has target widthK+1. Each delay uses the preceding
source coefficient and its true reflected carry atK-j. -/
theorem same_growing_five_nine_ten_nine
    (v p : Nat → Nat) (K : Nat)
    (admissible : Admissible K v) (room : 4≤K)
    (growing : carry v K=1)
    (same : ∀ j, j<K+1 → nextColumns v K j=p j)
    (head : p 0=5) (second : p 1=9)
    (third : p 2=10) (fourth : p 3=9) :
    GrowingFiveNineTenNineAt v K := by
  have bounded (j : Nat) (hj : j<K) : v j≤18 :=
    admissible.2.2.1 j hj
  have bit (j : Nat) (hj : j≤K) : carry v j≤1 :=
    carry_bounded v K admissible.2.2.1 j hj
  have emit (j : Nat) (positive : 0<j) (hj : j<K) :
      (v j+carry v j)%10+
        (v (j-1)+carry v (K-j))%10=p j := by
    have h := folded_emission_overflow v K j hj growing
    rw [extended,if_pos (by omega : K-j<K),output] at h
    have mirror := admissible.2.2.2.1 (j-1) (by omega)
    rw [show K-1-(j-1)=K-j by omega] at mirror
    rw [← mirror] at h
    exact h.symm.trans (same j (by omega))
  have outer := next_column_overflow_outer v K admissible.1 growing
  rw [same 0 (by omega),head] at outer
  have lowOneEquation : carry v 1=v 0/10 := by
    change (v 0+0)/10=v 0/10
    rw [Nat.add_zero]
  have h0 := bounded 0 (by omega)
  have endHigh := (folded_carry_transition v K 0 (by omega)
    admissible.2.2.2.1).2
  rw [Nat.sub_zero,growing] at endHigh
  have farOneBit := bit (K-1) (by omega)
  have vHead : v 0=14 := by omega
  have lowOne : carry v 1=1 := by omega
  have secondRow := emit 1 (by decide) (by omega)
  have secondStep := folded_carry_transition v K 1 (by omega)
    admissible.2.2.2.1
  change (v 1+carry v 1)%10+(v 0+carry v (K-1))%10=p 1 at secondRow
  rw [vHead,lowOne,second] at secondRow
  rw [show K-1-1=K-2 by omega,lowOne] at secondStep
  have h1 := bounded 1 (by omega)
  have farTwoBit := bit (K-2) (by omega)
  have vSecond : v 1=4+9*carry v (K-1) := by omega
  have lowTwo : carry v 2=carry v (K-1) := by omega
  have thirdRow := emit 2 (by decide) (by omega)
  have thirdStep := folded_carry_transition v K 2 (by omega)
    admissible.2.2.2.1
  change (v 2+carry v 2)%10+(v 1+carry v (K-2))%10=p 2 at thirdRow
  rw [vSecond,lowTwo,third] at thirdRow
  rw [show K-1-2=K-3 by omega,lowTwo] at thirdStep
  have h2 := bounded 2 (by omega)
  have farThreeBit := bit (K-3) (by omega)
  have vThird : v 2=6+9*carry v (K-2) := by omega
  have lowThree : carry v 3=carry v (K-2) := by omega
  have fourthRow := emit 3 (by decide) (by omega)
  have fourthStep := folded_carry_transition v K 3 (by omega)
    admissible.2.2.2.1
  change (v 3+carry v 3)%10+(v 2+carry v (K-3))%10=p 3 at fourthRow
  rw [vThird,lowThree,fourth] at fourthRow
  rw [show K-1-3=K-4 by omega,lowThree] at fourthStep
  have h3 := bounded 3 (by omega)
  have farFourBit := bit (K-4) (by omega)
  have vFourth : v 3=3+9*carry v (K-3) := by omega
  have lowFour : carry v 4=carry v (K-3) := by omega
  exact ⟨vHead,lowOne,farOneBit,farTwoBit,farThreeBit,
    vSecond,lowTwo,vThird,lowThree,vFourth,lowFour⟩

/-- This is the genuine predecessor of the supplied t-3 canonical row.
Both physical width modes remain. The invariant is consumed at the exact
late clocks; the two successful constant lookups do not assert occurrence. -/
theorem actual_earlier_five_nine_ten_nine
    (t W : Nat) (w : Nat → Nat) (time : 110≤t)
    (canonical : Canonical (orbit 196 (t-3)) w W)
    (room : 6≤W)
    (head : columnSum w W 0=5) (second : columnSum w W 1=9)
    (third : columnSum w W 2=10) (fourth : columnSum w W 3=9) :
    ActualEarlierFiveNineTenNineAt t W w := by
  have currentMem := late_prefix_mem (t-3) W w canonical (by omega)
  obtain ⟨v,K,before⟩ := canonical_exists (orbit 196 (t-4))
    (orbit_positive 196 (by decide) (t-4))
  have stepEquation : step (orbit 196 (t-4))=orbit 196 (t-3) := by
    calc
      step (orbit 196 (t-4))=orbit 196 (t-4+1) := rfl
      _=orbit 196 (t-3) := by rw [show t-4+1=t-3 by omega]
  have edge := canonical_step_digits
    (orbit 196 (t-4)) (orbit 196 (t-3)) K W v w
    before canonical stepEquation
  have previousMem := late_prefix_mem (t-4) K v before (by omega)
  have admissible := NormalizationBridge.canonical_admissible
    (orbit 196 (t-4)) v K before
  rcases edge.digits with ⟨flat,width,_digits⟩ | ⟨growing,width,_digits⟩
  · have ports := same_flat_five_nine_ten_nine
      (columnSum v K) (columnSum w W) K admissible (by omega)
      flat (fun j hj => edge.columns j (by omega)) head second third fourth
    exact ⟨currentMem.2,v,K,before,edge,by omega,previousMem.2,
      Or.inl ⟨width.symm,flat,ports⟩⟩
  · have ports := same_growing_five_nine_ten_nine
      (columnSum v K) (columnSum w W) K admissible (by omega)
      growing (fun j hj => edge.columns j (by omega)) head second third fourth
    exact ⟨currentMem.2,v,K,before,edge,by omega,previousMem.2,
      Or.inr ⟨width.symm,growing,ports⟩⟩

/-- One call to the original supplied-record theorem retains its entire
same-witness conclusion, then refines only the actual zero-third arm. -/
theorem same_supplied_k2_1191_zero_earlier
    (t L : Nat) (d : Nat → Nat)
    (time : 110≤t) (canonical : Canonical (orbit 196 t) d L)
    (minimal : ∀ u, u≤t → ¬ Palindrome (orbit 196 u))
    (palindrome : Palindrome (orbit 196 (t+1)))
    (W : Nat) (e g : Nat → Nat)
    (flat : carry (columnSum d L) L=0)
    (low : ∀ i, i<L → columnSum d L i≤9)
    (incoming : Canonical (orbit 196 (t-2)) g W)
    (growing : carry (columnSum g W) W=1)
    (later : ∀ u, t-2<u → u≤t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K=0)
    (profile : IncomingEntryProfiledRun t L 2 W d e g)
    (prefix1191 : columnSum g W 0=11 ∧ columnSum g W 1=9 ∧
      columnSum g W 2=1) :
    IncomingEntryProfiledRun t L 2 W d e g ∧
    6≤W ∧ W+1=L ∧ SourceGuard (columnSum g W) W ∧
    ∃ w : Nat → Nat,
      Canonical (orbit 196 (t-3)) w W ∧
      SameIncomingDigits w g W W ∧ carry (columnSum w W) W=0 ∧
      Predecessor1191Ports (columnSum w W) W ∧
      (∀ i, 3≤i → i<W →
        AlternatingBefore (columnSum g W) i →
        columnSum g W i≠(if i%2=0 then 1 else 8) →
        DeviationPorts (columnSum w W) (columnSum g W) W i) ∧
      (columnSum g W 3=0 →
        columnSum w W 1=9 ∧ columnSum w W 3=9 ∧
        carry (columnSum w W) 4=1 ∧
        carry (columnSum w W) (W-4)=1 ∧
        carry (columnSum w W) (W-3)=1) ∧
      (∀ c, W=2*c →
        (∀ j, 2≤j → 2*j<W →
          columnSum g W j=(if j%2=0 then 1 else 8)) →
        EvenCenterPorts (columnSum w W) (columnSum g W) W c ∧
        columnSum e L c=2 ∧ columnSum d L c=6) ∧
      (columnSum g W 3=0 → ActualEarlierFiveNineTenNineAt t W w) := by
  obtain ⟨whole,wide,width,guarded,w,before,edge,preFlat,initial,
    departures,zeroThird,centers⟩ := same_supplied_k2_1191_deviations
      t L d time canonical minimal palindrome W e g flat low incoming
      growing later profile prefix1191
  refine ⟨whole,wide,width,guarded,w,before,edge,preFlat,initial,
    departures,zeroThird,centers,?_⟩
  intro atZero
  have zeroPorts := zeroThird atZero
  exact actual_earlier_five_nine_ten_nine t W w time before wide
    initial.1 zeroPorts.1 initial.2.2.2.2.1 zeroPorts.2.1

#print axioms retained_predecessor_prefixes
#print axioms same_flat_five_nine_ten_nine
#print axioms same_growing_five_nine_ten_nine
#print axioms actual_earlier_five_nine_ten_nine
#print axioms same_supplied_k2_1191_zero_earlier

end Direct196Nongrowth.TwoEntry1191ZeroEarlier
