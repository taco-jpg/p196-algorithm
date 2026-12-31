import Lean
import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Direct196Overflow.ActualPrefixFromTwo
import P196.Direct196Overflow.EighthBoundaryLift

/-!
SOURCE_ONLY_UNCOMPILED.
Two surviving G42 K heads have an actual eighth-coordinate bound.
Four complete saved raw records cover all73 two-step paths; the only
nongrowing older branch has original forbidden triple[1,15,5].
No saved mask is a premise. All coordinates are zero-based.
-/
namespace Direct196Overflow.COneAOneG42LowKBound
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseG42LowKOriginal[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.ZeroGapASecondActual
  let space := `Direct196Overflow.ZeroGapASecondActual
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "reuseG42LowKLift[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.EighthBoundaryLift
  let space := `Direct196Overflow.EighthBoundaryLift
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

def LowKHead (variant : Bool) : List Nat :=
  if variant then [7,5,18,18,16,1,8] else [7,1,4,4,12,1,8]

private def lowLHead (variant : Bool) : List Nat :=
  if variant then [3,12,18,18,17,10,3] else [3,10,11,11,15,10,3]

set_option maxHeartbeats 0 in
private theorem raw_first_checked (variant : Bool) :
    fastPrefixPredecessors (LowKHead variant)=[lowLHead variant] := by
  cases variant <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem raw_second_shape_checked (variant : Bool) :
    ((fastPrefixPredecessors (lowLHead variant)).all (fun w =>
      decide (w.take 3=[1,15,5] ∨
        (w.getD 0 0=12 ∧ (w.getD 6 0=1 ∨ w.getD 6 0=10)))))=true := by
  cases variant <;> decide +kernel

private theorem one_fifteen_five_absent :
    ¬ Agent124.Forward.Mem Agent124.FwdW3.fset [1,15,5] := by
  change ¬ ((Agent124.CodeCert.lookupC Agent124.FwdW3.fset
    (SevenColumn.Certificate.wordCode [1,15,5])).isSome = true)
  decide

private theorem small_flat_bound
    (x b out : Nat) (bounded : x≤11) (bit : b≤1)
    (reverse : 1=(x+b)/10)
    (emitted : out=x%10+(x+b)%10) :
    out≤3 ∨ out=9 := by
  have casesX : x=9 ∨ x=10 ∨ x=11 := by omega
  rcases casesX with nine | ten | eleven
  · right
    rw [nine] at reverse emitted
    omega
  · left
    rw [ten] at emitted
    omega
  · left
    rw [eleven] at emitted
    omega

private theorem room_of_head
    (variant : Bool) (n : Nat) (q : Nat → Nat)
    (three : 3≤n) (ad : Admissible n q)
    (head : wordPrefix q 7=LowKHead variant) : 13≤n := by
  by_cases large : 13≤n
  · exact large
  have q0 : q 0=7 := by
    cases variant <;> exact congrArg (fun w : List Nat => w.getD 0 0) head
  have q1 : q 1=(if variant then 5 else 1) := by
    cases variant <;> exact congrArg (fun w : List Nat => w.getD 1 0) head
  have q2 : q 2=(if variant then 18 else 4) := by
    cases variant <;> exact congrArg (fun w : List Nat => w.getD 2 0) head
  have q3 : q 3=(if variant then 18 else 4) := by
    cases variant <;> exact congrArg (fun w : List Nat => w.getD 3 0) head
  have q4 : q 4=(if variant then 16 else 12) := by
    cases variant <;> exact congrArg (fun w : List Nat => w.getD 4 0) head
  have q5 : q 5=1 := by
    cases variant <;> exact congrArg (fun w : List Nat => w.getD 5 0) head
  have q6 : q 6=8 := by
    cases variant <;> exact congrArg (fun w : List Nat => w.getD 6 0) head
  have small : n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 := by omega
  rcases small with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=2 by omega,q0,q2] at symmetric
    cases variant <;> simp at symmetric
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=3 by omega,q0,q3] at symmetric
    cases variant <;> simp at symmetric
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=4 by omega,q0,q4] at symmetric
    cases variant <;> simp at symmetric
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=5 by omega,q0,q5] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=6 by omega,q0,q6] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 1 (by omega)
    rw [show n-1-1=6 by omega,q1,q6] at symmetric
    cases variant <;> simp at symmetric
  · have symmetric := ad.2.2.2.1 2 (by omega)
    rw [show n-1-2=6 by omega,q2,q6] at symmetric
    cases variant <;> simp at symmetric
  · have symmetric := ad.2.2.2.1 3 (by omega)
    rw [show n-1-3=6 by omega,q3,q6] at symmetric
    cases variant <;> simp at symmetric
  · have symmetric := ad.2.2.2.1 4 (by omega)
    rw [show n-1-4=6 by omega,q4,q6] at symmetric
    cases variant <;> simp at symmetric
  · have symmetric := ad.2.2.2.1 5 (by omega)
    rw [show n-1-5=6 by omega,q5,q6] at symmetric
    omega

private theorem previous_raw
    (t n : Nat) (d : Nat → Nat)
    (clock : 1≤t) (room : 8≤n)
    (can : Canonical (orbit 196 t) d n) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=n ∧
      (∀ i,i<n → nextColumns (columnSum e K) K i=columnSum d n i) ∧
      n≤K+1 ∧ wordPrefix (columnSum e K) 7 ∈
        fastPrefixPredecessors (wordPrefix (columnSum d n) 7) := by
  obtain ⟨e,K,canE,next,maps⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t n d clock can
  have adE := canonical_admissible _ _ _ canE
  have upper : n≤K+1 := by
    rw [←next]
    unfold nextWidth
    split <;> omega
  have original := actual_mem_prefixPredecessors (columnSum e K) K 7
    adE (by decide) (by omega)
  have projected := reuseG42LowKOriginal[prefix_congr]
    (nextColumns (columnSum e K) K) (columnSum d n) n 7 (by omega) maps
  rw [projected] at original
  exact ⟨e,K,canE,next,maps,upper,fastPrefixPredecessors_mem_iff.mpr original⟩

theorem actual_low_k_eighth_bound
    (variant : Bool) (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=LowKHead variant) :
    columnSum d n 7≤3 ∨ columnSum d n 7=9 := by
  obtain ⟨u,W,canU,lower,upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨sameWidth,_⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique can canU
  have three : 3≤n := by omega
  have adD := canonical_admissible _ _ _ can
  have room : 13≤n := room_of_head variant n (columnSum d n) three adD head
  have clock : 19≤t := by omega
  obtain ⟨a,A,canA,nextA,mapA,upperA,memberA⟩ :=
    previous_raw t n d (by omega) (by omega) can
  obtain ⟨b,B,canB,nextB,mapB,upperB,memberB⟩ :=
    previous_raw (t-1) A a (by omega) (by omega) canA
  rw [show t-1-1=t-2 by omega] at canB
  rw [head,raw_first_checked variant] at memberA
  have headA : wordPrefix (columnSum a A) 7=lowLHead variant := by
    simpa only [List.mem_singleton] using memberA
  rw [headA] at memberB
  have checked := (List.all_eq_true.mp (raw_second_shape_checked variant))
    (wordPrefix (columnSum b B) 7) memberB
  have rawShape := of_decide_eq_true checked
  have shapeB : columnSum b B 0=12 ∧
      (columnSum b B 6=1 ∨ columnSum b B 6=10) := by
    rcases rawShape with bad | good
    · rw [reuseG42LowKOriginal[take_prefix] (columnSum b B) 7 3 (by decide)] at bad
      have invariant :=
        (Direct196Overflow.ActualPrefixFromTwo.actual_prefix_mem_from_two
          (t-2) B b canB (by omega)).2
      rw [bad] at invariant
      exact False.elim (one_fifteen_five_absent invariant)
    · exact good
  have a0 : columnSum a A 0=3 := by
    cases variant <;> exact congrArg (fun w : List Nat => w.getD 0 0) headA
  have a5 : columnSum a A 5=10 := by
    cases variant <;> exact congrArg (fun w : List Nat => w.getD 5 0) headA
  have a6 : columnSum a A 6=3 := by
    cases variant <;> exact congrArg (fun w : List Nat => w.getD 6 0) headA
  have d6 : columnSum d n 6=8 := by
    cases variant <;> exact congrArg (fun w : List Nat => w.getD 6 0) head
  have adA := canonical_admissible _ _ _ canA
  have adB := canonical_admissible _ _ _ canB
  have zeroA := outer_small_no_overflow (columnSum a A) A adA (by omega)
  have exactA : A=n := by
    simpa only [nextWidth,zeroA,if_true] using nextA
  have b0 := shapeB.1
  have b6 := shapeB.2
  have oneB := OverflowNormalizationNine.outer_large_overflow
    (columnSum b B) B adB (by omega)
  have emitted7B := reuseG42LowKLift[growing_emission]
    (columnSum b B) B 7 adB (by decide) (by omega) oneB
  rw [mapB 7 (by omega),show (7:Nat)-1=6 by decide] at emitted7B
  have farBitB := carry_bounded (columnSum b B) B adB.2.2.1 (B-7) (by omega)
  have a7Bound : columnSum a A 7≤11 := by
    rcases b6 with one | ten
    · rw [one] at emitted7B
      omega
    · rw [ten] at emitted7B
      omega
  have bit5A := carry_bounded (columnSum a A) A adA.2.2.1 5 (by omega)
  have low6A : carry (columnSum a A) 6=1 := by
    change (columnSum a A 5+carry (columnSum a A) 5)/10=1
    rw [a5]
    omega
  have low7A : carry (columnSum a A) 7=0 := by
    change (columnSum a A 6+carry (columnSum a A) 6)/10=0
    rw [a6,low6A]
  have farBitA := carry_bounded (columnSum a A) A adA.2.2.1 (A-7) (by omega)
  have emitted6A := folded_emission_no_overflow (columnSum a A) A 6
    (by omega) adA.2.2.2.1 zeroA
  rw [mapA 6 (by omega),d6,a6,low6A,show A-1-6=A-7 by omega] at emitted6A
  have far7A : carry (columnSum a A) (A-7)=1 := by omega
  have reverse7A := (folded_carry_transition (columnSum a A) A 7
    (by omega) adA.2.2.2.1).2
  rw [far7A,show A-1-7=A-8 by omega] at reverse7A
  have emitted7A := folded_emission_no_overflow (columnSum a A) A 7
    (by omega) adA.2.2.2.1 zeroA
  rw [mapA 7 (by omega),low7A,show A-1-7=A-8 by omega] at emitted7A
  simp only [Nat.add_zero] at emitted7A
  exact small_flat_bound (columnSum a A 7)
    (carry (columnSum a A) (A-8)) (columnSum d n 7)
    a7Bound (carry_bounded (columnSum a A) A adA.2.2.1 (A-8) (by omega))
    reverse7A emitted7A

#print axioms LowKHead
#print axioms actual_low_k_eighth_bound
end Direct196Overflow.COneAOneG42LowKBound
