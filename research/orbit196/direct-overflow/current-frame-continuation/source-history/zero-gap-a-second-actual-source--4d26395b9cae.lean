import Lean
import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Direct196Overflow.ActualPrefixFromTwo

/-!
SOURCE_ONLY_UNCOMPILED.
The first retained G47 J head cannot have eighth coefficient1 on the
actual196 orbit. Four complete saved raw rows cover both branches.
One branch is excluded by two exact nongrowing physical cells.
The other reaches the original4194-forbidden head[1,15,5].
Saved eighth masks are not premises, certificates, or conclusions.
All coefficients are zero-based; each carry uses its own row width.
-/
namespace Direct196Overflow.COneAOneG47FirstLiveEighth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseG47FirstOriginal[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.ZeroGapASecondActual
  let space := `Direct196Overflow.ZeroGapASecondActual
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

set_option maxHeartbeats 0 in
private theorem raw_rows_checked :
    fastPrefixPredecessors [14,2,8,9,8,9,6] =
      [[7,1,4,4,14,4,3],[7,1,4,4,14,9,2]] ∧
    fastPrefixPredecessors [7,1,4,4,14,4,3] =
      [[3,10,11,11,16,11,11]] ∧
    fastPrefixPredecessors [7,1,4,4,14,9,2] =
      [[3,10,11,11,16,14,0]] ∧
    fastPrefixPredecessors [3,10,11,11,16,14,0] =
      [[1,15,5,5,18,6,10]] := by
  decide +kernel

private theorem one_fifteen_five_absent :
    ¬ Agent124.Forward.Mem Agent124.FwdW3.fset [1,15,5] := by
  change ¬ ((Agent124.CodeCert.lookupC Agent124.FwdW3.fset
    (SevenColumn.Certificate.wordCode [1,15,5])).isSome = true)
  decide

private theorem flat_one_forces_zero
    (x b : Nat) (bit : b≤1) (reverse : (x+b)/10=0)
    (emitted : 1=x%10+(x+b)%10) : x=0 ∧ b=1 := by
  have small : x≤9 := by omega
  omega

private theorem flat_one_zero_cannot_emit_zero
    (y c : Nat) (bit : c≤1) (reverse : (y+c)/10=0)
    (emitted : 0=(y+1)%10+(y+c)%10) : False := by
  have small : y≤9 := by omega
  by_cases last : y=9
  · subst y
    omega
  · have strict : y≤8 := by omega
    omega


private theorem room_of_head
    (n : Nat) (q : Nat → Nat) (three : 3≤n) (ad : Admissible n q)
    (head : wordPrefix q 7=[14,2,8,9,8,9,6]) : 10≤n := by
  by_cases large : 10≤n
  · exact large
  have q0 : q 0=14 := congrArg (fun w : List Nat => w.getD 0 0) head
  have q1 : q 1=2 := congrArg (fun w : List Nat => w.getD 1 0) head
  have q2 : q 2=8 := congrArg (fun w : List Nat => w.getD 2 0) head
  have q3 : q 3=9 := congrArg (fun w : List Nat => w.getD 3 0) head
  have q4 : q 4=8 := congrArg (fun w : List Nat => w.getD 4 0) head
  have q5 : q 5=9 := congrArg (fun w : List Nat => w.getD 5 0) head
  have q6 : q 6=6 := congrArg (fun w : List Nat => w.getD 6 0) head
  have small : n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by omega
  rcases small with hn | hn | hn | hn | hn | hn | hn
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=2 by omega,q0,q2] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=3 by omega,q0,q3] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=4 by omega,q0,q4] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=5 by omega,q0,q5] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=6 by omega,q0,q6] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 1 (by omega)
    rw [show n-1-1=6 by omega,q1,q6] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 2 (by omega)
    rw [show n-1-2=6 by omega,q2,q6] at symmetric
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
  have projected := reuseG47FirstOriginal[prefix_congr]
    (nextColumns (columnSum e K) K) (columnSum d n) n 7 (by omega) maps
  rw [projected] at original
  exact ⟨e,K,canE,next,maps,upper,fastPrefixPredecessors_mem_iff.mpr original⟩

theorem actual_first_live_eighth_ne_one
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[14,2,8,9,8,9,6]) :
    columnSum d n 7≠1 := by
  intro one
  obtain ⟨u,W,canU,lower,upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨sameWidth,_⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique can canU
  have three : 3≤n := by omega
  have adD := canonical_admissible _ _ _ can
  have room : 10≤n := room_of_head n (columnSum d n) three adD head
  have clock : 13≤t := by omega
  have d6 : columnSum d n 6=6 :=
    congrArg (fun w : List Nat => w.getD 6 0) head
  obtain ⟨a,A,canA,nextA,mapA,upperA,memberA⟩ :=
    previous_raw t n d (by omega) (by omega) can
  obtain ⟨b,B,canB,nextB,mapB,upperB,memberB⟩ :=
    previous_raw (t-1) A a (by omega) (by omega) canA
  rw [show t-1-1=t-2 by omega] at canB
  rw [head,raw_rows_checked.1] at memberA
  have casesA :
      wordPrefix (columnSum a A) 7=[7,1,4,4,14,4,3] ∨
      wordPrefix (columnSum a A) 7=[7,1,4,4,14,9,2] := by
    simpa only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] using memberA
  rcases casesA with headA | headA
  · rw [headA,raw_rows_checked.2.1] at memberB
    have headB : wordPrefix (columnSum b B) 7=[3,10,11,11,16,11,11] := by
      simpa only [List.mem_singleton] using memberB
    have a0 : columnSum a A 0=7 :=
      congrArg (fun w : List Nat => w.getD 0 0) headA
    have a1 : columnSum a A 1=1 :=
      congrArg (fun w : List Nat => w.getD 1 0) headA
    have a2 : columnSum a A 2=4 :=
      congrArg (fun w : List Nat => w.getD 2 0) headA
    have a3 : columnSum a A 3=4 :=
      congrArg (fun w : List Nat => w.getD 3 0) headA
    have a4 : columnSum a A 4=14 :=
      congrArg (fun w : List Nat => w.getD 4 0) headA
    have a5 : columnSum a A 5=4 :=
      congrArg (fun w : List Nat => w.getD 5 0) headA
    have a6 : columnSum a A 6=3 :=
      congrArg (fun w : List Nat => w.getD 6 0) headA
    have b0 : columnSum b B 0=3 :=
      congrArg (fun w : List Nat => w.getD 0 0) headB
    have b1 : columnSum b B 1=10 :=
      congrArg (fun w : List Nat => w.getD 1 0) headB
    have b2 : columnSum b B 2=11 :=
      congrArg (fun w : List Nat => w.getD 2 0) headB
    have b3 : columnSum b B 3=11 :=
      congrArg (fun w : List Nat => w.getD 3 0) headB
    have b4 : columnSum b B 4=16 :=
      congrArg (fun w : List Nat => w.getD 4 0) headB
    have b5 : columnSum b B 5=11 :=
      congrArg (fun w : List Nat => w.getD 5 0) headB
    have b6 : columnSum b B 6=11 :=
      congrArg (fun w : List Nat => w.getD 6 0) headB
    have adA := canonical_admissible _ _ _ canA
    have adB := canonical_admissible _ _ _ canB
    have zeroA := outer_small_no_overflow (columnSum a A) A adA (by omega)
    have zeroB := outer_small_no_overflow (columnSum b B) B adB (by omega)
    have exactA : A=n := by simpa only [nextWidth,zeroA,if_true] using nextA
    have exactB : B=A := by simpa only [nextWidth,zeroB,if_true] using nextB
    have low6A : carry (columnSum a A) 6=0 := by
      simp only [DecimalDigits.carry,a0,a1,a2,a3,a4,a5]
    have low7A : carry (columnSum a A) 7=0 := by
      change (columnSum a A 6+carry (columnSum a A) 6)/10=0
      rw [a6,low6A]
    have low6B : carry (columnSum b B) 6=1 := by
      simp only [DecimalDigits.carry,b0,b1,b2,b3,b4,b5]
    have low7B : carry (columnSum b B) 7=1 := by
      change (columnSum b B 6+carry (columnSum b B) 6)/10=1
      rw [b6,low6B]
    have bit7A := carry_bounded (columnSum a A) A adA.2.2.1 (A-7) (by omega)
    have emitted6A := folded_emission_no_overflow (columnSum a A) A 6
      (by omega) adA.2.2.2.1 zeroA
    rw [mapA 6 (by omega),d6,a6,low6A,show A-1-6=A-7 by omega] at emitted6A
    have far7A : carry (columnSum a A) (A-7)=0 := by omega
    have bit7B := carry_bounded (columnSum b B) B adB.2.2.1 (B-7) (by omega)
    have emitted6B := folded_emission_no_overflow (columnSum b B) B 6
      (by omega) adB.2.2.2.1 zeroB
    rw [mapB 6 (by omega),a6,b6,low6B,show B-1-6=B-7 by omega] at emitted6B
    have far7B : carry (columnSum b B) (B-7)=0 := by omega
    have reverse7A := (folded_carry_transition (columnSum a A) A 7
      (by omega) adA.2.2.2.1).2
    rw [far7A,show A-1-7=A-8 by omega] at reverse7A
    have emitted7A := folded_emission_no_overflow (columnSum a A) A 7
      (by omega) adA.2.2.2.1 zeroA
    rw [mapA 7 (by omega),one,low7A,show A-1-7=A-8 by omega] at emitted7A
    simp only [Nat.add_zero] at emitted7A
    have aSeven := (flat_one_forces_zero (columnSum a A 7)
      (carry (columnSum a A) (A-8))
      (carry_bounded (columnSum a A) A adA.2.2.1 (A-8) (by omega))
      reverse7A.symm emitted7A).1
    have reverse7B := (folded_carry_transition (columnSum b B) B 7
      (by omega) adB.2.2.2.1).2
    rw [far7B,show B-1-7=B-8 by omega] at reverse7B
    have emitted7B := folded_emission_no_overflow (columnSum b B) B 7
      (by omega) adB.2.2.2.1 zeroB
    rw [mapB 7 (by omega),aSeven,low7B,show B-1-7=B-8 by omega] at emitted7B
    exact flat_one_zero_cannot_emit_zero (columnSum b B 7)
      (carry (columnSum b B) (B-8))
      (carry_bounded (columnSum b B) B adB.2.2.1 (B-8) (by omega))
      reverse7B.symm emitted7B
  · rw [headA,raw_rows_checked.2.2.1] at memberB
    have headB : wordPrefix (columnSum b B) 7=[3,10,11,11,16,14,0] := by
      simpa only [List.mem_singleton] using memberB
    obtain ⟨c,C,canC,nextC,mapC,upperC,memberC⟩ :=
      previous_raw (t-2) B b (by omega) (by omega) canB
    rw [show t-2-1=t-3 by omega] at canC
    rw [headB,raw_rows_checked.2.2.2] at memberC
    have headC : wordPrefix (columnSum c C) 7=[1,15,5,5,18,6,10] := by
      simpa only [List.mem_singleton] using memberC
    have shortC := congrArg (fun w : List Nat => w.take 3) headC
    change (wordPrefix (columnSum c C) 7).take 3 = [1,15,5] at shortC
    rw [reuseG47FirstOriginal[take_prefix] (columnSum c C) 7 3 (by decide)] at shortC
    have invariant :=
      (Direct196Overflow.ActualPrefixFromTwo.actual_prefix_mem_from_two
        (t-3) C c canC (by omega)).2
    rw [shortC] at invariant
    exact one_fifteen_five_absent invariant

#print axioms actual_first_live_eighth_ne_one
end Direct196Overflow.COneAOneG47FirstLiveEighth
