import P196.Direct196Overflow.COneAOneG47FirstLiveEighth
import P196.Direct196Overflow.EighthBoundaryLift

/-! SOURCE_ONLY_UNCOMPILED. Three complete existing singleton raw rows.
The SAME actual head [14,11,17,18,8,9,6] cannot have coordinates7,8 equal1,9.
All three actual maps and own-width carry recurrences are retained.
No saved mask, new inverse evaluation, or pruning round is used. -/
namespace Direct196Overflow.COneAOneG47LastHeadNine
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseG47LastFactory[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.COneAOneG47FirstLiveEighth
  let space := `Direct196Overflow.COneAOneG47FirstLiveEighth
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "reuseG47LastLift[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.EighthBoundaryLift
  let space := `Direct196Overflow.EighthBoundaryLift
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

set_option maxHeartbeats 0 in
private theorem raw_rows_checked :
    fastPrefixPredecessors [14,11,17,18,8,9,6] =
      [[7,5,18,18,13,14,2]] ∧
    fastPrefixPredecessors [7,5,18,18,13,14,2] =
      [[3,12,18,18,16,6,11]] ∧
    fastPrefixPredecessors [3,12,18,18,16,6,11] =
      [[12,18,18,18,16,9,1]] := by
  decide +kernel

private theorem flat_zero_one_emits_one
    (x b : Nat) (bound : x≤18) (bit : b≤1)
    (reverse : (x+b)/10=1)
    (emitted : 1=x%10+(x+b)%10) : x=10 ∧ b=1 := by
  by_cases nine : x=9
  · subst x
    omega
  · have lower : 10≤x := by omega
    omega

private theorem flat_one_one_emits_nine
    (x b : Nat) (bound : x≤18) (bit : b≤1)
    (reverse : (x+b)/10=1)
    (emitted : 9=(x+1)%10+(x+b)%10) : x=14 ∧ b=0 := by
  by_cases nine : x=9
  · subst x
    omega
  · have lower : 10≤x := by omega
    omega

private theorem flat_one_zero_emits_ten
    (x b : Nat) (bit : b≤1) (reverse : (x+b)/10=0)
    (emitted : 10=(x+1)%10+(x+b)%10) : x=4 ∧ b=1 := by
  have upper : x≤9 := by omega
  by_cases nine : x=9
  · subst x
    omega
  · have strict : x≤8 := by omega
    omega

private theorem flat_zero_one_emits_fourteen
    (x b : Nat) (bound : x≤18) (bit : b≤1)
    (reverse : (x+b)/10=1)
    (emitted : 14=x%10+(x+b)%10) : x=17 ∧ b=0 := by
  by_cases nine : x=9
  · subst x
    omega
  · have lower : 10≤x := by omega
    omega

private theorem growing_four_limits_next
    (x h b z u : Nat) (bound : x≤18) (bitH : h≤1) (bitB : b≤1)
    (reverse : h=(x+b)/10)
    (here : 4=x%10+(1+h)%10)
    (emittedNext : u=(z+x/10)%10+(x+b)%10) : u≤13 := by
  have alternatives : x=3 ∨ x=12 := by omega
  have digitBound : (z+x/10)%10<10 := Nat.mod_lt _ (by decide)
  rcases alternatives with three | twelve <;> subst x <;> omega

private theorem room_of_head
    (n : Nat) (q : Nat → Nat) (three : 3≤n) (ad : Admissible n q)
    (head : wordPrefix q 7=[14,11,17,18,8,9,6]) : 10≤n := by
  by_cases large : 10≤n
  · exact large
  have q0 : q 0=14 := congrArg (fun w : List Nat => w.getD 0 0) head
  have q1 : q 1=11 := congrArg (fun w : List Nat => w.getD 1 0) head
  have q2 : q 2=17 := congrArg (fun w : List Nat => w.getD 2 0) head
  have q3 : q 3=18 := congrArg (fun w : List Nat => w.getD 3 0) head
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

theorem actual_last_live_eighth_ninth_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[14,11,17,18,8,9,6])
    (one : columnSum d n 7=1) (nine : columnSum d n 8=9) : False := by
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
    reuseG47LastFactory[previous_raw] t n d (by omega) (by omega) can
  obtain ⟨b,B,canB,nextB,mapB,upperB,memberB⟩ :=
    reuseG47LastFactory[previous_raw] (t-1) A a (by omega) (by omega) canA
  rw [show t-1-1=t-2 by omega] at canB
  obtain ⟨c,C,canC,nextC,mapC,upperC,memberC⟩ :=
    reuseG47LastFactory[previous_raw] (t-2) B b (by omega) (by omega) canB
  rw [show t-2-1=t-3 by omega] at canC
  rw [head,raw_rows_checked.1] at memberA
  have headA : wordPrefix (columnSum a A) 7=[7,5,18,18,13,14,2] := by
    simpa only [List.mem_singleton] using memberA
  rw [headA,raw_rows_checked.2.1] at memberB
  have headB : wordPrefix (columnSum b B) 7=[3,12,18,18,16,6,11] := by
    simpa only [List.mem_singleton] using memberB
  rw [headB,raw_rows_checked.2.2] at memberC
  have headC : wordPrefix (columnSum c C) 7=[12,18,18,18,16,9,1] := by
    simpa only [List.mem_singleton] using memberC
  have a0 : columnSum a A 0=7 :=
    congrArg (fun w : List Nat => w.getD 0 0) headA
  have a1 : columnSum a A 1=5 :=
    congrArg (fun w : List Nat => w.getD 1 0) headA
  have a2 : columnSum a A 2=18 :=
    congrArg (fun w : List Nat => w.getD 2 0) headA
  have a3 : columnSum a A 3=18 :=
    congrArg (fun w : List Nat => w.getD 3 0) headA
  have a4 : columnSum a A 4=13 :=
    congrArg (fun w : List Nat => w.getD 4 0) headA
  have a5 : columnSum a A 5=14 :=
    congrArg (fun w : List Nat => w.getD 5 0) headA
  have a6 : columnSum a A 6=2 :=
    congrArg (fun w : List Nat => w.getD 6 0) headA
  have b0 : columnSum b B 0=3 :=
    congrArg (fun w : List Nat => w.getD 0 0) headB
  have b1 : columnSum b B 1=12 :=
    congrArg (fun w : List Nat => w.getD 1 0) headB
  have b2 : columnSum b B 2=18 :=
    congrArg (fun w : List Nat => w.getD 2 0) headB
  have b3 : columnSum b B 3=18 :=
    congrArg (fun w : List Nat => w.getD 3 0) headB
  have b4 : columnSum b B 4=16 :=
    congrArg (fun w : List Nat => w.getD 4 0) headB
  have b5 : columnSum b B 5=6 :=
    congrArg (fun w : List Nat => w.getD 5 0) headB
  have b6 : columnSum b B 6=11 :=
    congrArg (fun w : List Nat => w.getD 6 0) headB
  have c0 : columnSum c C 0=12 :=
    congrArg (fun w : List Nat => w.getD 0 0) headC
  have c1 : columnSum c C 1=18 :=
    congrArg (fun w : List Nat => w.getD 1 0) headC
  have c2 : columnSum c C 2=18 :=
    congrArg (fun w : List Nat => w.getD 2 0) headC
  have c3 : columnSum c C 3=18 :=
    congrArg (fun w : List Nat => w.getD 3 0) headC
  have c4 : columnSum c C 4=16 :=
    congrArg (fun w : List Nat => w.getD 4 0) headC
  have c5 : columnSum c C 5=9 :=
    congrArg (fun w : List Nat => w.getD 5 0) headC
  have c6 : columnSum c C 6=1 :=
    congrArg (fun w : List Nat => w.getD 6 0) headC
  have adA := canonical_admissible _ _ _ canA
  have adB := canonical_admissible _ _ _ canB
  have adC := canonical_admissible _ _ _ canC
  have zeroA := outer_small_no_overflow (columnSum a A) A adA (by omega)
  have zeroB := outer_small_no_overflow (columnSum b B) B adB (by omega)
  have oneC := OverflowNormalizationNine.outer_large_overflow
    (columnSum c C) C adC (by omega)
  have exactA : A=n := by simpa only [nextWidth,zeroA,if_true] using nextA
  have exactB : B=A := by simpa only [nextWidth,zeroB,if_true] using nextB
  have exactC : C+1=B := by
    simpa only [nextWidth,oneC,show ¬(1:Nat)=0 by decide,if_false] using nextC
  have low6A : carry (columnSum a A) 6=1 := by
    simp only [DecimalDigits.carry,a0,a1,a2,a3,a4,a5]
  have low7A : carry (columnSum a A) 7=0 := by
    change (columnSum a A 6+carry (columnSum a A) 6)/10=0
    rw [a6,low6A]
  have low6B : carry (columnSum b B) 6=0 := by
    simp only [DecimalDigits.carry,b0,b1,b2,b3,b4,b5]
  have low7B : carry (columnSum b B) 7=1 := by
    change (columnSum b B 6+carry (columnSum b B) 6)/10=1
    rw [b6,low6B]
  have low6C : carry (columnSum c C) 6=1 := by
    simp only [DecimalDigits.carry,c0,c1,c2,c3,c4,c5]
  have low7C : carry (columnSum c C) 7=0 := by
    change (columnSum c C 6+carry (columnSum c C) 6)/10=0
    rw [c6,low6C]
  have bit7A := carry_bounded (columnSum a A) A adA.2.2.1 (A-7) (by omega)
  have emitted6A := folded_emission_no_overflow (columnSum a A) A 6
    (by omega) adA.2.2.2.1 zeroA
  rw [mapA 6 (by omega),d6,a6,low6A,show A-1-6=A-7 by omega] at emitted6A
  have far7A : carry (columnSum a A) (A-7)=1 := by omega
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
  obtain ⟨aSeven,far8A⟩ := flat_zero_one_emits_one
    (columnSum a A 7) (carry (columnSum a A) (A-8))
    (adA.2.2.1 7 (by omega))
    (carry_bounded (columnSum a A) A adA.2.2.1 (A-8) (by omega))
    reverse7A.symm emitted7A
  have low8A : carry (columnSum a A) 8=1 := by
    change (columnSum a A 7+carry (columnSum a A) 7)/10=1
    rw [aSeven,low7A]
  have reverse8A := (folded_carry_transition (columnSum a A) A 8
    (by omega) adA.2.2.2.1).2
  rw [far8A,show A-1-8=A-9 by omega] at reverse8A
  have emitted8A := folded_emission_no_overflow (columnSum a A) A 8
    (by omega) adA.2.2.2.1 zeroA
  rw [mapA 8 (by omega),nine,low8A,show A-1-8=A-9 by omega] at emitted8A
  obtain ⟨aEight,far9A⟩ := flat_one_one_emits_nine
    (columnSum a A 8) (carry (columnSum a A) (A-9))
    (adA.2.2.1 8 (by omega))
    (carry_bounded (columnSum a A) A adA.2.2.1 (A-9) (by omega))
    reverse8A.symm emitted8A

  have reverse7B := (folded_carry_transition (columnSum b B) B 7
    (by omega) adB.2.2.2.1).2
  rw [far7B,show B-1-7=B-8 by omega] at reverse7B
  have emitted7B := folded_emission_no_overflow (columnSum b B) B 7
    (by omega) adB.2.2.2.1 zeroB
  rw [mapB 7 (by omega),aSeven,low7B,show B-1-7=B-8 by omega] at emitted7B
  obtain ⟨bSeven,far8B⟩ := flat_one_zero_emits_ten
    (columnSum b B 7) (carry (columnSum b B) (B-8))
    (carry_bounded (columnSum b B) B adB.2.2.1 (B-8) (by omega))
    reverse7B.symm emitted7B
  have low8B : carry (columnSum b B) 8=0 := by
    change (columnSum b B 7+carry (columnSum b B) 7)/10=0
    rw [bSeven,low7B]
  have reverse8B := (folded_carry_transition (columnSum b B) B 8
    (by omega) adB.2.2.2.1).2
  rw [far8B,show B-1-8=B-9 by omega] at reverse8B
  have emitted8B := folded_emission_no_overflow (columnSum b B) B 8
    (by omega) adB.2.2.2.1 zeroB
  rw [mapB 8 (by omega),aEight,low8B,show B-1-8=B-9 by omega] at emitted8B
  simp only [Nat.add_zero] at emitted8B
  obtain ⟨bEight,far9B⟩ := flat_zero_one_emits_fourteen
    (columnSum b B 8) (carry (columnSum b B) (B-9))
    (adB.2.2.1 8 (by omega))
    (carry_bounded (columnSum b B) B adB.2.2.1 (B-9) (by omega))
    reverse8B.symm emitted8B

  have reverse7C := (folded_carry_transition (columnSum c C) C 7
    (by omega) adC.2.2.2.1).2
  rw [show C-1-7=C-8 by omega] at reverse7C
  have emitted7C := reuseG47LastLift[growing_emission]
    (columnSum c C) C 7 adC (by decide) (by omega) oneC
  rw [mapC 7 (by omega),bSeven,low7C,show (7:Nat)-1=6 by decide,c6] at emitted7C
  simp only [Nat.add_zero] at emitted7C
  have low8C : carry (columnSum c C) 8=columnSum c C 7/10 := by
    change (columnSum c C 7+carry (columnSum c C) 7)/10=columnSum c C 7/10
    rw [low7C,Nat.add_zero]
  have emitted8C := reuseG47LastLift[growing_emission]
    (columnSum c C) C 8 adC (by decide) (by omega) oneC
  rw [mapC 8 (by omega),bEight,low8C,show (8:Nat)-1=7 by decide] at emitted8C
  have impossible := growing_four_limits_next
    (columnSum c C 7) (carry (columnSum c C) (C-7))
    (carry (columnSum c C) (C-8)) (columnSum c C 8) 17
    (adC.2.2.1 7 (by omega))
    (carry_bounded (columnSum c C) C adC.2.2.1 (C-7) (by omega))
    (carry_bounded (columnSum c C) C adC.2.2.1 (C-8) (by omega))
    reverse7C emitted7C emitted8C
  omega

#print axioms actual_last_live_eighth_ninth_impossible
end Direct196Overflow.COneAOneG47LastHeadNine
