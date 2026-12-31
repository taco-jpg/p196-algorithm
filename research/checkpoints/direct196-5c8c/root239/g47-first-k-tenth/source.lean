import Lean
import P196.Direct196Overflow.COneAOneG47FirstKZero

/-!
SOURCE_ONLY_UNCOMPILED.
A conditional tenth-coordinate restriction for the first surviving G47 K.
The exact old two raw rows and actual predecessor factory are reused.
No inverse row, pruning pass, boundary mask or scalar enumeration is added.
All coordinates are zero-based and reflected cuts use their own widths.
-/
namespace Direct196Overflow.COneAOneG47FirstKTenth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseG47FirstKTenthCap[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.COneAOneG47FirstKZero
  let space := `Direct196Overflow.COneAOneG47FirstKZero
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem flat_one_one_nine
    (x b : Nat) (bounded : x≤18) (bit : b≤1)
    (reverse : 1=(x+b)/10)
    (emitted : 9=(x+1)%10+(x+b)%10) : x=14 ∧ b=0 := by
  have lower : 9≤x := by omega
  by_cases edge : x=9
  · rw [edge] at reverse emitted
    omega
  · have interior : 10≤x := by omega
    omega

private theorem growing_nine_fourteen_lower
    (s a x h b y c v z out : Nat)
    (previous : s=4 ∨ s=13)
    (lowBit : a≤1) (bounded : x≤18)
    (highBit : h≤1) (nextBit : b≤1)
    (yBound : y≤18) (lastBit : c≤1)
    (reverse : h=(x+b)/10)
    (ordinary : v=(x+(s+a)/10)/10)
    (reverseNext : b=(y+c)/10)
    (emitted : 9=(x+(s+a)/10)%10+(s+h)%10)
    (emittedNext : 14=(y+v)%10+(x+b)%10)
    (emittedLast : out=z%10+(y+c)%10) : 8≤out := by
  have sourceCases : x=5 ∨ x=14 := by
    rcases previous with four | thirteen
    · rw [four] at emitted
      have low : (4+a)/10=0 := by omega
      rw [low,Nat.add_zero] at emitted
      by_cases highZero : h=0
      · rw [highZero] at reverse emitted
        omega
      · have highOne : h=1 := by omega
        rw [highOne] at reverse emitted
        omega
    · rw [thirteen] at emitted
      have low : (13+a)/10=1 := by omega
      rw [low] at emitted
      by_cases highZero : h=0
      · rw [highZero] at reverse emitted
        omega
      · have highOne : h=1 := by omega
        rw [highOne] at reverse emitted
        omega
  have sourceLow : (s+a)/10≤1 := by
    rcases previous with four | thirteen <;> omega
  rcases sourceCases with five | fourteen
  · have lowZero : v=0 := by
      rw [five] at ordinary
      omega
    rw [five,lowZero] at emittedNext
    simp only [Nat.add_zero] at emittedNext
    by_cases highZero : b=0
    · rw [highZero] at reverseNext emittedNext
      have yNine : y=9 := by omega
      have lastZero : c=0 := by omega
      rw [yNine,lastZero] at emittedLast
      omega
    · have highOne : b=1 := by omega
      rw [highOne] at reverseNext emittedNext
      have yHigh : y=18 := by omega
      rw [yHigh] at emittedLast
      omega
  · have lowOne : v=1 := by
      rw [fourteen] at ordinary
      omega
    rw [fourteen,lowOne] at emittedNext
    have highOne : b=1 := by omega
    rw [highOne] at reverseNext emittedNext
    have yHigh : y=18 := by omega
    rw [yHigh] at emittedLast
    omega

private theorem flat_eight_nine_cases
    (x b out : Nat) (lower : 8≤x) (upper : x≤9) (bit : b≤1)
    (reverse : 0=(x+b)/10)
    (emitted : out=(x+1)%10+(x+b)%10) :
    out=9 ∨ out=17 ∨ out=18 := by
  have casesX : x=8 ∨ x=9 := by omega
  rcases casesX with eight | nine
  · rw [eight] at emitted
    omega
  · rw [nine] at reverse emitted
    omega

theorem actual_first_k_zero_nine_tenth_cases
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[7,1,4,9,4,9,3])
    (zero : columnSum d n 7=0) (nine : columnSum d n 8=9) :
    columnSum d n 9=9 ∨ columnSum d n 9=17 ∨ columnSum d n 9=18 := by
  obtain ⟨u,W,canU,lower,upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨sameWidth,_⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique can canU
  have three : 3≤n := by omega
  have adD := canonical_admissible _ _ _ can
  have room : 13≤n := reuseG47FirstKTenthCap[room_of_head] n (columnSum d n) three adD head
  have clock : 19≤t := by omega
  have d6 : columnSum d n 6=3 :=
    congrArg (fun w : List Nat => w.getD 6 0) head
  obtain ⟨a,A,canA,nextA,mapA,upperA,memberA⟩ :=
    reuseG47FirstK[previous_raw] t n d (by omega) (by omega) can
  rw [head,reuseG47FirstKTenthCap[raw_first_checked]] at memberA
  have casesA :
      wordPrefix (columnSum a A) 7=[3,10,11,14,1,9,11] ∨
      wordPrefix (columnSum a A) 7=[3,10,11,14,1,14,11] := by
    simpa only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] using memberA
  rcases casesA with headA | headA
  · have a0 : columnSum a A 0=3 :=
      congrArg (fun w : List Nat => w.getD 0 0) headA
    have a4 : columnSum a A 4=1 :=
      congrArg (fun w : List Nat => w.getD 4 0) headA
    have a5 : columnSum a A 5=9 :=
      congrArg (fun w : List Nat => w.getD 5 0) headA
    have a6 : columnSum a A 6=11 :=
      congrArg (fun w : List Nat => w.getD 6 0) headA
    have adA := canonical_admissible _ _ _ canA
    have zeroA := outer_small_no_overflow (columnSum a A) A adA (by omega)
    have exactA : A=n := by
      simpa only [nextWidth,zeroA,if_true] using nextA
    have bit4A := carry_bounded (columnSum a A) A adA.2.2.1 4 (by omega)
    have low5A : carry (columnSum a A) 5=0 := by
      change (columnSum a A 4+carry (columnSum a A) 4)/10=0
      rw [a4]
      omega
    have low6A : carry (columnSum a A) 6=0 := by
      change (columnSum a A 5+carry (columnSum a A) 5)/10=0
      rw [a5,low5A]
    have low7A : carry (columnSum a A) 7=1 := by
      change (columnSum a A 6+carry (columnSum a A) 6)/10=1
      rw [a6,low6A]
    have bit7A := carry_bounded (columnSum a A) A adA.2.2.1 (A-7) (by omega)
    have emitted6A := folded_emission_no_overflow (columnSum a A) A 6
      (by omega) adA.2.2.2.1 zeroA
    rw [mapA 6 (by omega),d6,a6,low6A,show A-1-6=A-7 by omega] at emitted6A
    have far7A : carry (columnSum a A) (A-7)=1 := by omega
    have reverse7A := (folded_carry_transition (columnSum a A) A 7
      (by omega) adA.2.2.2.1).2
    rw [far7A,show A-1-7=A-8 by omega] at reverse7A
    have emitted7A := folded_emission_no_overflow (columnSum a A) A 7
      (by omega) adA.2.2.2.1 zeroA
    rw [mapA 7 (by omega),zero,low7A,show A-1-7=A-8 by omega] at emitted7A
    have localA := reuseG47FirstKTenthCap[flat_one_one_zero] (columnSum a A 7)
      (carry (columnSum a A) (A-8))
      (adA.2.2.1 7 (by omega))
      (carry_bounded (columnSum a A) A adA.2.2.1 (A-8) (by omega))
      reverse7A emitted7A
    have aSeven := localA.1
    have far8A := localA.2
    have low8A : carry (columnSum a A) 8=1 := by
      change (columnSum a A 7+carry (columnSum a A) 7)/10=1
      rw [aSeven,low7A]
    have reverse8A := (folded_carry_transition (columnSum a A) A 8
      (by omega) adA.2.2.2.1).2
    rw [far8A,show A-1-8=A-9 by omega] at reverse8A
    have emitted8A := folded_emission_no_overflow (columnSum a A) A 8
      (by omega) adA.2.2.2.1 zeroA
    rw [mapA 8 (by omega),nine,low8A,show A-1-8=A-9 by omega] at emitted8A
    have local8A := flat_one_one_nine (columnSum a A 8)
      (carry (columnSum a A) (A-9))
      (adA.2.2.1 8 (by omega))
      (carry_bounded (columnSum a A) A adA.2.2.1 (A-9) (by omega))
      reverse8A emitted8A
    have aEight := local8A.1
    have far9A := local8A.2
    have low9A : carry (columnSum a A) 9=1 := by
      change (columnSum a A 8+carry (columnSum a A) 8)/10=1
      rw [aEight,low8A]
    obtain ⟨b,B,canB,nextB,mapB,upperB,memberB⟩ :=
      reuseG47FirstK[previous_raw] (t-1) A a (by omega) (by omega) canA
    rw [show t-1-1=t-2 by omega] at canB
    rw [headA] at memberB
    have checked := (List.all_eq_true.mp reuseG47FirstKTenthCap[raw_second_shape_checked])
      (wordPrefix (columnSum b B) 7) memberB
    have rawShape := of_decide_eq_true checked
    have shapeB : columnSum b B 0=12 ∧
        (columnSum b B 6=4 ∨ columnSum b B 6=13) := by
      rcases rawShape with bad | good
      · rw [reuseG47FirstKOriginal[take_prefix] (columnSum b B) 7 3 (by decide)] at bad
        have invariant :=
          (Direct196Overflow.ActualPrefixFromTwo.actual_prefix_mem_from_two
            (t-2) B b canB (by omega)).2
        rw [bad] at invariant
        exact False.elim (reuseG47FirstK[one_fifteen_five_absent] invariant)
      · exact good
    have adB := canonical_admissible _ _ _ canB
    have b0 := shapeB.1
    have b6 := shapeB.2
    have oneB := OverflowNormalizationNine.outer_large_overflow
      (columnSum b B) B adB (by omega)
    have bitLow6B := carry_bounded (columnSum b B) B adB.2.2.1 6 (by omega)
    have low7B : carry (columnSum b B) 7 =
        (columnSum b B 6+carry (columnSum b B) 6)/10 := by rfl
    have bit7B := carry_bounded (columnSum b B) B adB.2.2.1 (B-7) (by omega)
    have bit8B := carry_bounded (columnSum b B) B adB.2.2.1 (B-8) (by omega)
    have reverse7B := (folded_carry_transition (columnSum b B) B 7
      (by omega) adB.2.2.2.1).2
    rw [show B-1-7=B-8 by omega] at reverse7B
    have emitted7B := reuseG47FirstKLift[growing_emission]
      (columnSum b B) B 7 adB (by decide) (by omega) oneB
    rw [mapB 7 (by omega),aSeven,show (7:Nat)-1=6 by decide,low7B] at emitted7B
    have emitted8B := reuseG47FirstKLift[growing_emission]
      (columnSum b B) B 8 adB (by decide) (by omega) oneB
    rw [mapB 8 (by omega),aEight,show (8:Nat)-1=7 by decide] at emitted8B
    have ordinary8B : carry (columnSum b B) 8 =
        (columnSum b B 7+(columnSum b B 6+carry (columnSum b B) 6)/10)/10 := by rfl
    have bit9B := carry_bounded (columnSum b B) B adB.2.2.1 (B-9) (by omega)
    have reverse8B := (folded_carry_transition (columnSum b B) B 8
      (by omega) adB.2.2.2.1).2
    rw [show B-1-8=B-9 by omega] at reverse8B
    have emitted9B := reuseG47FirstKLift[growing_emission]
      (columnSum b B) B 9 adB (by decide) (by omega) oneB
    rw [mapB 9 (by omega),show (9:Nat)-1=8 by decide] at emitted9B
    have aNineLower := growing_nine_fourteen_lower
      (columnSum b B 6) (carry (columnSum b B) 6)
      (columnSum b B 7) (carry (columnSum b B) (B-7))
      (carry (columnSum b B) (B-8)) (columnSum b B 8)
      (carry (columnSum b B) (B-9)) (carry (columnSum b B) 8)
      (columnSum b B 9+carry (columnSum b B) 9) (columnSum a A 9)
      b6 bitLow6B (adB.2.2.1 7 (by omega)) bit7B bit8B
      (adB.2.2.1 8 (by omega)) bit9B
      reverse7B ordinary8B reverse8B emitted7B emitted8B emitted9B
    have reverse9A := (folded_carry_transition (columnSum a A) A 9
      (by omega) adA.2.2.2.1).2
    rw [far9A,show A-1-9=A-10 by omega] at reverse9A
    have aNineUpper : columnSum a A 9≤9 := by omega
    have emitted9A := folded_emission_no_overflow (columnSum a A) A 9
      (by omega) adA.2.2.2.1 zeroA
    rw [mapA 9 (by omega),low9A,show A-1-9=A-10 by omega] at emitted9A
    exact flat_eight_nine_cases (columnSum a A 9)
      (carry (columnSum a A) (A-10)) (columnSum d n 9)
      aNineLower aNineUpper
      (carry_bounded (columnSum a A) A adA.2.2.1 (A-10) (by omega))
      reverse9A emitted9A
  · have a0 : columnSum a A 0=3 :=
      congrArg (fun w : List Nat => w.getD 0 0) headA
    have a5 : columnSum a A 5=14 :=
      congrArg (fun w : List Nat => w.getD 5 0) headA
    have a6 : columnSum a A 6=11 :=
      congrArg (fun w : List Nat => w.getD 6 0) headA
    have adA := canonical_admissible _ _ _ canA
    have zeroA := outer_small_no_overflow (columnSum a A) A adA (by omega)
    have exactA : A=n := by
      simpa only [nextWidth,zeroA,if_true] using nextA
    have bit5A := carry_bounded (columnSum a A) A adA.2.2.1 5 (by omega)
    have low6A : carry (columnSum a A) 6=1 := by
      change (columnSum a A 5+carry (columnSum a A) 5)/10=1
      rw [a5]
      omega
    have low7A : carry (columnSum a A) 7=1 := by
      change (columnSum a A 6+carry (columnSum a A) 6)/10=1
      rw [a6,low6A]
    have bit7A := carry_bounded (columnSum a A) A adA.2.2.1 (A-7) (by omega)
    have emitted6A := folded_emission_no_overflow (columnSum a A) A 6
      (by omega) adA.2.2.2.1 zeroA
    rw [mapA 6 (by omega),d6,a6,low6A,show A-1-6=A-7 by omega] at emitted6A
    have far7A : carry (columnSum a A) (A-7)=0 := by omega
    have reverse7A := (folded_carry_transition (columnSum a A) A 7
      (by omega) adA.2.2.2.1).2
    rw [far7A,show A-1-7=A-8 by omega] at reverse7A
    have emitted7A := folded_emission_no_overflow (columnSum a A) A 7
      (by omega) adA.2.2.2.1 zeroA
    rw [mapA 7 (by omega),zero,low7A,show A-1-7=A-8 by omega] at emitted7A
    exact False.elim (reuseG47FirstK[flat_one_zero_cannot_emit_zero]
      (columnSum a A 7) (carry (columnSum a A) (A-8))
      (carry_bounded (columnSum a A) A adA.2.2.1 (A-8) (by omega))
      reverse7A.symm emitted7A)


#print axioms actual_first_k_zero_nine_tenth_cases
end Direct196Overflow.COneAOneG47FirstKTenth
