import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED_CHECKPOINT.
The growing M→L cell state behind the first-K tenth-coordinate restriction.
This is primitive Nat arithmetic only. It is not an actual-orbit witness.
The SAME physical attachment 和 the twelve saved N heads remain pending.
No inverse, pruning, scalar enumeration or accepted-provider replay is performed.
-/
namespace Direct196Overflow.COneAOneG47FirstKOlderScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

private theorem growing_nine_fourteen_eight_state
    (s a x h b y c v z w d : Nat)
    (previous : s=4 ∨ s=13)
    (lowBit : a≤1) (xBound : x≤18)
    (highBit : h≤1) (nextBit : b≤1)
    (yBound : y≤18) (lastBit : c≤1)
    (zBound : z≤18) (endBit : d≤1)
    (reverse : h=(x+b)/10)
    (ordinary : v=(x+(s+a)/10)/10)
    (reverseNext : b=(y+c)/10)
    (ordinaryNext : w=(y+v)/10)
    (reverseLast : c=(z+d)/10)
    (emitted : 9=(x+(s+a)/10)%10+(s+h)%10)
    (emittedNext : 14=(y+v)%10+(x+b)%10)
    (emittedLast : 8=(z+w)%10+(y+c)%10) :
    (x=5 ∨ x=14) ∧ y=18 ∧ z=9 ∧ b=1 ∧ c=0 ∧ d=0 ∧
    w=1 ∧ (z+w)/10=1 := by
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
  have vBound : v≤1 := by omega
  have yAndBit : y=18 ∧ b=1 := by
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
        exact ⟨yHigh,highOne⟩
    · have lowOne : v=1 := by
        rw [fourteen] at ordinary
        omega
      rw [fourteen,lowOne] at emittedNext
      by_cases highZero : b=0
      · rw [highZero] at reverseNext emittedNext
        have yUpper : y≤9 := by omega
        by_cases edge : y=9
        · rw [edge] at emittedNext
          omega
        · have ySmall : y≤8 := by omega
          have lowMod : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
          rw [lowMod] at emittedNext
          omega
      · have highOne : b=1 := by omega
        rw [highOne] at reverseNext emittedNext
        have yHigh : y=18 := by omega
        exact ⟨yHigh,highOne⟩
  have yHigh := yAndBit.1
  have highOne := yAndBit.2
  have ordinaryOne : w=1 := by
    rw [yHigh] at ordinaryNext
    omega
  rw [yHigh,ordinaryOne] at emittedLast
  have highMod : (18+c)%10=8+c := by omega
  rw [highMod] at emittedLast
  have lastZero : c=0 := by omega
  have zNine : z=9 := by omega
  rw [lastZero,zNine] at reverseLast
  have endZero : d=0 := by omega
  refine ⟨sourceCases,yHigh,zNine,highOne,lastZero,endZero,ordinaryOne,?_⟩
  rw [zNine,ordinaryOne]

/- A local arithmetic alternative that prevents silently replacing x=5∨14 by x=14. -/
private theorem five_eighteen_nine_scalar_witness :
    (0:Nat)=(5+1)/10 ∧
    (0:Nat)=(5+(4+0)/10)/10 ∧
    (1:Nat)=(18+0)/10 ∧
    (1:Nat)=(18+0)/10 ∧
    (0:Nat)=(9+0)/10 ∧
    (9:Nat)=(5+(4+0)/10)%10+(4+0)%10 ∧
    (14:Nat)=(18+0)%10+(5+1)%10 ∧
    (8:Nat)=(9+1)%10+(18+0)%10 := by
  decide

#print axioms growing_nine_fourteen_eight_state
#print axioms five_eighteen_nine_scalar_witness
end Direct196Overflow.COneAOneG47FirstKOlderScalar
