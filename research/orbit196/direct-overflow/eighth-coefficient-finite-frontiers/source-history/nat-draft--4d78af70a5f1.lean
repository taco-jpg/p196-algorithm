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
