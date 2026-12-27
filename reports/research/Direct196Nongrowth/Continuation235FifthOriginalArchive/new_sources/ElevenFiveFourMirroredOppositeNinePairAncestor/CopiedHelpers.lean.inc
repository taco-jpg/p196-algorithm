private theorem back_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    carry q (L-i) = (q i + carry q (L-(i+1))) / 10 := by
  have he := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

private theorem growth_identity (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hg : carry q N = 1)
    (hi0 : 0 < i) (hi : i < N) :
    nextColumns q N i + 10 * carry q (N-(i-1)) =
      output q i + q (i-1) + carry q (N-i) := by
  have he := next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg
  have hc := column_equation q i
  have hind : N-i+1 = N-(i-1) := by omega
  rw [hind] at he
  omega

private theorem incoming_a_base (a alpha delta back lowNext c : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hDelta : delta≤1)
    (hC0 : 1≤c) (hC8 : c≤8)
    (hBack : back=(a+delta)/10) (hLow : lowNext=(a+alpha)/10)
    (hBalance : a+back=c+10*lowNext) :
    a=c+9*back ∧ lowNext=back := by
  by_cases hSmall : a≤8
  · have hBDiv : (a+delta)/10=0 := Nat.div_eq_of_lt (by omega)
    have hLDiv : (a+alpha)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hBDiv] at hBack
    rw [hLDiv] at hLow
    omega
  · by_cases hNine : a=9
    · have hBackBound : back≤1 := by omega
      have hLowBound : lowNext≤1 := by omega
      omega
    · have hBDiv : (a+delta)/10=1 := by
        clear hBalance
        omega
      have hLDiv : (a+alpha)/10=1 := by
        clear hBalance
        omega
      rw [hBDiv] at hBack
      rw [hLDiv] at hLow
      omega

private theorem shifted_balance
    (a previous backPrevious back lowPrevious lowNext e base : Nat)
    (hPrevious : previous=base+9*backPrevious)
    (hLowPrevious : lowPrevious=backPrevious)
    (hBalance : a+lowPrevious+previous+back=e+10*backPrevious+10*lowNext) :
    a+back+base=e+10*lowNext := by
  omega

private theorem incoming_column_balance (a e : Nat → Nat) (A E j : Nat)
    (ha : Admissible A a) (hEA : E=A+1)
    (hag : carry a A=1) (hae : ∀ k, k<E → nextColumns a A k=e k)
    (hRoom : j+1<A) :
    a (j+1)+carry a (j+1)+a j+carry a (A-(j+1))=
      e (j+1)+10*carry a (A-j)+10*carry a ((j+1)+1) := by
  have hj0 : 0<j+1 := Nat.zero_lt_succ j
  have hjE : j+1<E := by omega
  have hPrevious : j+1-1=j := Nat.add_sub_cancel j 1
  have hGrowth := growth_identity a A (j+1) ha hag hj0 hRoom
  rw [hPrevious,hae (j+1) hjE] at hGrowth
  have hColumn := column_equation a (j+1)
  omega

private theorem pair_room_a (A E k : Nat)
    (hEA : E=A+1) (hRoom : k+2<A) :
    k+1<A ∧ (k+1)+1<A ∧ k+2<E := by
  omega

private theorem select_ten (e back low : Nat) (hTen : e=10)
    (hCases : (e=1 ∧ back=0 ∧ low=0) ∨ (e=10 ∧ back=1 ∧ low=1)) :
    back=1 ∧ low=1 := by
  rcases hCases with hOne | hCase
  · omega
  · exact hCase.2

private theorem select_eight (e back low : Nat) (hEight : e=8)
    (hCases : (e=8 ∧ back=0 ∧ low=0) ∨ (e=17 ∧ back=1 ∧ low=1)) :
    back=0 ∧ low=0 := by
  rcases hCases with hCase | hSeventeen
  · exact hCase.2
  · omega

private theorem pair_supplies_next_frame
    (e u : Nat → Nat) (E L k : Nat)
    (hPair : MirroredPairProfile e u E L k) :
    MirroredNinePoint u L (k+1) ∧ MirroredNinePoint u L (k+2) ∧
    MirroredPairFrame e u E L (k+2) := by
  have hFirst : MirroredNinePoint u L (k+1) := hPair.1
  obtain ⟨hSecond,_hPreviousBound,_hBackBound,_hInnerBound,_hLowBound,
    _hGrowth,_hBalance,hValue,hLow,_hCases⟩ := hPair.2.2
  have hSecondPoint : MirroredNinePoint u L (k+2) := hSecond
  obtain ⟨_hU,_hT,_hR,_hQ,hUB,hTB,hRB,hUL,hTL,hRL⟩ := hSecond
  exact ⟨hFirst,hSecondPoint,hValue,hLow,hUL,hUB,hTL,hTB,hRL,hRB⟩

private theorem zero_previous_bound (e digit back : Nat)
    (hDigit : digit≤9) (hBack : back≤1)
    (hGrowth : e+10*0=digit+0+back) : e≤10 := by
  omega

private theorem next_e_small (e : Nat)
    (hSmall : e≤10) (hCover : e=8 ∨ e=17) : e=8 := by
  omega

