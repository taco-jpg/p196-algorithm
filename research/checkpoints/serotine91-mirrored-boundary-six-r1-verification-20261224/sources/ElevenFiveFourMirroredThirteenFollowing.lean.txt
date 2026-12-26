import P196.Foundations.LychrelDigitSums

/-! The SAME p13 successor at actual low011/back100. Five outgoing profiles
retain all reflected and low cuts. The incoming theorem retains five actual A/E
families, including the A9 carry mismatch and the exceptional earlier A11 arm.
A selected-exit application must derive its Q cover and retain the exit rows. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenFollowing
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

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

private theorem one_cut_lower (v b : Nat)
    (hb : b≤1) (hCut : 1=(v+b)/10) : 9≤v := by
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

private theorem incoming_a_after_one (a e alpha delta back lowNext : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hDelta : delta≤1)
    (hBack : back=(a+delta)/10) (hLow : lowNext=(a+alpha)/10)
    (hBalance : a+back+1=e+10*lowNext) :
    (e=1 →
      ((a=0 ∧ back=0 ∧ lowNext=0) ∨
       (a=9 ∧ back=1 ∧ delta=1 ∧ lowNext=1 ∧ alpha=1))) ∧
    (e=10 →
      ((a=9 ∧ back=0 ∧ delta=0 ∧ lowNext=0 ∧ alpha=0) ∨
       (a=18 ∧ back=1 ∧ lowNext=1))) := by
  have hCases :
      (a≤8 ∧ back=0 ∧ lowNext=0) ∨
      (a=9 ∧ back≤1 ∧ lowNext≤1) ∨
      (10≤a ∧ back=1 ∧ lowNext=1) := by
    by_cases hSmall : a≤8
    · have hBDiv : (a+delta)/10=0 := Nat.div_eq_of_lt (by omega)
      have hLDiv : (a+alpha)/10=0 := Nat.div_eq_of_lt (by omega)
      exact Or.inl ⟨hSmall,hBack.trans hBDiv,hLow.trans hLDiv⟩
    · by_cases hNine : a=9
      · exact Or.inr (Or.inl ⟨hNine,by omega,by omega⟩)
      · have hBDiv : (a+delta)/10=1 := by omega
        have hLDiv : (a+alpha)/10=1 := by omega
        exact Or.inr (Or.inr ⟨by omega,hBack.trans hBDiv,hLow.trans hLDiv⟩)
  constructor
  · intro hOne
    rcases hCases with ⟨_hSmall,hB0,hL0⟩ | ⟨hNine,hBB,hLB⟩ | ⟨hLarge,hB1,hL1⟩
    · exact Or.inl ⟨by omega,hB0,hL0⟩
    · have hB1 : back=1 := by omega
      have hL1 : lowNext=1 := by omega
      have hD1 : delta=1 := by omega
      have hA1 : alpha=1 := by omega
      exact Or.inr ⟨hNine,hB1,hD1,hL1,hA1⟩
    · omega
  · intro hTen
    rcases hCases with ⟨hSmall,hB0,hL0⟩ | ⟨hNine,hBB,hLB⟩ | ⟨_hLarge,hB1,hL1⟩
    · omega
    · have hB0 : back=0 := by omega
      have hL0 : lowNext=0 := by omega
      have hD0 : delta=0 := by omega
      have hA0 : alpha=0 := by omega
      exact Or.inl ⟨hNine,hB0,hD0,hL0,hA0⟩
    · exact Or.inr ⟨by omega,hB1,hL1⟩

private theorem five_rows_scalar (x y z q eta theta phi : Nat)
    (hLower : 9≤x) (hUpper : x≤11)
    (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)
    (_hXBack : 1=(x+eta)/10) (_hYBack : 0=(y+theta)/10)
    (_hZBack : 0=(z+phi)/10)
    (hY : y=x%10+(x+eta)%10)
    (hZ : z=(y+1)%10+(y+theta)%10)
    (hQ : q=(z+1)%10+(z+phi)%10)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    (x=9 ∧ y=9 ∧ z=9 ∧ q=9 ∧ eta=1 ∧ theta=0 ∧ phi=0) ∨
    (x=10 ∧ y=1 ∧ z=4 ∧ q=9 ∧ eta=1 ∧ theta=1 ∧ phi=0) ∨
    (x=10 ∧ y=1 ∧ z=4 ∧ q=10 ∧ eta=1 ∧ theta=1 ∧ phi=1) ∨
    (x=11 ∧ y=2 ∧ z=5 ∧ q=11 ∧ eta=0 ∧ theta=0 ∧ phi=0) ∨
    (x=11 ∧ y=2 ∧ z=6 ∧ q=14 ∧ eta=0 ∧ theta=1 ∧ phi=1) := by
  have hXs : x=9 ∨ x=10 ∨ x=11 := by omega
  have hEs : eta=0 ∨ eta=1 := by omega
  have hTs : theta=0 ∨ theta=1 := by omega
  have hPs : phi=0 ∨ phi=1 := by omega
  rcases hXs with hX | hX | hX <;>
    rcases hEs with hE | hE <;>
    rcases hTs with hT | hT <;>
    rcases hPs with hP | hP
  · have hYValue : y=18 := by simpa only [hX,hE] using hY
    have hZValue : z=17 := by simpa only [hYValue,hT] using hZ
    have hQValue : q=15 := by simpa only [hZValue,hP] using hQ
    have hOutside : ¬ (((15:Nat)=9) ∨ 15=10 ∨ 15=11 ∨ 15=14) := by decide
    exact False.elim (hOutside (by simpa only [hQValue] using hCover))
  · have hYValue : y=18 := by simpa only [hX,hE] using hY
    have hZValue : z=17 := by simpa only [hYValue,hT] using hZ
    have hQValue : q=16 := by simpa only [hZValue,hP] using hQ
    have hOutside : ¬ (((16:Nat)=9) ∨ 16=10 ∨ 16=11 ∨ 16=14) := by decide
    exact False.elim (hOutside (by simpa only [hQValue] using hCover))
  · have hYValue : y=18 := by simpa only [hX,hE] using hY
    have hZValue : z=18 := by simpa only [hYValue,hT] using hZ
    have hQValue : q=17 := by simpa only [hZValue,hP] using hQ
    have hOutside : ¬ (((17:Nat)=9) ∨ 17=10 ∨ 17=11 ∨ 17=14) := by decide
    exact False.elim (hOutside (by simpa only [hQValue] using hCover))
  · have hYValue : y=18 := by simpa only [hX,hE] using hY
    have hZValue : z=18 := by simpa only [hYValue,hT] using hZ
    have hQValue : q=18 := by simpa only [hZValue,hP] using hQ
    have hOutside : ¬ (((18:Nat)=9) ∨ 18=10 ∨ 18=11 ∨ 18=14) := by decide
    exact False.elim (hOutside (by simpa only [hQValue] using hCover))
  · have hYValue : y=9 := by simpa only [hX,hE] using hY
    have hZValue : z=9 := by simpa only [hYValue,hT] using hZ
    have hQValue : q=9 := by simpa only [hZValue,hP] using hQ
    exact Or.inl ⟨hX,hYValue,hZValue,hQValue,hE,hT,hP⟩
  · have hYValue : y=9 := by simpa only [hX,hE] using hY
    have hZValue : z=9 := by simpa only [hYValue,hT] using hZ
    have hQValue : q=0 := by simpa only [hZValue,hP] using hQ
    have hOutside : ¬ (((0:Nat)=9) ∨ 0=10 ∨ 0=11 ∨ 0=14) := by decide
    exact False.elim (hOutside (by simpa only [hQValue] using hCover))
  · have hYValue : y=9 := by simpa only [hX,hE] using hY
    have hZValue : z=0 := by simpa only [hYValue,hT] using hZ
    have hQValue : q=1 := by simpa only [hZValue,hP] using hQ
    have hOutside : ¬ (((1:Nat)=9) ∨ 1=10 ∨ 1=11 ∨ 1=14) := by decide
    exact False.elim (hOutside (by simpa only [hQValue] using hCover))
  · have hYValue : y=9 := by simpa only [hX,hE] using hY
    have hZValue : z=0 := by simpa only [hYValue,hT] using hZ
    have hQValue : q=2 := by simpa only [hZValue,hP] using hQ
    have hOutside : ¬ (((2:Nat)=9) ∨ 2=10 ∨ 2=11 ∨ 2=14) := by decide
    exact False.elim (hOutside (by simpa only [hQValue] using hCover))
  · have hYValue : y=0 := by simpa only [hX,hE] using hY
    have hZValue : z=1 := by simpa only [hYValue,hT] using hZ
    have hQValue : q=3 := by simpa only [hZValue,hP] using hQ
    have hOutside : ¬ (((3:Nat)=9) ∨ 3=10 ∨ 3=11 ∨ 3=14) := by decide
    exact False.elim (hOutside (by simpa only [hQValue] using hCover))
  · have hYValue : y=0 := by simpa only [hX,hE] using hY
    have hZValue : z=1 := by simpa only [hYValue,hT] using hZ
    have hQValue : q=4 := by simpa only [hZValue,hP] using hQ
    have hOutside : ¬ (((4:Nat)=9) ∨ 4=10 ∨ 4=11 ∨ 4=14) := by decide
    exact False.elim (hOutside (by simpa only [hQValue] using hCover))
  · have hYValue : y=0 := by simpa only [hX,hE] using hY
    have hZValue : z=2 := by simpa only [hYValue,hT] using hZ
    have hQValue : q=5 := by simpa only [hZValue,hP] using hQ
    have hOutside : ¬ (((5:Nat)=9) ∨ 5=10 ∨ 5=11 ∨ 5=14) := by decide
    exact False.elim (hOutside (by simpa only [hQValue] using hCover))
  · have hYValue : y=0 := by simpa only [hX,hE] using hY
    have hZValue : z=2 := by simpa only [hYValue,hT] using hZ
    have hQValue : q=6 := by simpa only [hZValue,hP] using hQ
    have hOutside : ¬ (((6:Nat)=9) ∨ 6=10 ∨ 6=11 ∨ 6=14) := by decide
    exact False.elim (hOutside (by simpa only [hQValue] using hCover))
  · have hYValue : y=1 := by simpa only [hX,hE] using hY
    have hZValue : z=3 := by simpa only [hYValue,hT] using hZ
    have hQValue : q=7 := by simpa only [hZValue,hP] using hQ
    have hOutside : ¬ (((7:Nat)=9) ∨ 7=10 ∨ 7=11 ∨ 7=14) := by decide
    exact False.elim (hOutside (by simpa only [hQValue] using hCover))
  · have hYValue : y=1 := by simpa only [hX,hE] using hY
    have hZValue : z=3 := by simpa only [hYValue,hT] using hZ
    have hQValue : q=8 := by simpa only [hZValue,hP] using hQ
    have hOutside : ¬ (((8:Nat)=9) ∨ 8=10 ∨ 8=11 ∨ 8=14) := by decide
    exact False.elim (hOutside (by simpa only [hQValue] using hCover))
  · have hYValue : y=1 := by simpa only [hX,hE] using hY
    have hZValue : z=4 := by simpa only [hYValue,hT] using hZ
    have hQValue : q=9 := by simpa only [hZValue,hP] using hQ
    exact Or.inr (Or.inl ⟨hX,hYValue,hZValue,hQValue,hE,hT,hP⟩)
  · have hYValue : y=1 := by simpa only [hX,hE] using hY
    have hZValue : z=4 := by simpa only [hYValue,hT] using hZ
    have hQValue : q=10 := by simpa only [hZValue,hP] using hQ
    exact Or.inr (Or.inr (Or.inl ⟨hX,hYValue,hZValue,hQValue,hE,hT,hP⟩))
  · have hYValue : y=2 := by simpa only [hX,hE] using hY
    have hZValue : z=5 := by simpa only [hYValue,hT] using hZ
    have hQValue : q=11 := by simpa only [hZValue,hP] using hQ
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hX,hYValue,hZValue,hQValue,hE,hT,hP⟩)))
  · have hYValue : y=2 := by simpa only [hX,hE] using hY
    have hZValue : z=5 := by simpa only [hYValue,hT] using hZ
    have hQValue : q=12 := by simpa only [hZValue,hP] using hQ
    have hOutside : ¬ (((12:Nat)=9) ∨ 12=10 ∨ 12=11 ∨ 12=14) := by decide
    exact False.elim (hOutside (by simpa only [hQValue] using hCover))
  · have hYValue : y=2 := by simpa only [hX,hE] using hY
    have hZValue : z=6 := by simpa only [hYValue,hT] using hZ
    have hQValue : q=13 := by simpa only [hZValue,hP] using hQ
    have hOutside : ¬ (((13:Nat)=9) ∨ 13=10 ∨ 13=11 ∨ 13=14) := by decide
    exact False.elim (hOutside (by simpa only [hQValue] using hCover))
  · have hYValue : y=2 := by simpa only [hX,hE] using hY
    have hZValue : z=6 := by simpa only [hYValue,hT] using hZ
    have hQValue : q=14 := by simpa only [hZValue,hP] using hQ
    exact Or.inr (Or.inr (Or.inr (Or.inr (⟨hX,hYValue,hZValue,hQValue,hE,hT,hP⟩))))
  · have hYValue : y=3 := by simpa only [hX,hE] using hY
    have hZValue : z=7 := by simpa only [hYValue,hT] using hZ
    have hQValue : q=15 := by simpa only [hZValue,hP] using hQ
    have hOutside : ¬ (((15:Nat)=9) ∨ 15=10 ∨ 15=11 ∨ 15=14) := by decide
    exact False.elim (hOutside (by simpa only [hQValue] using hCover))
  · have hYValue : y=3 := by simpa only [hX,hE] using hY
    have hZValue : z=7 := by simpa only [hYValue,hT] using hZ
    have hQValue : q=16 := by simpa only [hZValue,hP] using hQ
    have hOutside : ¬ (((16:Nat)=9) ∨ 16=10 ∨ 16=11 ∨ 16=14) := by decide
    exact False.elim (hOutside (by simpa only [hQValue] using hCover))
  · have hYValue : y=3 := by simpa only [hX,hE] using hY
    have hZValue : z=8 := by simpa only [hYValue,hT] using hZ
    have hQValue : q=17 := by simpa only [hZValue,hP] using hQ
    have hOutside : ¬ (((17:Nat)=9) ∨ 17=10 ∨ 17=11 ∨ 17=14) := by decide
    exact False.elim (hOutside (by simpa only [hQValue] using hCover))
  · have hYValue : y=3 := by simpa only [hX,hE] using hY
    have hZValue : z=8 := by simpa only [hYValue,hT] using hZ
    have hQValue : q=18 := by simpa only [hZValue,hP] using hQ
    have hOutside : ¬ (((18:Nat)=9) ∨ 18=10 ∨ 18=11 ∨ 18=14) := by decide
    exact False.elim (hOutside (by simpa only [hQValue] using hCover))

private theorem incoming_one_following (e epsilon back lowNext x : Nat)
    (he : e≤11) (hEpsilon : epsilon≤1)
    (hBack : back=(e+epsilon)/10) (hLow : lowNext=e/10)
    (hLower : 9≤x) (_hUpper : x≤11)
    (hX : x=e%10+1+back) :
    (e=8 ∧ back=0 ∧ lowNext=0 ∧ x=9) ∨
    (e=9 ∧ back=0 ∧ epsilon=0 ∧ lowNext=0 ∧ x=10) ∨
    (e=9 ∧ back=1 ∧ epsilon=1 ∧ lowNext=0 ∧ x=11) := by
  by_cases hSmall : e≤8
  · have hDiv : (e+epsilon)/10=0 := Nat.div_eq_of_lt (by omega)
    have hEDiv : e/10=0 := Nat.div_eq_of_lt (by omega)
    have hMod : e%10=e := Nat.mod_eq_of_lt (by omega)
    rw [hDiv] at hBack
    rw [hEDiv] at hLow
    rw [hMod] at hX
    exact Or.inl ⟨by omega,hBack,hLow,by omega⟩
  · by_cases hNine : e=9
    · have hEps : epsilon=0 ∨ epsilon=1 := by omega
      rcases hEps with hZero | hOne
      · subst e
        subst epsilon
        simp_all
      · subst e
        subst epsilon
        simp_all
    · have hDiv : (e+epsilon)/10=1 := by
        clear hX
        omega
      have hEDiv : e/10=1 := by
        clear hX
        omega
      have hRemainder := Nat.mod_add_div e 10
      rw [hEDiv] at hRemainder
      rw [hDiv] at hBack
      omega

private theorem incoming_ten_following (e epsilon back lowNext x : Nat)
    (he : e≤18) (hEpsilon : epsilon≤1)
    (hBack : back=(e+epsilon)/10) (hLow : lowNext=(e+1)/10)
    (hLower : 9≤x) (hX : x=(e+1)%10+back) :
    (e=8 ∧ back=0 ∧ lowNext=0 ∧ x=9) ∨
    (e=17 ∧ back=1 ∧ lowNext=1 ∧ x=9) ∨
    (e=18 ∧ back=1 ∧ lowNext=1 ∧ x=10) := by
  by_cases hSmall : e≤8
  · have hDiv : (e+epsilon)/10=0 := Nat.div_eq_of_lt (by omega)
    have hEDiv : (e+1)/10=0 := Nat.div_eq_of_lt (by omega)
    have hMod : (e+1)%10=e+1 := Nat.mod_eq_of_lt (by omega)
    rw [hDiv] at hBack
    rw [hEDiv] at hLow
    rw [hMod] at hX
    exact Or.inl ⟨by omega,hBack,hLow,by omega⟩
  · by_cases hNine : e=9
    · have hBackBound : back≤1 := by omega
      rw [hNine] at hX
      omega
    · have hDiv : (e+epsilon)/10=1 := by
        clear hX
        omega
      have hEDiv : (e+1)/10=1 := by
        clear hX
        omega
      have hRemainder := Nat.mod_add_div (e+1) 10
      rw [hEDiv] at hRemainder hLow
      rw [hDiv] at hBack
      have hCases : e=17 ∨ e=18 := by omega
      rcases hCases with hSeventeen | hEighteen
      · exact Or.inr (Or.inl ⟨hSeventeen,hBack,hLow,by omega⟩)
      · exact Or.inr (Or.inr ⟨hEighteen,hBack,hLow,by omega⟩)

private theorem one_profile_at_nine (e epsilon back lowNext x : Nat)
    (hProfile : (e=8 ∧ back=0 ∧ lowNext=0 ∧ x=9) ∨
    (e=9 ∧ back=0 ∧ epsilon=0 ∧ lowNext=0 ∧ x=10) ∨
    (e=9 ∧ back=1 ∧ epsilon=1 ∧ lowNext=0 ∧ x=11))
    (hX : x=9) : e=8 := by
  rcases hProfile with ⟨hE,_hB,_hL,_hU⟩ |
    ⟨_hE,_hB,_hP,_hL,hU⟩ | ⟨_hE,_hB,_hP,_hL,hU⟩
  · exact hE
  · omega
  · omega

private theorem one_profile_at_ten_eleven (e epsilon back lowNext x : Nat)
    (hProfile : (e=8 ∧ back=0 ∧ lowNext=0 ∧ x=9) ∨
    (e=9 ∧ back=0 ∧ epsilon=0 ∧ lowNext=0 ∧ x=10) ∨
    (e=9 ∧ back=1 ∧ epsilon=1 ∧ lowNext=0 ∧ x=11))
    (hX : x=10 ∨ x=11) : e=9 := by
  rcases hProfile with ⟨_hE,_hB,_hL,hU⟩ |
    ⟨hE,_hB,_hP,_hL,_hU⟩ | ⟨hE,_hB,_hP,_hL,_hU⟩
  · omega
  · exact hE
  · exact hE

private theorem incoming_a_nine (a alpha delta back lowNext : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hDelta : delta≤1)
    (hBack : back=(a+delta)/10) (hLow : lowNext=(a+alpha)/10)
    (hBalance : a+back=9+10*lowNext) :
    ((a=9 ∧ back=0 ∧ delta=0 ∧ lowNext=0 ∧ alpha=0) ∨
     (a=18 ∧ back=1 ∧ lowNext=1)) := by
  exact (incoming_a_after_one a 10 alpha delta back lowNext
    ha hAlpha hDelta hBack hLow (by omega)).2 rfl

private theorem incoming_a_eight_mismatch (a alpha delta back lowNext : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hDelta : delta≤1)
    (hBack : back=(a+delta)/10) (hLow : lowNext=(a+alpha)/10)
    (hBalance : a+back+9=8+10*lowNext) :
    a=9 ∧ back=0 ∧ delta=0 ∧ lowNext=1 ∧ alpha=1 := by
  have hBB : back≤1 := by omega
  have hLB : lowNext≤1 := by omega
  have hL1 : lowNext=1 := by omega
  have hSum : a+back=9 := by omega
  have hANine : a=9 := by
    by_cases hNine : a=9
    · exact hNine
    · have hSmall : a≤8 := by omega
      have hDiv : (a+delta)/10=0 := Nat.div_eq_of_lt (by omega)
      rw [hDiv] at hBack
      omega
  have hB0 : back=0 := by omega
  have hD0 : delta=0 := by omega
  have hA1 : alpha=1 := by omega
  exact ⟨hANine,hB0,hD0,hL1,hA1⟩

private theorem growth_balance_offset
    (a e out alpha previous reflected back lowNext c : Nat)
    (hColumn : out+10*lowNext=a+alpha)
    (hGrowth : e+10*reflected=out+previous+back)
    (hOffset : alpha+previous=10*reflected+c) :
    a+back+c=e+10*lowNext := by
  omega

private theorem incoming_growth_upper
    (e out previous reflected back : Nat)
    (hOut : out≤9) (hBack : back≤1)
    (hGrowth : e+10*reflected=out+previous+back)
    (hOffset : previous≤10*reflected+1) : e≤11 := by
  omega

private theorem cancel_growth_ten (u out back : Nat)
    (h : u+10=out+10+back) : u=out+back := by
  omega

private theorem cancel_balance_offset (a back c d lowNext : Nat)
    (h : a+back+c=c+d+10*lowNext) : a+back=d+10*lowNext := by
  omega

private theorem u_growth_upper (u out previous oldBack back : Nat)
    (hOut : out≤9) (hBack : back≤1)
    (hGrowth : u+10*oldBack=out+previous+back)
    (hPrevious : (previous=1 ∧ oldBack=0) ∨
      (previous=10 ∧ oldBack=1)) : u≤11 := by
  rcases hPrevious with ⟨hP,hB⟩ | ⟨hP,hB⟩ <;> omega
private theorem fixed_growth_offset (previous reflected : Nat)
    (h : (previous=0 ∧ reflected=0) ∨
      (previous=9 ∧ reflected=1) ∨ (previous=11 ∧ reflected=1)) :
    previous≤10*reflected+1 := by
  rcases h with ⟨hP,hB⟩ | ⟨hP,hB⟩ | ⟨hP,hB⟩ <;> omega

theorem physical_low_zero_one_one_back_one_zero_zero
    (u : Nat → Nat) (L i : Nat)
    (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hULow : carry u i=0) (hUBack : carry u (L-i)=1)
    (hTLow : carry (nextColumns u L) i=1)
    (hTBack : carry (nextColumns u L) (L-i)=0)
    (hRLow : carry (nextColumns (nextColumns u L) L) i=1)
    (hRBack : carry (nextColumns (nextColumns u L) L) (L-i)=0)
    (hLower : 9≤u i) (hUpper : u i≤11)
    (hCover : nextColumns (nextColumns (nextColumns u L) L) L i=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (u i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧ carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=0 ∧ carry u (i+1)=0 ∧ carry T (i+1)=1 ∧ carry R (i+1)=1) ∨
    (u i=10 ∧ T i=1 ∧ R i=4 ∧ Q i=9 ∧ carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧ carry R (L-(i+1))=0 ∧ carry u (i+1)=1 ∧ carry T (i+1)=0 ∧ carry R (i+1)=0) ∨
    (u i=10 ∧ T i=1 ∧ R i=4 ∧ Q i=10 ∧ carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧ carry R (L-(i+1))=1 ∧ carry u (i+1)=1 ∧ carry T (i+1)=0 ∧ carry R (i+1)=0) ∨
    (u i=11 ∧ T i=2 ∧ R i=5 ∧ Q i=11 ∧ carry u (L-(i+1))=0 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=0 ∧ carry u (i+1)=1 ∧ carry T (i+1)=0 ∧ carry R (i+1)=0) ∨
    (u i=11 ∧ T i=2 ∧ R i=6 ∧ Q i=14 ∧ carry u (L-(i+1))=0 ∧ carry T (L-(i+1))=1 ∧ carry R (L-(i+1))=1 ∧ carry u (i+1)=1 ∧ carry T (i+1)=0 ∧ carry R (i+1)=0) := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(i+1))
  let theta := carry T (L-(i+1))
  let phi := carry R (L-(i+1))
  have hTNG : carry T L=0 := hT0
  have hRNG : carry R L=0 := hR0
  have hTL : carry T i=1 := hTLow
  have hTB : carry T (L-i)=0 := hTBack
  have hRL : carry R i=1 := hRLow
  have hRB : carry R (L-i)=0 := hRBack
  have hQC : Q i=9 ∨ Q i=10 ∨ Q i=11 ∨ Q i=14 := hCover
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm
  have hEta : eta≤1 := carry_bounded u L hu.2.2.1
    (L-(i+1)) (Nat.sub_le _ _)
  have hTheta : theta≤1 := carry_bounded T L hTAdm.2.2.1
    (L-(i+1)) (Nat.sub_le _ _)
  have hPhi : phi≤1 := carry_bounded R L hRAdm.2.2.1
    (L-(i+1)) (Nat.sub_le _ _)
  have hUB := back_equation u L i hu hi
  have hTBq := back_equation T L i hTAdm hi
  have hRBq := back_equation R L i hRAdm hi
  rw [hUBack] at hUB
  rw [hTB] at hTBq
  rw [hRB] at hRBq
  change 1=(u i+eta)/10 at hUB
  change 0=(T i+theta)/10 at hTBq
  change 0=(R i+phi)/10 at hRBq
  have hind : L-1-i=L-(i+1) := by omega
  have hTF := folded_emission_no_overflow u L i hi hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L i hi hTAdm.2.2.2.1 hTNG
  have hQF := folded_emission_no_overflow R L i hi hRAdm.2.2.2.1 hRNG
  rw [hind] at hTF hRF hQF
  change T i=(u i+carry u i)%10+(u i+eta)%10 at hTF
  change R i=(T i+carry T i)%10+(T i+theta)%10 at hRF
  change Q i=(R i+carry R i)%10+(R i+phi)%10 at hQF
  rw [hULow,Nat.add_zero] at hTF
  rw [hTL] at hRF
  rw [hRL] at hQF
  have hProfile := five_rows_scalar (u i) (T i) (R i) (Q i)
    eta theta phi hLower hUpper hEta hTheta hPhi hUB hTBq hRBq hTF hRF hQF hQC
  rcases hProfile with
    ⟨hU,hT,hR,hQ,hE,hThetaAt,hP⟩ |
    ⟨hU,hT,hR,hQ,hE,hThetaAt,hP⟩ |
    ⟨hU,hT,hR,hQ,hE,hThetaAt,hP⟩ |
    ⟨hU,hT,hR,hQ,hE,hThetaAt,hP⟩ |
    ⟨hU,hT,hR,hQ,hE,hThetaAt,hP⟩
  · have hUN : carry u (i+1)=0 := by
      change (u i+carry u i)/10=0
      rw [hU,hULow]
    have hTN : carry T (i+1)=1 := by
      change (T i+carry T i)/10=1
      rw [hT,hTL]
    have hRN : carry R (i+1)=1 := by
      change (R i+carry R i)/10=1
      rw [hR,hRL]
    exact Or.inl ⟨hU,hT,hR,hQ,hE,hThetaAt,hP,hUN,hTN,hRN⟩
  · have hUN : carry u (i+1)=1 := by
      change (u i+carry u i)/10=1
      rw [hU,hULow]
    have hTN : carry T (i+1)=0 := by
      change (T i+carry T i)/10=0
      rw [hT,hTL]
    have hRN : carry R (i+1)=0 := by
      change (R i+carry R i)/10=0
      rw [hR,hRL]
    exact Or.inr (Or.inl ⟨hU,hT,hR,hQ,hE,hThetaAt,hP,hUN,hTN,hRN⟩)
  · have hUN : carry u (i+1)=1 := by
      change (u i+carry u i)/10=1
      rw [hU,hULow]
    have hTN : carry T (i+1)=0 := by
      change (T i+carry T i)/10=0
      rw [hT,hTL]
    have hRN : carry R (i+1)=0 := by
      change (R i+carry R i)/10=0
      rw [hR,hRL]
    exact Or.inr (Or.inr (Or.inl ⟨hU,hT,hR,hQ,hE,hThetaAt,hP,hUN,hTN,hRN⟩))
  · have hUN : carry u (i+1)=1 := by
      change (u i+carry u i)/10=1
      rw [hU,hULow]
    have hTN : carry T (i+1)=0 := by
      change (T i+carry T i)/10=0
      rw [hT,hTL]
    have hRN : carry R (i+1)=0 := by
      change (R i+carry R i)/10=0
      rw [hR,hRL]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hU,hT,hR,hQ,hE,hThetaAt,hP,hUN,hTN,hRN⟩)))
  · have hUN : carry u (i+1)=1 := by
      change (u i+carry u i)/10=1
      rw [hU,hULow]
    have hTN : carry T (i+1)=0 := by
      change (T i+carry T i)/10=0
      rw [hT,hTL]
    have hRN : carry R (i+1)=0 := by
      change (R i+carry R i)/10=0
      rw [hR,hRL]
    exact Or.inr (Or.inr (Or.inr (Or.inr (⟨hU,hT,hR,hQ,hE,hThetaAt,hP,hUN,hTN,hRN⟩))))

theorem physical_mirrored_thirteen_following
    (a e u : Nat → Nat) (A E L r : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ v, v<E → nextColumns a A v=e v)
    (heu : ∀ v, v<L → nextColumns e E v=u v)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hRoom : r+1<A)
    (hUL : carry u (r+1)=0) (hUB : carry u (L-(r+1))=1)
    (hTL : carry (nextColumns u L) (r+1)=1)
    (hTB : carry (nextColumns u L) (L-(r+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (r+1)=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(r+1))=0)
    (hCover : nextColumns (nextColumns (nextColumns u L) L) L (r+1)=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L (r+1)=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L (r+1)=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L (r+1)=14)
    (hIncoming :
      (e r=1 ∧ carry e (E-r)=0 ∧ carry e (r+1)=0 ∧
      a r=0 ∧ carry a (A-r)=0 ∧ carry a (r+1)=0) ∨
    (e r=1 ∧ carry e (E-r)=0 ∧ carry e (r+1)=0 ∧
      a r=9 ∧ carry a (A-r)=1 ∧ carry a (A-(r+1))=1 ∧ carry a (r+1)=1) ∨
    (e r=10 ∧ carry e (E-r)=1 ∧ carry e (r+1)=1 ∧
      a r=9 ∧ carry a (A-r)=0 ∧ carry a (A-(r+1))=0 ∧ carry a (r+1)=0) ∨
    (e r=10 ∧ carry e (E-r)=1 ∧ carry e (r+1)=1 ∧
      a r=18 ∧ carry a (A-r)=1 ∧ carry a (r+1)=1) ∨
    (e r=1 ∧ carry e (E-r)=0 ∧ carry e (r+1)=0 ∧
      a r=11 ∧ carry a (A-r)=1 ∧ carry a (r+1)=1)) :
    let s := r+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    let b := carry a (A-s)
    let c := carry a (A-(s+1))
    let ell := carry a (s+1)
    9≤u s ∧ u s≤11 ∧
    ((u s=9 ∧ T s=9 ∧ R s=9 ∧ Q s=9 ∧ carry u (L-(s+1))=1 ∧ carry T (L-(s+1))=0 ∧ carry R (L-(s+1))=0 ∧ carry u (s+1)=0 ∧ carry T (s+1)=1 ∧ carry R (s+1)=1) ∨
    (u s=10 ∧ T s=1 ∧ R s=4 ∧ Q s=9 ∧ carry u (L-(s+1))=1 ∧ carry T (L-(s+1))=1 ∧ carry R (L-(s+1))=0 ∧ carry u (s+1)=1 ∧ carry T (s+1)=0 ∧ carry R (s+1)=0) ∨
    (u s=10 ∧ T s=1 ∧ R s=4 ∧ Q s=10 ∧ carry u (L-(s+1))=1 ∧ carry T (L-(s+1))=1 ∧ carry R (L-(s+1))=1 ∧ carry u (s+1)=1 ∧ carry T (s+1)=0 ∧ carry R (s+1)=0) ∨
    (u s=11 ∧ T s=2 ∧ R s=5 ∧ Q s=11 ∧ carry u (L-(s+1))=0 ∧ carry T (L-(s+1))=0 ∧ carry R (L-(s+1))=0 ∧ carry u (s+1)=1 ∧ carry T (s+1)=0 ∧ carry R (s+1)=0) ∨
    (u s=11 ∧ T s=2 ∧ R s=6 ∧ Q s=14 ∧ carry u (L-(s+1))=0 ∧ carry T (L-(s+1))=1 ∧ carry R (L-(s+1))=1 ∧ carry u (s+1)=1 ∧ carry T (s+1)=0 ∧ carry R (s+1)=0)) ∧
    (((e r=1 ∧ carry e (E-r)=0 ∧ carry e s=0 ∧
      a r=0 ∧ carry a (A-r)=0 ∧ carry a s=0) ∧
      ((e s=8 ∧ carry e (E-s)=0 ∧ carry e (s+1)=0 ∧ u s=9) ∨
    (e s=9 ∧ carry e (E-s)=0 ∧ carry e (E-(s+1))=0 ∧ carry e (s+1)=0 ∧ u s=10) ∨
    (e s=9 ∧ carry e (E-s)=1 ∧ carry e (E-(s+1))=1 ∧ carry e (s+1)=0 ∧ u s=11)) ∧
      (u s=9 → a s=8+9*b ∧ ell=b) ∧
      ((u s=10 ∨ u s=11) →
        ((a s=9 ∧ b=0 ∧ c=0 ∧ ell=0) ∨
         (a s=18 ∧ b=1 ∧ ell=1)))) ∨
    ((e r=1 ∧ carry e (E-r)=0 ∧ carry e s=0 ∧
      a r=9 ∧ carry a (A-r)=1 ∧ carry a (A-s)=1 ∧ carry a s=1) ∧
      ((e s=8 ∧ carry e (E-s)=0 ∧ carry e (s+1)=0 ∧ u s=9) ∨
    (e s=9 ∧ carry e (E-s)=0 ∧ carry e (E-(s+1))=0 ∧ carry e (s+1)=0 ∧ u s=10) ∨
    (e s=9 ∧ carry e (E-s)=1 ∧ carry e (E-(s+1))=1 ∧ carry e (s+1)=0 ∧ u s=11)) ∧
      (u s=9 → a s=17 ∧ ell=1) ∧
      ((u s=10 ∨ u s=11) → a s=18 ∧ ell=1)) ∨
    ((e r=10 ∧ carry e (E-r)=1 ∧ carry e s=1 ∧
      a r=9 ∧ carry a (A-r)=0 ∧ carry a (A-s)=0 ∧ carry a s=0) ∧
      ((u s=9 ∧ e s=17 ∧ carry e (E-s)=1 ∧ carry e (s+1)=1 ∧
          a s=8 ∧ b=0 ∧ ell=0) ∨
       (u s=10 ∧ e s=18 ∧ carry e (E-s)=1 ∧ carry e (s+1)=1 ∧
          a s=9 ∧ b=0 ∧ c=0 ∧ ell=0))) ∨
    ((e r=10 ∧ carry e (E-r)=1 ∧ carry e s=1 ∧
      a r=18 ∧ carry a (A-r)=1 ∧ carry a s=1) ∧
      ((u s=9 ∧ e s=8 ∧ carry e (E-s)=0 ∧ carry e (s+1)=0 ∧
          a s=9 ∧ b=0 ∧ c=0 ∧ ell=1) ∨
       (u s=9 ∧ e s=17 ∧ carry e (E-s)=1 ∧ carry e (s+1)=1 ∧
          a s=8+9*b ∧ ell=b) ∨
       (u s=10 ∧ e s=18 ∧ carry e (E-s)=1 ∧ carry e (s+1)=1 ∧
          a s=18 ∧ b=1 ∧ ell=1))) ∨
    ((e r=1 ∧ carry e (E-r)=0 ∧ carry e s=0 ∧
      a r=11 ∧ carry a (A-r)=1 ∧ carry a s=1) ∧
      ((e s=8 ∧ carry e (E-s)=0 ∧ carry e (s+1)=0 ∧ u s=9) ∨
    (e s=9 ∧ carry e (E-s)=0 ∧ carry e (E-(s+1))=0 ∧ carry e (s+1)=0 ∧ u s=10) ∨
    (e s=9 ∧ carry e (E-s)=1 ∧ carry e (E-(s+1))=1 ∧ carry e (s+1)=0 ∧ u s=11)) ∧
      (u s=9 → a s=6+9*b ∧ ell=b) ∧
      ((u s=10 ∨ u s=11) → a s=7+9*b ∧ ell=b))) := by
  let s := r+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let b := carry a (A-s)
  let c := carry a (A-(s+1))
  let ell := carry a (s+1)
  have hs0 : 0<s := Nat.zero_lt_succ r
  have hsA : s<A := hRoom
  have hsE : s<E := by omega
  have hsL : s<L := by omega
  have hPrevious : s-1=r := Nat.add_sub_cancel r 1
  have hInput : (e r=1 ∧ carry e (E-r)=0 ∧ carry e s=0 ∧
      a r=0 ∧ carry a (A-r)=0 ∧ carry a s=0) ∨
    (e r=1 ∧ carry e (E-r)=0 ∧ carry e s=0 ∧
      a r=9 ∧ carry a (A-r)=1 ∧ carry a (A-s)=1 ∧ carry a s=1) ∨
    (e r=10 ∧ carry e (E-r)=1 ∧ carry e s=1 ∧
      a r=9 ∧ carry a (A-r)=0 ∧ carry a (A-s)=0 ∧ carry a s=0) ∨
    (e r=10 ∧ carry e (E-r)=1 ∧ carry e s=1 ∧
      a r=18 ∧ carry a (A-r)=1 ∧ carry a s=1) ∨
    (e r=1 ∧ carry e (E-r)=0 ∧ carry e s=0 ∧
      a r=11 ∧ carry a (A-r)=1 ∧ carry a s=1) := hIncoming
  have hAS := growth_identity a A s ha hag hs0 hsA
  rw [hae s hsE,hPrevious] at hAS
  have hES := growth_identity e E s he heg hs0 hsE
  rw [heu s hsL,hPrevious] at hES
  have hACol := column_equation a s
  have hAOut := output_bounded a s
  have hEOut := output_bounded e s
  have hABound : a s≤18 := ha.2.2.1 s hsA
  have hEBound : e s≤18 := he.2.2.1 s hsE
  have hALBound : carry a s≤1 := carry_bounded a A ha.2.2.1 s (by omega)
  have hBBound : b≤1 := carry_bounded a A ha.2.2.1 (A-s) (Nat.sub_le _ _)
  have hCBound : c≤1 := carry_bounded a A ha.2.2.1 (A-(s+1)) (Nat.sub_le _ _)
  have hEBackBound : carry e (E-s)≤1 :=
    carry_bounded e E he.2.2.1 (E-s) (Nat.sub_le _ _)
  have hENextBound : carry e (E-(s+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(s+1)) (Nat.sub_le _ _)
  have hANext := back_equation a A s ha hsA
  change b=(a s+c)/10 at hANext
  have hALNext : ell=(a s+carry a s)/10 := rfl
  have hENext := back_equation e E s he hsE
  have hEtaBound : carry u (L-(s+1))≤1 :=
    carry_bounded u L hu.2.2.1 (L-(s+1)) (Nat.sub_le _ _)
  have hUBack := back_equation u L s hu hsL
  rw [hUB] at hUBack
  have hLower : 9≤u s := one_cut_lower (u s) (carry u (L-(s+1)))
    hEtaBound hUBack
  have hOldE : (e r=1 ∧ carry e (E-r)=0) ∨
      (e r=10 ∧ carry e (E-r)=1) := by
    rcases hInput with hF | hF | hF | hF | hF
    · exact Or.inl ⟨hF.1,hF.2.1⟩
    · exact Or.inl ⟨hF.1,hF.2.1⟩
    · exact Or.inr ⟨hF.1,hF.2.1⟩
    · exact Or.inr ⟨hF.1,hF.2.1⟩
    · exact Or.inl ⟨hF.1,hF.2.1⟩
  have hUpper : u s≤11 := u_growth_upper (u s) (output e s) (e r)
    (carry e (E-r)) (carry e (E-s)) hEOut hEBackBound hES hOldE
  have hRows := physical_low_zero_one_one_back_one_zero_zero u L s hu hsL
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hLower hUpper hCover
  have hEEquation := hES
  change u s+10*carry e (E-r)=
    (e s+carry e s)%10+e r+carry e (E-s) at hEEquation
  refine ⟨hLower,hUpper,hRows,?_⟩
  rcases hInput with hFamily | hFamily | hFamily | hFamily | hFamily
  · have hKeep := hFamily
    rcases hFamily with ⟨hER,hEBR,hELS,hAR,hABR,hALS⟩
    have hOffset : carry a s+a r=10*carry a (A-r)+0 := by
      rw [hALS,hAR,hABR]
    have hBalanceRaw := growth_balance_offset (a s) (e s) (output a s)
      (carry a s) (a r) (carry a (A-r)) b ell 0 hACol hAS hOffset
    have hBalance : a s+b=e s+10*ell := by
      simpa only [Nat.add_zero] using hBalanceRaw
    have hEUpper : e s≤11 := incoming_growth_upper (e s) (output a s)
      (a r) (carry a (A-r)) b hAOut hBBound hAS
      (fixed_growth_offset (a r) (carry a (A-r)) (Or.inl ⟨hAR,hABR⟩))
    have hUEquation : u s=(e s)%10+1+carry e (E-s) := by
      simpa only [hER,hEBR,hELS,Nat.mul_zero,Nat.add_zero] using hEEquation
    have hELow : carry e (s+1)=(e s)/10 := by
      change (e s+carry e s)/10=(e s)/10
      rw [hELS,Nat.add_zero]
    have hEProfile := incoming_one_following (e s) (carry e (E-(s+1)))
      (carry e (E-s)) (carry e (s+1)) (u s) hEUpper hENextBound
      hENext hELow hLower hUpper hUEquation
    have hAtNine : u s=9 → a s=8+9*b ∧ ell=b := by
      intro hX
      have hE8 := one_profile_at_nine (e s) (carry e (E-(s+1))) (carry e (E-s)) (carry e (s+1)) (u s) hEProfile hX
      have hB8 : a s+b=8+10*ell := by simpa only [hE8] using hBalance
      exact incoming_a_base (a s) (carry a s) c b ell 8 hABound hALBound hCBound
        (by decide) (by decide) hANext hALNext hB8
    have hAtLarge : (u s=10 ∨ u s=11) →
        ((a s=9 ∧ b=0 ∧ c=0 ∧ ell=0) ∨ (a s=18 ∧ b=1 ∧ ell=1)) := by
      intro hX
      have hE9 := one_profile_at_ten_eleven (e s) (carry e (E-(s+1))) (carry e (E-s)) (carry e (s+1)) (u s) hEProfile hX
      have hB9 : a s+b=9+10*ell := by simpa only [hE9] using hBalance
      have hCase := incoming_a_nine (a s) (carry a s) c b ell
        hABound hALBound hCBound hANext hALNext hB9
      rcases hCase with ⟨hA,hB,hC,hL,_hAlpha⟩ | ⟨hA,hB,hL⟩
      · exact Or.inl ⟨hA,hB,hC,hL⟩
      · exact Or.inr ⟨hA,hB,hL⟩
    exact Or.inl ⟨hKeep,hEProfile,hAtNine,hAtLarge⟩
  · have hKeep := hFamily
    rcases hFamily with ⟨hER,hEBR,hELS,hAR,hABR,hBFixed,hALS⟩
    have hOffset : carry a s+a r=10*carry a (A-r)+0 := by
      rw [hALS,hAR,hABR]
    have hBalanceRaw := growth_balance_offset (a s) (e s) (output a s)
      (carry a s) (a r) (carry a (A-r)) b ell 0 hACol hAS hOffset
    have hBalance : a s+b=e s+10*ell := by
      simpa only [Nat.add_zero] using hBalanceRaw
    have hEUpper : e s≤11 := incoming_growth_upper (e s) (output a s)
      (a r) (carry a (A-r)) b hAOut hBBound hAS
      (fixed_growth_offset (a r) (carry a (A-r)) (Or.inr (Or.inl ⟨hAR,hABR⟩)))
    have hUEquation : u s=(e s)%10+1+carry e (E-s) := by
      simpa only [hER,hEBR,hELS,Nat.mul_zero,Nat.add_zero] using hEEquation
    have hELow : carry e (s+1)=(e s)/10 := by
      change (e s+carry e s)/10=(e s)/10
      rw [hELS,Nat.add_zero]
    have hEProfile := incoming_one_following (e s) (carry e (E-(s+1)))
      (carry e (E-s)) (carry e (s+1)) (u s) hEUpper hENextBound
      hENext hELow hLower hUpper hUEquation
    have hBOne : b=1 := hBFixed
    have hAtNine : u s=9 → a s=17 ∧ ell=1 := by
      intro hX
      have hE8 := one_profile_at_nine (e s) (carry e (E-(s+1))) (carry e (E-s)) (carry e (s+1)) (u s) hEProfile hX
      have hB8 : a s+b=8+10*ell := by simpa only [hE8] using hBalance
      obtain ⟨hA,hL⟩ := incoming_a_base (a s) (carry a s) c b ell 8 hABound hALBound hCBound
        (by decide) (by decide) hANext hALNext hB8
      exact ⟨by simpa only [hBOne] using hA,hL.trans hBOne⟩
    have hAtLarge : (u s=10 ∨ u s=11) → a s=18 ∧ ell=1 := by
      intro hX
      have hE9 := one_profile_at_ten_eleven (e s) (carry e (E-(s+1))) (carry e (E-s)) (carry e (s+1)) (u s) hEProfile hX
      have hB9 : a s+b=9+10*ell := by simpa only [hE9] using hBalance
      have hCase := incoming_a_nine (a s) (carry a s) c b ell
        hABound hALBound hCBound hANext hALNext hB9
      rcases hCase with ⟨_hA,hB,_hC,_hL,_hAlpha⟩ | ⟨hA,_hB,hL⟩
      · have hBad : (0:Nat)=1 := hB.symm.trans hBOne
        cases hBad
      · exact ⟨hA,hL⟩
    exact Or.inr (Or.inl ⟨hKeep,hEProfile,hAtNine,hAtLarge⟩)
  · have hKeep := hFamily
    rcases hFamily with ⟨hER,hEBR,hELS,hAR,hABR,hBFixed,hALS⟩
    have hOffset : carry a s+a r=10*carry a (A-r)+9 := by
      rw [hALS,hAR,hABR]
    have hBalanceRaw := growth_balance_offset (a s) (e s) (output a s)
      (carry a s) (a r) (carry a (A-r)) b ell 9 hACol hAS hOffset
    have hBalance : a s+b+9=e s+10*ell := hBalanceRaw
    have hTen : u s+10=(e s+1)%10+10+carry e (E-s) := by
      simpa only [hER,hEBR,hELS,Nat.mul_one] using hEEquation
    have hUEquation := cancel_growth_ten (u s) ((e s+1)%10)
      (carry e (E-s)) hTen
    have hELow : carry e (s+1)=(e s+1)/10 := by
      change (e s+carry e s)/10=(e s+1)/10
      rw [hELS]
    have hEProfile := incoming_ten_following (e s) (carry e (E-(s+1)))
      (carry e (E-s)) (carry e (s+1)) (u s) hEBound hENextBound
      hENext hELow hLower hUEquation
    have hBZero : b=0 := hBFixed
    have hNew : ((u s=9 ∧ e s=17 ∧ carry e (E-s)=1 ∧ carry e (s+1)=1 ∧
          a s=8 ∧ b=0 ∧ ell=0) ∨
       (u s=10 ∧ e s=18 ∧ carry e (E-s)=1 ∧ carry e (s+1)=1 ∧
          a s=9 ∧ b=0 ∧ c=0 ∧ ell=0)) := by
      rcases hEProfile with ⟨hE,hEB,hEL,hU⟩ |
        ⟨hE,hEB,hEL,hU⟩ | ⟨hE,hEB,hEL,hU⟩
      · have hMismatch := incoming_a_eight_mismatch (a s) (carry a s) c b ell
          hABound hALBound hCBound hANext hALNext
          (by simpa only [hE] using hBalance)
        have hAlphaOne : carry a s=1 := hMismatch.2.2.2.2
        have hBad : (0:Nat)=1 := hALS.symm.trans hAlphaOne
        cases hBad
      · have hB8 : a s+b=8+10*ell := cancel_balance_offset (a s) b 9 8 ell
          (by simpa only [hE] using hBalance)
        obtain ⟨hA,hL⟩ := incoming_a_base (a s) (carry a s) c b ell 8 hABound hALBound hCBound
          (by decide) (by decide) hANext hALNext hB8
        have hAEight : a s=8 := by simpa only [hBZero] using hA
        exact Or.inl ⟨hU,hE,hEB,hEL,hAEight,hBZero,hL.trans hBZero⟩
      · have hB9 : a s+b=9+10*ell := cancel_balance_offset (a s) b 9 9 ell
          (by simpa only [hE] using hBalance)
        have hCase := incoming_a_nine (a s) (carry a s) c b ell
          hABound hALBound hCBound hANext hALNext hB9
        rcases hCase with ⟨hA,hB,hC,hL,_hAlpha⟩ | ⟨_hA,hB,_hL⟩
        · exact Or.inr ⟨hU,hE,hEB,hEL,hA,hB,hC,hL⟩
        · have hBad : (1:Nat)=0 := hB.symm.trans hBZero
          cases hBad
    exact Or.inr (Or.inr (Or.inl ⟨hKeep,hNew⟩))
  · have hKeep := hFamily
    rcases hFamily with ⟨hER,hEBR,hELS,hAR,hABR,hALS⟩
    have hOffset : carry a s+a r=10*carry a (A-r)+9 := by
      rw [hALS,hAR,hABR]
    have hBalanceRaw := growth_balance_offset (a s) (e s) (output a s)
      (carry a s) (a r) (carry a (A-r)) b ell 9 hACol hAS hOffset
    have hBalance : a s+b+9=e s+10*ell := hBalanceRaw
    have hTen : u s+10=(e s+1)%10+10+carry e (E-s) := by
      simpa only [hER,hEBR,hELS,Nat.mul_one] using hEEquation
    have hUEquation := cancel_growth_ten (u s) ((e s+1)%10)
      (carry e (E-s)) hTen
    have hELow : carry e (s+1)=(e s+1)/10 := by
      change (e s+carry e s)/10=(e s+1)/10
      rw [hELS]
    have hEProfile := incoming_ten_following (e s) (carry e (E-(s+1)))
      (carry e (E-s)) (carry e (s+1)) (u s) hEBound hENextBound
      hENext hELow hLower hUEquation
    have hNew : ((u s=9 ∧ e s=8 ∧ carry e (E-s)=0 ∧ carry e (s+1)=0 ∧
          a s=9 ∧ b=0 ∧ c=0 ∧ ell=1) ∨
       (u s=9 ∧ e s=17 ∧ carry e (E-s)=1 ∧ carry e (s+1)=1 ∧
          a s=8+9*b ∧ ell=b) ∨
       (u s=10 ∧ e s=18 ∧ carry e (E-s)=1 ∧ carry e (s+1)=1 ∧
          a s=18 ∧ b=1 ∧ ell=1)) := by
      rcases hEProfile with ⟨hE,hEB,hEL,hU⟩ |
        ⟨hE,hEB,hEL,hU⟩ | ⟨hE,hEB,hEL,hU⟩
      · obtain ⟨hA,hB,hC,hL,_hAlpha⟩ := incoming_a_eight_mismatch (a s) (carry a s) c b ell
          hABound hALBound hCBound hANext hALNext
          (by simpa only [hE] using hBalance)
        exact Or.inl ⟨hU,hE,hEB,hEL,hA,hB,hC,hL⟩
      · have hB8 : a s+b=8+10*ell := cancel_balance_offset (a s) b 9 8 ell
          (by simpa only [hE] using hBalance)
        obtain ⟨hA,hL⟩ := incoming_a_base (a s) (carry a s) c b ell 8 hABound hALBound hCBound
          (by decide) (by decide) hANext hALNext hB8
        exact Or.inr (Or.inl ⟨hU,hE,hEB,hEL,hA,hL⟩)
      · have hB9 : a s+b=9+10*ell := cancel_balance_offset (a s) b 9 9 ell
          (by simpa only [hE] using hBalance)
        have hCase := incoming_a_nine (a s) (carry a s) c b ell
          hABound hALBound hCBound hANext hALNext hB9
        rcases hCase with ⟨_hA,_hB,_hC,_hL,hAlpha⟩ | ⟨hA,hB,hL⟩
        · have hBad : (1:Nat)=0 := hALS.symm.trans hAlpha
          cases hBad
        · exact Or.inr (Or.inr ⟨hU,hE,hEB,hEL,hA,hB,hL⟩)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hKeep,hNew⟩)))
  · have hKeep := hFamily
    rcases hFamily with ⟨hER,hEBR,hELS,hAR,hABR,hALS⟩
    have hOffset : carry a s+a r=10*carry a (A-r)+2 := by
      rw [hALS,hAR,hABR]
    have hBalanceRaw := growth_balance_offset (a s) (e s) (output a s)
      (carry a s) (a r) (carry a (A-r)) b ell 2 hACol hAS hOffset
    have hBalance : a s+b+2=e s+10*ell := hBalanceRaw
    have hEUpper : e s≤11 := incoming_growth_upper (e s) (output a s)
      (a r) (carry a (A-r)) b hAOut hBBound hAS
      (fixed_growth_offset (a r) (carry a (A-r)) (Or.inr (Or.inr ⟨hAR,hABR⟩)))
    have hUEquation : u s=(e s)%10+1+carry e (E-s) := by
      simpa only [hER,hEBR,hELS,Nat.mul_zero,Nat.add_zero] using hEEquation
    have hELow : carry e (s+1)=(e s)/10 := by
      change (e s+carry e s)/10=(e s)/10
      rw [hELS,Nat.add_zero]
    have hEProfile := incoming_one_following (e s) (carry e (E-(s+1)))
      (carry e (E-s)) (carry e (s+1)) (u s) hEUpper hENextBound
      hENext hELow hLower hUpper hUEquation
    have hAtNine : u s=9 → a s=6+9*b ∧ ell=b := by
      intro hX
      have hE8 := one_profile_at_nine (e s) (carry e (E-(s+1))) (carry e (E-s)) (carry e (s+1)) (u s) hEProfile hX
      have hB6 : a s+b=6+10*ell := cancel_balance_offset (a s) b 2 6 ell
        (by simpa only [hE8] using hBalance)
      exact incoming_a_base (a s) (carry a s) c b ell 6 hABound hALBound hCBound
        (by decide) (by decide) hANext hALNext hB6
    have hAtLarge : (u s=10 ∨ u s=11) → a s=7+9*b ∧ ell=b := by
      intro hX
      have hE9 := one_profile_at_ten_eleven (e s) (carry e (E-(s+1))) (carry e (E-s)) (carry e (s+1)) (u s) hEProfile hX
      have hB7 : a s+b=7+10*ell := cancel_balance_offset (a s) b 2 7 ell
        (by simpa only [hE9] using hBalance)
      exact incoming_a_base (a s) (carry a s) c b ell 7 hABound hALBound hCBound
        (by decide) (by decide) hANext hALNext hB7
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hKeep,hEProfile,hAtNine,hAtLarge⟩)))

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenFollowing.physical_low_zero_one_one_back_one_zero_zero
#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenFollowing.physical_mirrored_thirteen_following

end P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenFollowing
