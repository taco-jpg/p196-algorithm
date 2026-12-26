import P196.Foundations.LychrelDigitSums

namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineIncomingModes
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

private theorem zero_base_cases (a alpha inner back low : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hInner : inner≤1)
    (hBack : back=(a+inner)/10) (hLow : low=(a+alpha)/10)
    (hBalance : a+back=10*low) :
    (a=0 ∧ back=0 ∧ low=0) ∨
    (a=9 ∧ back=1 ∧ low=1 ∧ alpha=1 ∧ inner=1) := by
  by_cases hSmall : a≤8
  · have hB : (a+inner)/10=0 := Nat.div_eq_of_lt (by omega)
    have hL : (a+alpha)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hB] at hBack
    rw [hL] at hLow
    exact Or.inl ⟨by omega,hBack,hLow⟩
  · by_cases hNine : a=9
    · have hBBound : back≤1 := by omega
      have hLBound : low≤1 := by omega
      have hBOne : back=1 := by omega
      have hLOne : low=1 := by omega
      exact Or.inr ⟨hNine,hBOne,hLOne,by omega,by omega⟩
    · have hB : (a+inner)/10=1 := by
        clear hBalance
        omega
      have hL : (a+alpha)/10=1 := by
        clear hBalance
        omega
      rw [hB] at hBack
      rw [hL] at hLow
      omega

private theorem nine_base_cases (a alpha inner back low : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hInner : inner≤1)
    (hBack : back=(a+inner)/10) (hLow : low=(a+alpha)/10)
    (hBalance : a+back=9+10*low) :
    (a=9 ∧ back=0 ∧ low=0 ∧ alpha=0 ∧ inner=0) ∨
    (a=18 ∧ back=1 ∧ low=1) := by
  by_cases hSmall : a≤8
  · have hB : (a+inner)/10=0 := Nat.div_eq_of_lt (by omega)
    have hL : (a+alpha)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hB] at hBack
    rw [hL] at hLow
    omega
  · by_cases hNine : a=9
    · have hBBound : back≤1 := by omega
      have hLBound : low≤1 := by omega
      have hBZero : back=0 := by omega
      have hLZero : low=0 := by omega
      exact Or.inl ⟨hNine,hBZero,hLZero,by omega,by omega⟩
    · have hB : (a+inner)/10=1 := by
        clear hBalance
        omega
      have hL : (a+alpha)/10=1 := by
        clear hBalance
        omega
      rw [hB] at hBack
      rw [hL] at hLow
      exact Or.inr ⟨by omega,hBack,hLow⟩

private theorem ten_base_low_zero (a inner back low : Nat)
    (ha : a≤18) (hInner : inner≤1)
    (hBack : back=(a+inner)/10) (hLow : low=a/10)
    (hBalance : a+back=10+10*low) :
    a=9 ∧ back=1 ∧ low=0 ∧ inner=1 := by
  by_cases hSmall : a≤8
  · have hB : (a+inner)/10=0 := Nat.div_eq_of_lt (by omega)
    have hL : a/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hB] at hBack
    rw [hL] at hLow
    omega
  · by_cases hNine : a=9
    · have hLZero : low=0 := by rw [hNine] at hLow; exact hLow
      have hBOne : back=1 := by omega
      exact ⟨hNine,hBOne,hLZero,by omega⟩
    · have hB : (a+inner)/10=1 := by
        clear hBalance
        omega
      have hL : a/10=1 := by
        clear hBalance
        omega
      rw [hB] at hBack
      rw [hL] at hLow
      omega

private theorem large_base_impossible (a alpha back low base : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hBack : back≤1)
    (hLow : low=(a+alpha)/10) (hBase : 11≤base)
    (hBalance : a+back=base+10*low) : False := by
  have hLBound : low≤1 := by omega
  by_cases hZero : low=0
  · have hA : a≤9 := by omega
    omega
  · have hOne : low=1 := by omega
    omega

private theorem mode_m_first (a inner e low : Nat)
    (_hInner : inner≤1) (hBack : (a+inner)/10=0)
    (hLow : low=(a+1)/10) (hE : e=3 ∨ e=12)
    (hBalance : a+10=e+10*low) :
    e=12 ∧ a=2 ∧ low=0 := by
  have hA : a≤9 := by omega
  by_cases hNine : a=9
  · have hLOne : low=1 := by omega
    omega
  · have hSmall : a≤8 := by omega
    have hLDiv : (a+1)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hLDiv] at hLow
    exact ⟨by omega,by omega,hLow⟩

private theorem mode_eight_first (a alpha inner back low e : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hInner : inner≤1)
    (hBack : back=(a+inner)/10) (hLow : low=(a+alpha)/10)
    (hE : e=3 ∨ e=12) (hBalance : a+back+8=e+10*low) :
    e=12 ∧ a=4+9*back ∧ low=back := by
  rcases hE with hThree | hTwelve
  · have hLowBound : low≤1 := by omega
    have hSmall : a≤5 := by omega
    have hLDiv : (a+alpha)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hLDiv] at hLow
    omega
  · have hBal : a+back=4+10*low := by omega
    have h := incoming_a_base a alpha inner back low 4 ha hAlpha hInner
      (by omega) (by omega) hBack hLow hBal
    exact ⟨hTwelve,h.1,h.2⟩

private theorem mode_three_first (a alpha inner back low e : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hInner : inner≤1)
    (hBack : back=(a+inner)/10) (hLow : low=(a+alpha)/10)
    (hE : e=3 ∨ e=12) (hBalance : a+back+3=e+10*low) :
    (e=3 ∧ a=0 ∧ back=0 ∧ low=0) ∨
    (e=3 ∧ a=9 ∧ back=1 ∧ low=1 ∧ alpha=1 ∧ inner=1) ∨
    (e=12 ∧ a=9 ∧ back=0 ∧ low=0 ∧ alpha=0 ∧ inner=0) ∨
    (e=12 ∧ a=18 ∧ back=1 ∧ low=1) := by
  rcases hE with hThree | hTwelve
  · have hBal : a+back=10*low := by omega
    rcases zero_base_cases a alpha inner back low ha hAlpha hInner
      hBack hLow hBal with hZero | hNine
    · exact Or.inl ⟨hThree,hZero.1,hZero.2.1,hZero.2.2⟩
    · exact Or.inr (Or.inl ⟨hThree,hNine.1,hNine.2.1,hNine.2.2.1,
        hNine.2.2.2.1,hNine.2.2.2.2⟩)
  · have hBal : a+back=9+10*low := by omega
    rcases nine_base_cases a alpha inner back low ha hAlpha hInner
      hBack hLow hBal with hNine | hEighteen
    · exact Or.inr (Or.inr (Or.inl ⟨hTwelve,hNine.1,hNine.2.1,
        hNine.2.2.1,hNine.2.2.2.1,hNine.2.2.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hTwelve,hEighteen.1,
        hEighteen.2.1,hEighteen.2.2⟩))

private theorem mode_m_second (a inner back low e : Nat)
    (ha : a≤18) (hInner : inner≤1)
    (hBack : back=(a+inner)/10) (hLow : low=a/10)
    (hE : e=1 ∨ e=10) (hBalance : a+back+2=e+10*low) :
    e=10 ∧ a=8+9*back ∧ low=back := by
  rcases hE with hOne | hTen
  · have hLowBound : low≤1 := by omega
    have hSmall : a≤9 := by omega
    have hLDiv : a/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hLDiv] at hLow
    omega
  · have hBal : a+back=8+10*low := by omega
    have hLowZero : low=(a+0)/10 := by simpa only [Nat.add_zero] using hLow
    have h := incoming_a_base a 0 inner back low 8 ha (by omega) hInner
      (by omega) (by omega) hBack hLowZero hBal
    exact ⟨hTen,h.1,h.2⟩

private theorem mode_eight_second (a alpha inner back low e : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hInner : inner≤1)
    (hBack : back=(a+inner)/10) (hLow : low=(a+alpha)/10)
    (hE : e=1 ∨ e=10) (hBalance : a+back+4=e+10*low) :
    e=10 ∧ a=6+9*back ∧ low=back := by
  rcases hE with hOne | hTen
  · have hLowBound : low≤1 := by omega
    have hSmall : a≤7 := by omega
    have hLDiv : (a+alpha)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hLDiv] at hLow
    omega
  · have hBal : a+back=6+10*low := by omega
    have h := incoming_a_base a alpha inner back low 6 ha hAlpha hInner
      (by omega) (by omega) hBack hLow hBal
    exact ⟨hTen,h.1,h.2⟩

private theorem mode_three_zero_second (a inner back low e : Nat)
    (ha : a≤18) (hInner : inner≤1)
    (hBack : back=(a+inner)/10) (hLow : low=a/10)
    (hE : e=1 ∨ e=10) (hBalance : a+back=e+10*low) :
    (e=1 ∧ a=1+9*back ∧ low=back) ∨
    (e=10 ∧ a=9 ∧ back=1 ∧ low=0 ∧ inner=1) := by
  rcases hE with hOne | hTen
  · have hBal : a+back=1+10*low := by omega
    have hLowZero : low=(a+0)/10 := by simpa only [Nat.add_zero] using hLow
    have h := incoming_a_base a 0 inner back low 1 ha (by omega) hInner
      (by omega) (by omega) hBack hLowZero hBal
    exact Or.inl ⟨hOne,h.1,h.2⟩
  · have hBal : a+back=10+10*low := by omega
    have h := ten_base_low_zero a inner back low ha hInner hBack hLow hBal
    exact Or.inr ⟨hTen,h.1,h.2.1,h.2.2.1,h.2.2.2⟩

private theorem mode_three_one_second (a inner low e : Nat)
    (ha : a≤18) (hInner : inner≤1)
    (hBack : 1=(a+inner)/10) (hLow : low=(a+1)/10)
    (hE : e=1 ∨ e=10) (hBalance : a+1=e+10*low) :
    e=1 ∧ a=10 ∧ low=1 := by
  have hLarge : 9≤a := by omega
  have hLDiv : (a+1)/10=1 := by omega
  rw [hLDiv] at hLow
  exact ⟨by omega,by omega,hLow⟩

private theorem mode_three_zero_back_second (a inner low e : Nat)
    (hBack : 0=(a+inner)/10) (hLow : low=a/10)
    (hE : e=1 ∨ e=10) (hBalance : a+9=e+10*low) :
    e=10 ∧ a=1 ∧ low=0 := by
  have hSmall : a≤9 := by omega
  have hLDiv : a/10=0 := Nat.div_eq_of_lt (by omega)
  rw [hLDiv] at hLow
  exact ⟨by omega,by omega,hLow⟩

private theorem mode_three_eighteen_second (a inner back low e : Nat)
    (ha : a≤18) (hInner : inner≤1)
    (hBack : back=(a+inner)/10) (hLow : low=(a+1)/10)
    (hE : e=1 ∨ e=10) (hBalance : a+back+9=e+10*low) :
    e=10 ∧ a=1+9*back ∧ low=back := by
  rcases hE with hOne | hTen
  · have hLowBound : low≤1 := by omega
    have hSmall : a≤2 := by omega
    have hLDiv : (a+1)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hLDiv] at hLow
    omega
  · have hBal : a+back=1+10*low := by omega
    have h := incoming_a_base a 1 inner back low 1 ha (by omega) hInner
      (by omega) (by omega) hBack hLow hBal
    exact ⟨hTen,h.1,h.2⟩

private theorem mode_m_last (a alpha inner back low e : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hInner : inner≤1)
    (hBack : back=(a+inner)/10) (hLow : low=(a+alpha)/10)
    (hE : e=8 ∨ e=17) (hBalance : a+back+8=e+10*low) :
    (e=8 ∧ a=0 ∧ back=0 ∧ low=0) ∨
    (e=8 ∧ a=9 ∧ back=1 ∧ low=1 ∧ alpha=1 ∧ inner=1) ∨
    (e=17 ∧ a=9 ∧ back=0 ∧ low=0 ∧ alpha=0 ∧ inner=0) ∨
    (e=17 ∧ a=18 ∧ back=1 ∧ low=1) := by
  rcases hE with hEight | hSeventeen
  · have hBal : a+back=10*low := by omega
    rcases zero_base_cases a alpha inner back low ha hAlpha hInner
      hBack hLow hBal with hZero | hNine
    · exact Or.inl ⟨hEight,hZero.1,hZero.2.1,hZero.2.2⟩
    · exact Or.inr (Or.inl ⟨hEight,hNine.1,hNine.2.1,hNine.2.2.1,
        hNine.2.2.2.1,hNine.2.2.2.2⟩)
  · have hBal : a+back=9+10*low := by omega
    rcases nine_base_cases a alpha inner back low ha hAlpha hInner
      hBack hLow hBal with hNine | hEighteen
    · exact Or.inr (Or.inr (Or.inl ⟨hSeventeen,hNine.1,hNine.2.1,
        hNine.2.2.1,hNine.2.2.2.1,hNine.2.2.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hSeventeen,hEighteen.1,
        hEighteen.2.1,hEighteen.2.2⟩))

private theorem terminal_bounded_offset
    (a alpha inner back low e offset base : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hInner : inner≤1)
    (hBackBound : back≤1) (hBase : 2≤base) (hBase8 : base≤8)
    (hSum : base+offset=8)
    (hBack : back=(a+inner)/10) (hLow : low=(a+alpha)/10)
    (hE : e=8 ∨ e=17) (hBalance : a+back+offset=e+10*low) :
    e=8 ∧ a=base+9*back ∧ low=back := by
  rcases hE with hEight | hSeventeen
  · have hBal : a+back=base+10*low := by omega
    have h := incoming_a_base a alpha inner back low base ha hAlpha hInner
      (by omega) hBase8 hBack hLow hBal
    exact ⟨hEight,h.1,h.2⟩
  · have hBal : a+back=(base+9)+10*low := by omega
    exact False.elim (large_base_impossible a alpha back low (base+9)
      ha hAlpha hBackBound hLow (by omega) hBal)

private theorem mode_three_mismatch_last (a inner low e : Nat)
    (ha : a≤18) (hInner : inner≤1)
    (hBack : 1=(a+inner)/10) (hLow : low=a/10)
    (hE : e=8 ∨ e=17) (hBalance : a=e+10*low) :
    e=8 ∧ a=18 ∧ low=1 := by
  have hLarge : 9≤a := by omega
  have hLowBound : low≤1 := by omega
  rcases hE with hEight | hSeventeen
  · exact ⟨hEight,by omega,by omega⟩
  · have hA : a=17 := by omega
    have hLDiv : a/10=1 := by omega
    rw [hLDiv] at hLow
    omega

private theorem shifted_balance
    (a previous backPrevious back lowPrevious lowNext e base : Nat)
    (hPrevious : previous=base+9*backPrevious)
    (hLowPrevious : lowPrevious=backPrevious)
    (hBalance : a+lowPrevious+previous+back=e+10*backPrevious+10*lowNext) :
    a+back+base=e+10*lowNext := by
  omega

private theorem m_first_balance (a low e : Nat)
    (hBalance : a+1+9+0=e+10*0+10*low) :
    a+10=e+10*low := by
  omega

private theorem three_one_second_balance (a low e : Nat)
    (hBalance : a+1+9+1=e+10*1+10*low) :
    a+1=e+10*low := by
  omega

private theorem three_zero_second_balance (a low e : Nat)
    (hBalance : a+0+9+0=e+10*0+10*low) :
    a+9=e+10*low := by
  omega

private theorem three_mismatch_last_balance (a low e : Nat)
    (hBalance : a+0+9+1=e+10*1+10*low) :
    a=e+10*low := by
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

private theorem incoming_modes_room (A y : Nat) (hRoom : y+3<A) :
    y<A ∧ y+1<A ∧ (y+1)+1<A ∧ ((y+1)+1)+1<A ∧
    (((y+1)+1)+1)+1≤A := by
  omega

theorem physical_mirrored_four_nine_incoming_modes
    (a e : Nat → Nat) (A E y : Nat)
    (ha : Admissible A a) (hEA : E=A+1) (hag : carry a A=1)
    (hae : ∀ j, j<E → nextColumns a A j=e j)
    (hRoom : y+3<A)
    (hEB : e (y+1)=3 ∨ e (y+1)=12)
    (hEC : e ((y+1)+1)=1 ∨ e ((y+1)+1)=10)
    (hEV : e (((y+1)+1)+1)=8 ∨ e (((y+1)+1)+1)=17) :
    let b := y+1
    let c := b+1
    let v := c+1
    let alpha := carry a (A-y)
    let beta := carry a (A-b)
    let gamma := carry a (A-c)
    let delta := carry a (A-v)
    let kappa := carry a (A-(v+1))
    alpha≤1 ∧ beta≤1 ∧ gamma≤1 ∧ delta≤1 ∧ kappa≤1 ∧
    carry a b≤1 ∧ carry a c≤1 ∧ carry a v≤1 ∧ carry a (v+1)≤1 ∧
    a b+carry a b+a y+beta=e b+10*alpha+10*carry a c ∧
    a c+carry a c+a b+gamma=e c+10*beta+10*carry a v ∧
    a v+carry a v+a c+delta=e v+10*gamma+10*carry a (v+1) ∧
    (a y=9 ∧ alpha=0 ∧ beta=0 ∧ carry a b=1 →
      e b=12 ∧ a b=2 ∧ beta=0 ∧ carry a c=0 ∧
      e c=10 ∧ a c=8+9*gamma ∧ carry a v=gamma ∧
      ((e v=8 ∧ a v=0 ∧ delta=0 ∧ carry a (v+1)=0) ∨
       (e v=8 ∧ a v=9 ∧ delta=1 ∧ carry a (v+1)=1 ∧ gamma=1 ∧ kappa=1) ∨
       (e v=17 ∧ a v=9 ∧ delta=0 ∧ carry a (v+1)=0 ∧ gamma=0 ∧ kappa=0) ∨
       (e v=17 ∧ a v=18 ∧ delta=1 ∧ carry a (v+1)=1))) ∧
    (a y=8+9*alpha ∧ carry a b=alpha →
      e b=12 ∧ a b=4+9*beta ∧ carry a c=beta ∧
      e c=10 ∧ a c=6+9*gamma ∧ carry a v=gamma ∧
      e v=8 ∧ a v=2+9*delta ∧ carry a (v+1)=delta) ∧
    (a y=3+9*alpha ∧ carry a b=alpha →
      ((e b=3 ∧ a b=0 ∧ beta=0 ∧ carry a c=0) ∨
       (e b=3 ∧ a b=9 ∧ beta=1 ∧ carry a c=1 ∧ alpha=1 ∧ gamma=1) ∨
       (e b=12 ∧ a b=9 ∧ beta=0 ∧ carry a c=0 ∧ alpha=0 ∧ gamma=0) ∨
       (e b=12 ∧ a b=18 ∧ beta=1 ∧ carry a c=1)) ∧
      ((a c=1+9*gamma ∧ carry a v=gamma) ∨
       (e b=3 ∧ a b=0 ∧ beta=0 ∧ carry a c=0 ∧
        e c=10 ∧ a c=9 ∧ gamma=1 ∧ delta=1 ∧ carry a v=0)) ∧
      ((a c=1+9*gamma ∧ carry a v=gamma ∧
        e v=8 ∧ a v=7+9*delta ∧ carry a (v+1)=delta) ∨
       (e b=3 ∧ a b=0 ∧ beta=0 ∧ carry a c=0 ∧
        e c=10 ∧ a c=9 ∧ gamma=1 ∧ delta=1 ∧ carry a v=0 ∧
        e v=8 ∧ a v=18 ∧ carry a (v+1)=1))) := by
  let b := y+1
  let c := b+1
  let v := c+1
  let alpha := carry a (A-y)
  let beta := carry a (A-b)
  let gamma := carry a (A-c)
  let delta := carry a (A-v)
  let kappa := carry a (A-(v+1))
  have hRooms := incoming_modes_room A y hRoom
  have hBRoom : b<A := hRooms.2.1
  have hCRoom : c<A := hRooms.2.2.1
  have hVRoom : v<A := hRooms.2.2.2.1
  have hNextRoom : v+1≤A := hRooms.2.2.2.2
  have hABound : a b≤18 := ha.2.2.1 b hBRoom
  have hCBound : a c≤18 := ha.2.2.1 c hCRoom
  have hVBound : a v≤18 := ha.2.2.1 v hVRoom
  have hAlpha : alpha≤1 := carry_bounded a A ha.2.2.1 (A-y) (Nat.sub_le A y)
  have hBeta : beta≤1 := carry_bounded a A ha.2.2.1 (A-b) (Nat.sub_le A b)
  have hGamma : gamma≤1 := carry_bounded a A ha.2.2.1 (A-c) (Nat.sub_le A c)
  have hDelta : delta≤1 := carry_bounded a A ha.2.2.1 (A-v) (Nat.sub_le A v)
  have hKappa : kappa≤1 := carry_bounded a A ha.2.2.1 (A-(v+1)) (Nat.sub_le A (v+1))
  have hLowB : carry a b≤1 := carry_bounded a A ha.2.2.1 b (Nat.le_of_lt hBRoom)
  have hLowC : carry a c≤1 := carry_bounded a A ha.2.2.1 c (Nat.le_of_lt hCRoom)
  have hLowV : carry a v≤1 := carry_bounded a A ha.2.2.1 v (Nat.le_of_lt hVRoom)
  have hLowNext : carry a (v+1)≤1 := carry_bounded a A ha.2.2.1 (v+1) hNextRoom
  have hBB : beta=(a b+gamma)/10 := back_equation a A b ha hBRoom
  have hBC : gamma=(a c+delta)/10 := back_equation a A c ha hCRoom
  have hBV : delta=(a v+kappa)/10 := back_equation a A v ha hVRoom
  have hLB : carry a c=(a b+carry a b)/10 := rfl
  have hLC : carry a v=(a c+carry a c)/10 := rfl
  have hLV : carry a (v+1)=(a v+carry a v)/10 := rfl
  have hBalanceB :
      a b+carry a b+a y+beta=e b+10*alpha+10*carry a c :=
    incoming_column_balance a e A E y ha hEA hag hae hBRoom
  have hBalanceC :
      a c+carry a c+a b+gamma=e c+10*beta+10*carry a v :=
    incoming_column_balance a e A E b ha hEA hag hae hCRoom
  have hBalanceV :
      a v+carry a v+a c+delta=e v+10*gamma+10*carry a (v+1) :=
    incoming_column_balance a e A E c ha hEA hag hae hVRoom
  refine ⟨hAlpha,hBeta,hGamma,hDelta,hKappa,hLowB,hLowC,hLowV,hLowNext,
    hBalanceB,hBalanceC,hBalanceV,?_,?_,?_⟩
  · intro hMode
    obtain ⟨hAY,hAlphaZero,hBetaZero,hLowBOne⟩ := hMode
    change alpha=0 at hAlphaZero
    change beta=0 at hBetaZero
    change carry a b=1 at hLowBOne
    have hBackBZero : 0=(a b+gamma)/10 := by simpa only [hBetaZero] using hBB
    have hLowBOneRec : carry a c=(a b+1)/10 := by
      simpa only [hLowBOne] using hLB
    have hMFirstBalance := m_first_balance (a b) (carry a c) (e b)
      (by simpa only [hAY,hAlphaZero,hBetaZero,hLowBOne] using hBalanceB)
    have hFirst := mode_m_first (a b) gamma (e b) (carry a c)
      hGamma hBackBZero.symm hLowBOneRec hEB hMFirstBalance
    obtain ⟨hEBTwelve,hABTwo,hLCZero⟩ := hFirst
    have hPreviousB : a b=2+9*beta := by rw [hABTwo,hBetaZero]
    have hLowCBeta : carry a c=beta := hLCZero.trans hBetaZero.symm
    have hMSecondBalance := shifted_balance (a c) (a b) beta gamma
      (carry a c) (carry a v) (e c) 2 hPreviousB hLowCBeta hBalanceC
    have hLowCZeroRec : carry a v=a c/10 := by
      simpa only [hLCZero,Nat.add_zero] using hLC
    have hSecond := mode_m_second (a c) delta gamma (carry a v) (e c)
      hCBound hDelta hBC hLowCZeroRec hEC hMSecondBalance
    obtain ⟨hECTen,hACShift,hLVGamma⟩ := hSecond
    have hMLastBalance := shifted_balance (a v) (a c) gamma delta
      (carry a v) (carry a (v+1)) (e v) 8 hACShift hLVGamma hBalanceV
    have hLowVGammaRec : carry a (v+1)=(a v+gamma)/10 := by
      simpa only [hLVGamma] using hLV
    have hLast := mode_m_last (a v) gamma kappa delta (carry a (v+1)) (e v)
      hVBound hGamma hKappa hBV hLowVGammaRec hEV hMLastBalance
    exact ⟨hEBTwelve,hABTwo,hBetaZero,hLCZero,hECTen,hACShift,hLVGamma,hLast⟩
  · intro hMode
    obtain ⟨hAY,hLBAlpha⟩ := hMode
    change carry a b=alpha at hLBAlpha
    have hBFirstBalance := shifted_balance (a b) (a y) alpha beta
      (carry a b) (carry a c) (e b) 8 hAY hLBAlpha hBalanceB
    have hLowBAlphaRec : carry a c=(a b+alpha)/10 := by
      simpa only [hLBAlpha] using hLB
    have hFirst := mode_eight_first (a b) alpha gamma beta (carry a c) (e b)
      hABound hAlpha hGamma hBB hLowBAlphaRec hEB hBFirstBalance
    obtain ⟨hEBTwelve,hABShift,hLCBeta⟩ := hFirst
    have hBSecondBalance := shifted_balance (a c) (a b) beta gamma
      (carry a c) (carry a v) (e c) 4 hABShift hLCBeta hBalanceC
    have hLowCBetaRec : carry a v=(a c+beta)/10 := by
      simpa only [hLCBeta] using hLC
    have hSecond := mode_eight_second (a c) beta delta gamma (carry a v) (e c)
      hCBound hBeta hDelta hBC hLowCBetaRec hEC hBSecondBalance
    obtain ⟨hECTen,hACShift,hLVGamma⟩ := hSecond
    have hBLastBalance := shifted_balance (a v) (a c) gamma delta
      (carry a v) (carry a (v+1)) (e v) 6 hACShift hLVGamma hBalanceV
    have hLowVGammaRec : carry a (v+1)=(a v+gamma)/10 := by
      simpa only [hLVGamma] using hLV
    have hLast := terminal_bounded_offset (a v) gamma kappa delta
      (carry a (v+1)) (e v) 6 2 hVBound hGamma hKappa hDelta
      (by decide) (by decide) (by decide) hBV hLowVGammaRec hEV hBLastBalance
    exact ⟨hEBTwelve,hABShift,hLCBeta,hECTen,hACShift,hLVGamma,
      hLast.1,hLast.2.1,hLast.2.2⟩
  · intro hMode
    obtain ⟨hAY,hLBAlpha⟩ := hMode
    change carry a b=alpha at hLBAlpha
    have hBFirstBalance := shifted_balance (a b) (a y) alpha beta
      (carry a b) (carry a c) (e b) 3 hAY hLBAlpha hBalanceB
    have hLowBAlphaRec : carry a c=(a b+alpha)/10 := by
      simpa only [hLBAlpha] using hLB
    have hBCases := mode_three_first (a b) alpha gamma beta (carry a c) (e b)
      hABound hAlpha hGamma hBB hLowBAlphaRec hEB hBFirstBalance
    have hCCases :
      ((a c=1+9*gamma ∧ carry a v=gamma) ∨
       (e b=3 ∧ a b=0 ∧ beta=0 ∧ carry a c=0 ∧
        e c=10 ∧ a c=9 ∧ gamma=1 ∧ delta=1 ∧ carry a v=0)) := by
      rcases hBCases with hBZero | hBNineOne | hBNineZero | hBEighteen
      · obtain ⟨hEBThree,hABZero,hBetaZero,hLCZero⟩ := hBZero
        have hPreviousB : a b=0+9*beta := by rw [hABZero,hBetaZero]
        have hLowCBeta : carry a c=beta := hLCZero.trans hBetaZero.symm
        have hCZeroBalance := shifted_balance (a c) (a b) beta gamma
          (carry a c) (carry a v) (e c) 0 hPreviousB hLowCBeta hBalanceC
        have hLowCZeroRec : carry a v=a c/10 := by
          simpa only [hLCZero,Nat.add_zero] using hLC
        have hSecond := mode_three_zero_second (a c) delta gamma (carry a v) (e c)
          hCBound hDelta hBC hLowCZeroRec hEC hCZeroBalance
        rcases hSecond with hRegular | hMismatch
        · exact Or.inl ⟨hRegular.2.1,hRegular.2.2⟩
        · obtain ⟨hECTen,hACNine,hGammaOne,hLVZero,hDeltaOne⟩ := hMismatch
          exact Or.inr ⟨hEBThree,hABZero,hBetaZero,hLCZero,hECTen,
            hACNine,hGammaOne,hDeltaOne,hLVZero⟩
      · obtain ⟨_hEBThree,hABNine,hBetaOne,hLCOne,_hAlphaOne,hGammaOne⟩ := hBNineOne
        have hCOneBalance := three_one_second_balance (a c) (carry a v) (e c)
          (by simpa only [hABNine,hBetaOne,hLCOne,hGammaOne] using hBalanceC)
        have hBackCOne : 1=(a c+delta)/10 := by
          simpa only [hGammaOne] using hBC
        have hLowCOneRec : carry a v=(a c+1)/10 := by
          simpa only [hLCOne] using hLC
        have hSecond := mode_three_one_second (a c) delta (carry a v) (e c)
          hCBound hDelta hBackCOne hLowCOneRec hEC hCOneBalance
        have hACShift : a c=1+9*gamma := by rw [hSecond.2.1,hGammaOne]
        exact Or.inl ⟨hACShift,hSecond.2.2.trans hGammaOne.symm⟩
      · obtain ⟨_hEBTwelve,hABNine,hBetaZero,hLCZero,_hAlphaZero,hGammaZero⟩ := hBNineZero
        have hCZeroBalance := three_zero_second_balance (a c) (carry a v) (e c)
          (by simpa only [hABNine,hBetaZero,hLCZero,hGammaZero] using hBalanceC)
        have hBackCZero : 0=(a c+delta)/10 := by
          simpa only [hGammaZero] using hBC
        have hLowCZeroRec : carry a v=a c/10 := by
          simpa only [hLCZero,Nat.add_zero] using hLC
        have hSecond := mode_three_zero_back_second (a c) delta (carry a v) (e c)
          hBackCZero hLowCZeroRec hEC hCZeroBalance
        have hACShift : a c=1+9*gamma := by rw [hSecond.2.1,hGammaZero]
        exact Or.inl ⟨hACShift,hSecond.2.2.trans hGammaZero.symm⟩
      · obtain ⟨_hEBTwelve,hABEighteen,hBetaOne,hLCOne⟩ := hBEighteen
        have hPreviousB : a b=9+9*beta := by rw [hABEighteen,hBetaOne]
        have hLowCBeta : carry a c=beta := hLCOne.trans hBetaOne.symm
        have hCEighteenBalance := shifted_balance (a c) (a b) beta gamma
          (carry a c) (carry a v) (e c) 9 hPreviousB hLowCBeta hBalanceC
        have hLowCOneRec : carry a v=(a c+1)/10 := by
          simpa only [hLCOne] using hLC
        have hSecond := mode_three_eighteen_second (a c) delta gamma (carry a v) (e c)
          hCBound hDelta hBC hLowCOneRec hEC hCEighteenBalance
        exact Or.inl ⟨hSecond.2.1,hSecond.2.2⟩
    have hVCases :
      ((a c=1+9*gamma ∧ carry a v=gamma ∧
        e v=8 ∧ a v=7+9*delta ∧ carry a (v+1)=delta) ∨
       (e b=3 ∧ a b=0 ∧ beta=0 ∧ carry a c=0 ∧
        e c=10 ∧ a c=9 ∧ gamma=1 ∧ delta=1 ∧ carry a v=0 ∧
        e v=8 ∧ a v=18 ∧ carry a (v+1)=1)) := by
      rcases hCCases with hRegular | hMismatch
      · obtain ⟨hACShift,hLVGamma⟩ := hRegular
        have hLastBalance := shifted_balance (a v) (a c) gamma delta
          (carry a v) (carry a (v+1)) (e v) 1 hACShift hLVGamma hBalanceV
        have hLowVGammaRec : carry a (v+1)=(a v+gamma)/10 := by
          simpa only [hLVGamma] using hLV
        have hLast := terminal_bounded_offset (a v) gamma kappa delta
          (carry a (v+1)) (e v) 1 7 hVBound hGamma hKappa hDelta
          (by decide) (by decide) (by decide) hBV hLowVGammaRec hEV hLastBalance
        exact Or.inl ⟨hACShift,hLVGamma,hLast.1,hLast.2.1,hLast.2.2⟩
      · obtain ⟨hEBThree,hABZero,hBetaZero,hLCZero,hECTen,hACNine,
          hGammaOne,hDeltaOne,hLVZero⟩ := hMismatch
        have hLastBalance := three_mismatch_last_balance (a v) (carry a (v+1)) (e v)
          (by simpa only [hACNine,hGammaOne,hDeltaOne,hLVZero] using hBalanceV)
        have hBackVOne : 1=(a v+kappa)/10 := by
          simpa only [hDeltaOne] using hBV
        have hLowVZeroRec : carry a (v+1)=a v/10 := by
          simpa only [hLVZero,Nat.add_zero] using hLV
        have hLast := mode_three_mismatch_last (a v) kappa (carry a (v+1)) (e v)
          hVBound hKappa hBackVOne hLowVZeroRec hEV hLastBalance
        exact Or.inr ⟨hEBThree,hABZero,hBetaZero,hLCZero,hECTen,hACNine,
          hGammaOne,hDeltaOne,hLVZero,hLast.1,hLast.2.1,hLast.2.2⟩
    exact ⟨hBCases,hCCases,hVCases⟩

#print axioms physical_mirrored_four_nine_incoming_modes
end P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineIncomingModes
