import P196.Direct196Nongrowth.ElevenFiveFourMirroredNext

/- SAME E8/A-base1 incoming step. The unchanged existing four-row proof is exposed through an actual-carry point API; all seven incoming families, opposite A9 cuts, and original previous-coordinate fields remain. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenFiveFourMirroredNext
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem nongrowth_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) (hg : carry q L = 0) :
    nextColumns q L i + 10*(carry q (i+1)+carry q (L-i)) =
      2*q i+carry q i+carry q (L-(i+1)) := by
  have he := next_column_no_overflow q L i hi hq.2.2.2.1 hg
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

private theorem reflected_carry (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i<L) :
    carry q (L-i)=(q i+carry q (L-(i+1)))/10 := by
  have hIndex : L-i=L-(i+1)+1 := by omega
  have hMirrorIndex : L-1-i=L-(i+1) := by omega
  have hMirror := hq.2.2.2.1 i hi
  rw [hMirrorIndex] at hMirror
  rw [hIndex]
  change (q (L-(i+1))+carry q (L-(i+1)))/10 =
    (q i+carry q (L-(i+1)))/10
  rw [hMirror]

private theorem next_low_exact (q : Nat → Nat) (i x low : Nat)
    (hx : q i=x) (hl : carry q i=low) :
    carry q (i+1)=(x+low)/10 := by
  change (q i+carry q i)/10=(x+low)/10
  rw [hx,hl]

private theorem high_back_even_output (x eta c v : Nat)
    (hx : x≤18) (heta : eta≤1)
    (hb : 1=(x+eta)/10) (hc : c=x/10)
    (hEq : v+10*(c+1)=2*x+eta) (hv : v=4 ∨ v=6) :
    (v=4 → x=12 ∧ eta=0) ∧ (v=6 → x=13 ∧ eta=0) := by
  have hxNine : 9≤x := by omega
  have hxTen : 10≤x := by
    by_cases h : x=9
    · have he : eta=1 := by omega
      have hcz : c=0 := by omega
      rcases hv with hv4 | hv6 <;> omega
    · omega
  have hcOne : c=1 := by omega
  constructor
  · intro hv4
    omega
  · intro hv6
    omega

private theorem one_low_to_fourteen (x eta c : Nat)
    (heta : eta≤1) (hb : 0=(x+eta)/10)
    (hc : c=(x+1)/10) (hEq : 14+10*c=2*x+1+eta) :
    x=6 ∧ eta=1 := by
  have hxNine : x≤9 := by omega
  by_cases h : x=9
  · have he : eta=0 := by omega
    have hcOne : c=1 := by omega
    omega
  · have hcZero : c=0 := by omega
    omega

private theorem actual_four_rows
    (u : Nat → Nat) (L p : Nat) (hu : Admissible L u) (hp : p<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u p=0) (hUB : carry u (L-p)=1)
    (hTL : carry (nextColumns u L) p=1)
    (hTB : carry (nextColumns u L) (L-p)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) p=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-p)=1)
    (hQ9 : nextColumns (nextColumns (nextColumns u L) L) L p=9) :
    MirroredInletFourRows u L p := by
  let T := nextColumns u L
  let R := nextColumns T L
  let eta := carry u (L-(p+1))
  let theta := carry T (L-(p+1))
  let phi := carry R (L-(p+1))
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change carry T p=1 at hTL
  change carry T (L-p)=0 at hTB
  change carry R p=0 at hRL
  change carry R (L-p)=1 at hRB
  change nextColumns R L p=9 at hQ9
  have wU : nextWidth u L=L := by simp [nextWidth,hU0]
  have adT : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have wT : nextWidth T L=L := by simp [nextWidth,hT0]
  have adR : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L adT
  have he : eta≤1 := carry_bounded u L hu.2.2.1 (L-(p+1)) (Nat.sub_le _ _)
  have ht : theta≤1 := carry_bounded T L adT.2.2.1 (L-(p+1)) (Nat.sub_le _ _)
  have uBack := reflected_carry u L p hu hp
  rw [hUB] at uBack
  change 1=(u p+eta)/10 at uBack
  have uLow : carry u (p+1)=u p/10 := by
    change (u p+carry u p)/10=u p/10
    rw [hUL,Nat.add_zero]
  have uEq := nongrowth_equation u L p hu hp hU0
  change T p+10*(carry u (p+1)+carry u (L-p))=
    2*u p+carry u p+eta at uEq
  rw [hUB,hUL,Nat.add_zero] at uEq
  have rCases := QNineCarryLocalControl.nongrowth_nine_carry_profile R L p adR hp hR0 hQ9
  rcases rCases with r4 | r9 | r14
  · have hbad := r4.2.2.2
    rw [hRB] at hbad
    omega
  · have hpOne : phi=1 := by
      have h := r9.2.1
      rw [hRL,Nat.zero_add] at h
      exact h
    have tCases := QNineCarryLocalControl.nongrowth_nine_carry_profile T L p adT hp hT0 r9.1
    rcases tCases with t4 | t9 | t14
    · have htZero : theta=0 := by
        have h := t4.2.1
        rw [hTL] at h
        change 1+theta=1 at h
        omega
      have hEven := high_back_even_output (u p) eta (carry u (p+1)) (T p)
        (hu.2.2.1 p hp) he uBack uLow uEq (Or.inl t4.1)
      obtain ⟨hu12,he0⟩ := hEven.1 t4.1
      exact Or.inr (Or.inl ⟨hu12,t4.1,r9.1,he0,htZero,hpOne,
        next_low_exact u p 12 0 hu12 hUL,
        next_low_exact T p 4 1 t4.1 hTL,
        next_low_exact R p 9 0 r9.1 hRL⟩)
    · have htZero : theta=0 := by
        have h := t9.2.1
        rw [hTL] at h
        change 1+theta=1 at h
        omega
      have uCases := QNineCarryLocalControl.nongrowth_nine_carry_profile u L p hu hp hU0 t9.1
      rcases uCases with u4 | u9 | u14
      · have hbad := u4.2.2.2
        rw [hUB] at hbad
        omega
      · have heOne : eta=1 := by
          have h := u9.2.1
          rw [hUL,Nat.zero_add] at h
          exact h
        exact Or.inl ⟨u9.1,t9.1,r9.1,heOne,htZero,hpOne,
          next_low_exact u p 9 0 u9.1 hUL,
          next_low_exact T p 9 1 t9.1 hTL,
          next_low_exact R p 9 0 r9.1 hRL⟩
      · have heOne : eta=1 := by
          have h := u14.2.1
          rw [hUL,Nat.zero_add] at h
          exact h
        exact Or.inr (Or.inr (Or.inr ⟨u14.1,t9.1,r9.1,heOne,htZero,hpOne,
          next_low_exact u p 14 0 u14.1 hUL,
          next_low_exact T p 9 1 t9.1 hTL,
          next_low_exact R p 9 0 r9.1 hRL⟩))
    · have hbad := t14.2.2.2
      rw [hTB] at hbad
      omega
  · have hpOne : phi=1 := by
      have h := r14.2.1
      rw [hRL,Nat.zero_add] at h
      exact h
    have tBack := reflected_carry T L p adT hp
    rw [hTB] at tBack
    change 0=(T p+theta)/10 at tBack
    have tLow : carry T (p+1)=(T p+1)/10 := by
      change (T p+carry T p)/10=(T p+1)/10
      rw [hTL]
    have tEq := nongrowth_equation T L p adT hp hT0
    change R p+10*(carry T (p+1)+carry T (L-p))=
      2*T p+carry T p+theta at tEq
    rw [r14.1,hTB,hTL,Nat.add_zero] at tEq
    obtain ⟨htSix,htOne⟩ := one_low_to_fourteen (T p) theta (carry T (p+1))
      ht tBack tLow tEq
    have hEven := high_back_even_output (u p) eta (carry u (p+1)) (T p)
      (hu.2.2.1 p hp) he uBack uLow uEq (Or.inr htSix)
    obtain ⟨hu13,he0⟩ := hEven.2 htSix
    exact Or.inr (Or.inr (Or.inl ⟨hu13,htSix,r14.1,he0,htOne,hpOne,
      next_low_exact u p 13 0 hu13 hUL,
      next_low_exact T p 6 1 htSix hTL,
      next_low_exact R p 14 0 r14.1 hRL⟩))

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

private theorem shifted_balance
    (a previous backPrevious back lowPrevious lowNext e base : Nat)
    (hPrevious : previous=base+9*backPrevious)
    (hLowPrevious : lowPrevious=backPrevious)
    (hBalance : a+lowPrevious+previous+back=e+10*backPrevious+10*lowNext) :
    a+back+base=e+10*lowNext := by
  omega

private theorem incoming_next_e_cases (e u eb epsilon : Nat)
    (heLow : 2≤e) (heHigh : e≤13) (hBit : epsilon≤1)
    (hBack : eb=(e+epsilon)/10)
    (hU : u=e%10+8+eb)
    (hCover : u=9 ∨ u=12 ∨ u=13 ∨ u=14) :
    (u=9 ∧ e=10 ∧ eb=1) ∨
    (u=12 ∧ e=4 ∧ eb=0) ∨
    (u=12 ∧ e=13 ∧ eb=1) ∨
    (u=13 ∧ e=5 ∧ eb=0) ∨
    (u=14 ∧ e=6 ∧ eb=0) := by
  by_cases heEight : e≤8
  · have hbZero : eb=0 := by omega
    rcases hCover with h9 | h12 | h13 | h14
    · omega
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
  · by_cases heNine : e=9
    · rcases hCover with h9 | h12 | h13 | h14 <;> omega
    · have hbOne : eb=1 := by omega
      rcases hCover with h9 | h12 | h13 | h14
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · omega
      · omega

private theorem one_input_growth
    (e digit alpha back : Nat)
    (hDigit : digit≤9) (hBack : back≤1)
    (hGrowth : e+10*alpha=digit+(1+9*alpha)+back) :
    e+alpha=digit+1+back ∧ e≤11 := by
  omega

private theorem one_balance_offset
    (a back low e base : Nat)
    (hE : e=base+1) (hBalance : a+back+1=e+10*low) :
    a+back=base+10*low := by
  omega

private theorem one_previous_cases (a alpha : Nat)
    (hAlpha : alpha≤1) (hA : a=1+9*alpha) : a=1 ∨ a=10 := by
  omega

private theorem current_one_room (A E L v : Nat)
    (hEA : E=A+1) (hLE : L=E+1) (hRoom : v+1<A) :
    v+1<E ∧ v+1<L := by
  omega

private theorem mirrored_four_case_projection
    (u : Nat → Nat) (L p : Nat)
    (h : MirroredInletFourRows u L p) :
    u p=9 ∨ u p=12 ∨ u p=13 ∨ u p=14 := by
  rcases h with h9 | h12 | h13 | h14
  · exact Or.inl h9.1
  · exact Or.inr (Or.inl h12.1)
  · exact Or.inr (Or.inr (Or.inl h13.1))
  · exact Or.inr (Or.inr (Or.inr h14.1))

private theorem eight_one_e_cases (e u back inner : Nat)
    (hE : e≤11) (hInner : inner≤1)
    (hBack : back=(e+inner)/10)
    (hU : u=e%10+8+back)
    (hCover : u=9 ∨ u=12 ∨ u=13 ∨ u=14) :
    (u=9 ∧ e=1 ∧ back=0) ∨
    (u=9 ∧ e=10 ∧ back=1) ∨
    (u=12 ∧ e=4 ∧ back=0) ∨
    (u=13 ∧ e=5 ∧ back=0) ∨
    (u=14 ∧ e=6 ∧ back=0) := by
  by_cases hZero : e=0
  · have hDiv : (e+inner)/10=0 := Nat.div_eq_of_lt (by omega)
    have hb : back=0 := hBack.trans hDiv
    rw [hZero,hb] at hU
    rcases hCover with h9 | h12 | h13 | h14 <;> omega
  · by_cases hOne : e=1
    · have hDiv : (e+inner)/10=0 := Nat.div_eq_of_lt (by omega)
      have hb : back=0 := hBack.trans hDiv
      have hu : u=9 := by
        rw [hOne,hb] at hU
        exact hU
      exact Or.inl ⟨hu,hOne,hb⟩
    · have hLower : 2≤e := by omega
      have hCases := incoming_next_e_cases e u back inner hLower
        (Nat.le_trans hE (by decide)) hInner hBack hU hCover
      rcases hCases with hNine | hFour | hThirteen | hFive | hSix
      · exact Or.inr (Or.inl hNine)
      · exact Or.inr (Or.inr (Or.inl hFour))
      · have hBad := hThirteen.2.1
        omega
      · exact Or.inr (Or.inr (Or.inr (Or.inl hFive)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hSix)))


theorem actual_reflected_mirrored_nine_rows
    (u : Nat → Nat) (L p : Nat) (hu : Admissible L u) (hp : p<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u p=0) (hUB : carry u (L-p)=1)
    (hTL : carry (nextColumns u L) p=1)
    (hTB : carry (nextColumns u L) (L-p)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) p=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-p)=1)
    (hQ9 : nextColumns (nextColumns (nextColumns u L) L) L p=9) :
    MirroredInletFourRows u L p := by
  exact actual_four_rows u L p hu hp hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hQ9

theorem physical_eight_one_incoming_rows
    (a e u : Nat → Nat) (A E L v : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hEA : E=A+1) (hLE : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ j, j<E → nextColumns a A j=e j)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hRoom : v+1<A)
    (hEPrevious : e v=8) (hEBackPrevious : carry e (E-v)=0)
    (hELow : carry e (v+1)=0)
    (hAPrevious : a v=1+9*carry a (A-v))
    (hALow : carry a (v+1)=carry a (A-v))
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u (v+1)=0) (hUB : carry u (L-(v+1))=1)
    (hTL : carry (nextColumns u L) (v+1)=1)
    (hTB : carry (nextColumns u L) (L-(v+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (v+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(v+1))=1)
    (hQ9 : nextColumns (nextColumns (nextColumns u L) L) L (v+1)=9) :
    let w := v+1
    let alpha := carry a (A-v)
    let beta := carry a (A-w)
    let delta := carry a (A-(w+1))
    let epsilon := carry e (E-w)
    MirroredInletFourRows u L w ∧
    alpha≤1 ∧ beta≤1 ∧ delta≤1 ∧ carry a (w+1)≤1 ∧
    epsilon≤1 ∧ carry e (E-(w+1))≤1 ∧
    (a v=1 ∨ a v=10) ∧ e w≤11 ∧
    e w+alpha=output a w+1+beta ∧
    a w+beta+1=e w+10*carry a (w+1) ∧
    u w=e w%10+8+epsilon ∧ carry e (w+1)=e w/10 ∧
    ((u w=9 ∧ e w=1 ∧ epsilon=0 ∧ carry e (w+1)=0 ∧
        a w=0 ∧ beta=0 ∧ carry a (w+1)=0) ∨
     (u w=9 ∧ e w=1 ∧ epsilon=0 ∧ carry e (w+1)=0 ∧
        a w=9 ∧ beta=1 ∧ carry a (w+1)=1 ∧
        alpha=1 ∧ delta=1 ∧ a v=10) ∨
     (u w=9 ∧ e w=10 ∧ epsilon=1 ∧ carry e (w+1)=1 ∧
        a w=9 ∧ beta=0 ∧ carry a (w+1)=0 ∧
        alpha=0 ∧ delta=0 ∧ a v=1) ∨
     (u w=9 ∧ e w=10 ∧ epsilon=1 ∧ carry e (w+1)=1 ∧
        a w=18 ∧ beta=1 ∧ carry a (w+1)=1) ∨
     (u w=12 ∧ e w=4 ∧ epsilon=0 ∧ carry e (w+1)=0 ∧
        a w=3+9*beta ∧ carry a (w+1)=beta) ∨
     (u w=13 ∧ e w=5 ∧ epsilon=0 ∧ carry e (w+1)=0 ∧
        a w=4+9*beta ∧ carry a (w+1)=beta) ∨
     (u w=14 ∧ e w=6 ∧ epsilon=0 ∧ carry e (w+1)=0 ∧
        a w=5+9*beta ∧ carry a (w+1)=beta)) := by
  let w := v+1
  let alpha := carry a (A-v)
  let beta := carry a (A-w)
  let delta := carry a (A-(w+1))
  let epsilon := carry e (E-w)
  change a v=1+9*alpha at hAPrevious
  change carry a w=alpha at hALow
  change carry e w=0 at hELow
  have hw0 : 0<w := Nat.zero_lt_succ v
  have hwA : w<A := hRoom
  obtain ⟨hwE,hwL⟩ := current_one_room A E L v hEA hLE hRoom
  have hPrevious : w-1=v := Nat.add_sub_cancel v 1
  have hRows := actual_reflected_mirrored_nine_rows u L w hu hwL
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hQ9
  have hUCover := mirrored_four_case_projection u L w hRows
  have hAlpha : alpha≤1 :=
    carry_bounded a A ha.2.2.1 (A-v) (Nat.sub_le _ _)
  have hBeta : beta≤1 :=
    carry_bounded a A ha.2.2.1 (A-w) (Nat.sub_le _ _)
  have hDelta : delta≤1 :=
    carry_bounded a A ha.2.2.1 (A-(w+1)) (Nat.sub_le _ _)
  have hALowNext : carry a (w+1)≤1 :=
    carry_bounded a A ha.2.2.1 (w+1) (Nat.succ_le_of_lt hwA)
  have hEBackBound : epsilon≤1 :=
    carry_bounded e E he.2.2.1 (E-w) (Nat.sub_le _ _)
  have hEInner : carry e (E-(w+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(w+1)) (Nat.sub_le _ _)
  have hOldACases := one_previous_cases (a v) alpha hAlpha hAPrevious
  have hAGrowth := growth_identity a A w ha hag hw0 hwA
  rw [hPrevious,hae w hwE,hAPrevious] at hAGrowth
  have hEData := one_input_growth (e w) (output a w) alpha beta
    (output_bounded a w) hBeta hAGrowth
  have hAColumn := incoming_column_balance a e A E v ha hEA hag hae hRoom
  have hBalance := shifted_balance (a w) (a v) alpha beta
    (carry a w) (carry a (w+1)) (e w) 1 hAPrevious hALow hAColumn
  have hABack := reflected_carry a A w ha hwA
  have hALowRecurrence : carry a (w+1)=(a w+alpha)/10 := by
    change (a w+carry a w)/10=(a w+alpha)/10
    rw [hALow]
  have hEGrowth := growth_identity e E w he heg hw0 hwE
  rw [hPrevious,heu w hwL,hEPrevious,hEBackPrevious] at hEGrowth
  change u w=(e w+carry e w)%10+8+epsilon at hEGrowth
  rw [hELow,Nat.add_zero] at hEGrowth
  have hELowNext : carry e (w+1)=e w/10 :=
    next_low_exact e w (e w) 0 rfl hELow
  have hEBack := reflected_carry e E w he hwE
  have hECases := eight_one_e_cases (e w) (u w) epsilon
    (carry e (E-(w+1))) hEData.2 hEInner hEBack hEGrowth hUCover
  refine ⟨hRows,hAlpha,hBeta,hDelta,hALowNext,hEBackBound,hEInner,
    hOldACases,hEData.2,hEData.1,hBalance,hEGrowth,hELowNext,?_⟩
  rcases hECases with ⟨hU,hE,hBackE⟩ | ⟨hU,hE,hBackE⟩ |
    ⟨hU,hE,hBackE⟩ | ⟨hU,hE,hBackE⟩ | ⟨hU,hE,hBackE⟩
  · have hOffset := one_balance_offset (a w) beta (carry a (w+1))
      (e w) 0 hE hBalance
    rw [Nat.zero_add] at hOffset
    have hA := zero_base_cases (a w) alpha delta beta (carry a (w+1))
      (ha.2.2.1 w hwA) hAlpha hDelta hABack hALowRecurrence hOffset
    rcases hA with ⟨hAZero,hBackZero,hLowZero⟩ |
      ⟨hANine,hBackOne,hLowOne,hAlphaOne,hInnerOne⟩
    · exact Or.inl ⟨hU,hE,hBackE,next_low_exact e w 1 0 hE hELow,
        hAZero,hBackZero,hLowZero⟩
    · have hOld : a v=10 := by rw [hAPrevious,hAlphaOne]
      exact Or.inr (Or.inl ⟨hU,hE,hBackE,next_low_exact e w 1 0 hE hELow,
        hANine,hBackOne,hLowOne,hAlphaOne,hInnerOne,hOld⟩)
  · have hOffset := one_balance_offset (a w) beta (carry a (w+1))
      (e w) 9 hE hBalance
    have hA := nine_base_cases (a w) alpha delta beta (carry a (w+1))
      (ha.2.2.1 w hwA) hAlpha hDelta hABack hALowRecurrence hOffset
    rcases hA with ⟨hANine,hBackZero,hLowZero,hAlphaZero,hInnerZero⟩ |
      ⟨hAEighteen,hBackOne,hLowOne⟩
    · have hOld : a v=1 := by rw [hAPrevious,hAlphaZero]
      exact Or.inr (Or.inr (Or.inl ⟨hU,hE,hBackE,next_low_exact e w 10 0 hE hELow,
        hANine,hBackZero,hLowZero,hAlphaZero,hInnerZero,hOld⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hU,hE,hBackE,next_low_exact e w 10 0 hE hELow,
        hAEighteen,hBackOne,hLowOne⟩)))
  · have hOffset := one_balance_offset (a w) beta (carry a (w+1))
      (e w) 3 hE hBalance
    have hA := incoming_a_base (a w) alpha delta beta (carry a (w+1)) 3
      (ha.2.2.1 w hwA) hAlpha hDelta (by decide) (by decide)
      hABack hALowRecurrence hOffset
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hU,hE,hBackE,next_low_exact e w 4 0 hE hELow,hA.1,hA.2⟩))))
  · have hOffset := one_balance_offset (a w) beta (carry a (w+1))
      (e w) 4 hE hBalance
    have hA := incoming_a_base (a w) alpha delta beta (carry a (w+1)) 4
      (ha.2.2.1 w hwA) hAlpha hDelta (by decide) (by decide)
      hABack hALowRecurrence hOffset
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hU,hE,hBackE,next_low_exact e w 5 0 hE hELow,hA.1,hA.2⟩)))))
  · have hOffset := one_balance_offset (a w) beta (carry a (w+1))
      (e w) 5 hE hBalance
    have hA := incoming_a_base (a w) alpha delta beta (carry a (w+1)) 5
      (ha.2.2.1 w hwA) hAlpha hDelta (by decide) (by decide)
      hABack hALowRecurrence hOffset
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hU,hE,hBackE,next_low_exact e w 6 0 hE hELow,hA.1,hA.2⟩))))))

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming.actual_reflected_mirrored_nine_rows
#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming.physical_eight_one_incoming_rows
end P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming
