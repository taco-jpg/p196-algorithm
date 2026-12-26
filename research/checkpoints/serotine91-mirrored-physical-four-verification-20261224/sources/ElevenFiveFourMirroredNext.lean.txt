import P196.Direct196Nongrowth.QNineCarryLocalControl

/-! SAME incoming continuation at the next mirrored-nine column. Five correlated
families retain the actual A/E producers. The twelve arm bounds the SAME selected
exit using the exact existing scalar exclusion with variable-index transport.
No period, repeated state, or whole-word realization is asserted. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredNext
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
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

private theorem growth_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hg : carry q L = 1) :
    nextColumns q L i + 10*(carry q (i+1)+carry q (L-(i-1))) =
      q i+q (i-1)+carry q i+carry q (L-i) := by
  have he := next_column_overflow_interior q L i hi0 hi hq.2.2.2.1 hg
  have hind : L-i+1 = L-(i-1) := by omega
  simpa only [hind] using he

private theorem growth_digit_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 0<i) (hi : i<L)
    (hg : carry q L=1) :
    nextColumns q L i+10*carry q (L-(i-1)) =
      output q i+q (i-1)+carry q (L-i) := by
  have he := growth_equation q L i hq hi0 hi hg
  have hm : output q i+10*carry q (i+1)=q i+carry q i := by
    change (q i+carry q i)%10+10*((q i+carry q i)/10)=q i+carry q i
    omega
  omega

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

private theorem incoming_scalar_exclusion
    (e14 e15 l15 b14 b15 b16 o16 : Nat)
    (he14 : e14≤13) (he15 : e15≤18)
    (hb14 : b14≤1) (hb15 : b15≤1)
    (hl15 : l15=e14/10) (hB14 : b14=(e14+b15)/10)
    (h14 : 12=e14%10+8+b14)
    (h15 : 3+10*b14=(e15+l15)%10+e14+b15)
    (h16 : 3+10*b15=o16+e15+b16) : False := by
  have hCases : b14=0 ∨ b14=1 := by omega
  rcases hCases with hZero | hOne
  · have hE14 : e14=4 := by omega
    omega
  · have hE14 : e14=13 := by omega
    have hL15 : l15=1 := by omega
    have hB15 : b15=0 := by omega
    have hE15 : e15=9 := by omega
    omega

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

private theorem zero_low_to_fourteen (x eta c : Nat)
    (heta : eta≤1) (hb : 0=(x+eta)/10)
    (hc : c=x/10) (hEq : 14+10*c=2*x+eta) :
    x=7 ∧ eta=0 := by
  have hxNine : x≤9 := by omega
  have hcZero : c=0 := by omega
  omega

private theorem zero_back_one_low_output (x eta c v : Nat)
    (heta : eta≤1) (hb : 0=(x+eta)/10)
    (hc : c=(x+1)/10) (hEq : v+10*c=2*x+1+eta)
    (hv : v=4 ∨ v=7) :
    (v=4 → x=1 ∧ eta=1) ∧ (v=7 → x=3 ∧ eta=0) := by
  have hxNine : x≤9 := by omega
  have hxEight : x≤8 := by
    by_cases h : x=9
    · have he : eta=0 := by omega
      have hcOne : c=1 := by omega
      rcases hv with hv4 | hv7 <;> omega
    · omega
  have hcZero : c=0 := by omega
  constructor
  · intro hv4
    omega
  · intro hv7
    omega

private theorem zero_back_zero_low_seven (x eta c : Nat)
    (heta : eta≤1) (hb : 0=(x+eta)/10)
    (hc : c=x/10) (hEq : 7+10*c=2*x+eta) :
    x=3 ∧ eta=1 := by
  have hxNine : x≤9 := by omega
  have hcZero : c=0 := by omega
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

private theorem incoming_next_a_profile
    (a e gamma alpha back lowNext : Nat)
    (ha : a≤18) (hg : gamma≤1) (halpha : alpha≤1)
    (hBack : back=(a+alpha)/10) (hLow : lowNext=(a+gamma)/10)
    (hEq : a+back+3=e+10*lowNext)
    (hE : e=4 ∨ e=5 ∨ e=6 ∨ e=10 ∨ e=13) :
    back≤1 ∧
    (e≠13 → a+3=e+9*back ∧ lowNext=back) ∧
    (e=13 → gamma=0 ∧ a=9 ∧ back=1 ∧ alpha=1 ∧ lowNext=0) := by
  have hb : back≤1 := by omega
  refine ⟨hb,?_,?_⟩
  · intro hNot13
    by_cases haSmall : a≤8
    · have hb0 : back=0 := by omega
      have hl0 : lowNext=0 := by omega
      omega
    · by_cases haNine : a=9
      · rcases hE with h4 | h5 | h6 | h10 | h13 <;> omega
      · have hb1 : back=1 := by omega
        have hl1 : lowNext=1 := by omega
        omega
  · intro he13
    by_cases haSmall : a≤8
    · have hb0 : back=0 := by omega
      have hl0 : lowNext=0 := by omega
      omega
    · by_cases haNine : a=9
      · omega
      · have hb1 : back=1 := by omega
        have hl1 : lowNext=1 := by omega
        omega

def MirroredInletFourRows (u : Nat → Nat) (L p : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let eta := carry u (L-(p+1))
  let theta := carry T (L-(p+1))
  let phi := carry R (L-(p+1))
  (u p=9 ∧ T p=9 ∧ R p=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧
    carry u (p+1)=0 ∧ carry T (p+1)=1 ∧ carry R (p+1)=0) ∨
  (u p=12 ∧ T p=4 ∧ R p=9 ∧ eta=0 ∧ theta=0 ∧ phi=1 ∧
    carry u (p+1)=1 ∧ carry T (p+1)=0 ∧ carry R (p+1)=0) ∨
  (u p=13 ∧ T p=6 ∧ R p=14 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧
    carry u (p+1)=1 ∧ carry T (p+1)=0 ∧ carry R (p+1)=1) ∨
  (u p=14 ∧ T p=9 ∧ R p=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧
    carry u (p+1)=1 ∧ carry T (p+1)=1 ∧ carry R (p+1)=0)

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

private theorem after_twelve_point
    (u : Nat → Nat) (L q : Nat) (hu : Admissible L u) (hq : q<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u q=1) (hUB : carry u (L-q)=0)
    (hTL : carry (nextColumns u L) q=0)
    (hTB : carry (nextColumns u L) (L-q)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) q=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-q)=1)
    (hQ9 : nextColumns (nextColumns (nextColumns u L) L) L q=9) :
    let T := nextColumns u L
    let R := nextColumns T L
    (u q=1 ∨ u q=3) ∧
    (u q=3 → carry u (q+1)=0 ∧ carry u (L-(q+1))=0 ∧
      carry T (q+1)=0 ∧ carry T (L-(q+1))=0 ∧
      carry R (q+1)=1 ∧ carry R (L-(q+1))=1) := by
  let T := nextColumns u L
  let R := nextColumns T L
  let eta := carry u (L-(q+1))
  let theta := carry T (L-(q+1))
  let phi := carry R (L-(q+1))
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change carry T q=0 at hTL
  change carry T (L-q)=0 at hTB
  change carry R q=0 at hRL
  change carry R (L-q)=1 at hRB
  change nextColumns R L q=9 at hQ9
  have wU : nextWidth u L=L := by simp [nextWidth,hU0]
  have adT : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have wT : nextWidth T L=L := by simp [nextWidth,hT0]
  have adR : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L adT
  have he : eta≤1 := carry_bounded u L hu.2.2.1 (L-(q+1)) (Nat.sub_le _ _)
  have ht : theta≤1 := carry_bounded T L adT.2.2.1 (L-(q+1)) (Nat.sub_le _ _)
  have uBack := reflected_carry u L q hu hq
  rw [hUB] at uBack
  change 0=(u q+eta)/10 at uBack
  have uLow : carry u (q+1)=(u q+1)/10 := by
    change (u q+carry u q)/10=(u q+1)/10
    rw [hUL]
  have uEq := nongrowth_equation u L q hu hq hU0
  change T q+10*(carry u (q+1)+carry u (L-q))=
    2*u q+carry u q+eta at uEq
  rw [hUB,hUL,Nat.add_zero] at uEq
  have rCases := QNineCarryLocalControl.nongrowth_nine_carry_profile R L q adR hq hR0 hQ9
  rcases rCases with r4 | r9 | r14
  · have hbad := r4.2.2.2
    rw [hRB] at hbad
    omega
  · have tCases := QNineCarryLocalControl.nongrowth_nine_carry_profile T L q adT hq hT0 r9.1
    rcases tCases with t4 | t9 | t14
    · have huCase := zero_back_one_low_output (u q) eta (carry u (q+1)) (T q)
        he uBack uLow uEq (Or.inl t4.1)
      have huOne := (huCase.1 t4.1).1
      refine ⟨Or.inl huOne,?_⟩
      intro huThree
      omega
    · have hSum := t9.2.1
      rw [hTL,Nat.zero_add] at hSum
      have hBack := t9.2.2.2
      rw [hTB] at hBack
      change theta=1 at hSum
      change 0=theta at hBack
      omega
    · have hbad := t14.2.2.2
      rw [hTB] at hbad
      omega
  · have hPhi : phi=1 := by
      have h := r14.2.1
      rw [hRL,Nat.zero_add] at h
      exact h
    have tBack := reflected_carry T L q adT hq
    rw [hTB] at tBack
    change 0=(T q+theta)/10 at tBack
    have tLow : carry T (q+1)=T q/10 := by
      change (T q+carry T q)/10=T q/10
      rw [hTL,Nat.add_zero]
    have tEq := nongrowth_equation T L q adT hq hT0
    change R q+10*(carry T (q+1)+carry T (L-q))=
      2*T q+carry T q+theta at tEq
    rw [r14.1,hTB,hTL,Nat.add_zero] at tEq
    obtain ⟨htSeven,htZero⟩ := zero_low_to_fourteen (T q) theta (carry T (q+1))
      ht tBack tLow tEq
    have huCase := zero_back_one_low_output (u q) eta (carry u (q+1)) (T q)
      he uBack uLow uEq (Or.inr htSeven)
    obtain ⟨huThree,heZero⟩ := huCase.2 htSeven
    refine ⟨Or.inr huThree,?_⟩
    intro _h
    exact ⟨next_low_exact u q 3 1 huThree hUL,heZero,
      next_low_exact T q 7 0 htSeven hTL,htZero,
      next_low_exact R q 14 0 r14.1 hRL,hPhi⟩

private theorem after_three_point
    (u : Nat → Nat) (L q : Nat) (hu : Admissible L u) (hq : q<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u q=0) (hUB : carry u (L-q)=0)
    (hTL : carry (nextColumns u L) q=0)
    (hTB : carry (nextColumns u L) (L-q)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) q=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-q)=1)
    (hQ9 : nextColumns (nextColumns (nextColumns u L) L) L q=9) :
    u q=3 := by
  let T := nextColumns u L
  let R := nextColumns T L
  let eta := carry u (L-(q+1))
  let theta := carry T (L-(q+1))
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change carry T q=0 at hTL
  change carry T (L-q)=0 at hTB
  change carry R q=1 at hRL
  change carry R (L-q)=1 at hRB
  change nextColumns R L q=9 at hQ9
  have wU : nextWidth u L=L := by simp [nextWidth,hU0]
  have adT : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have wT : nextWidth T L=L := by simp [nextWidth,hT0]
  have adR : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L adT
  have he : eta≤1 := carry_bounded u L hu.2.2.1 (L-(q+1)) (Nat.sub_le _ _)
  have ht : theta≤1 := carry_bounded T L adT.2.2.1 (L-(q+1)) (Nat.sub_le _ _)
  have rCases := QNineCarryLocalControl.nongrowth_nine_carry_profile R L q adR hq hR0 hQ9
  have hRFourteen : R q=14 := by
    rcases rCases with r4 | r9 | r14
    · have hbad := r4.2.2.2
      rw [hRB] at hbad
      omega
    · have hSum := r9.2.1
      rw [hRL] at hSum
      have hBack := r9.2.2.2
      rw [hRB] at hBack
      omega
    · exact r14.1
  have tBack := reflected_carry T L q adT hq
  rw [hTB] at tBack
  change 0=(T q+theta)/10 at tBack
  have tLow : carry T (q+1)=T q/10 := by
    change (T q+carry T q)/10=T q/10
    rw [hTL,Nat.add_zero]
  have tEq := nongrowth_equation T L q adT hq hT0
  change R q+10*(carry T (q+1)+carry T (L-q))=
    2*T q+carry T q+theta at tEq
  rw [hRFourteen,hTB,hTL,Nat.add_zero] at tEq
  obtain ⟨htSeven,_htZero⟩ := zero_low_to_fourteen (T q) theta (carry T (q+1))
    ht tBack tLow tEq
  have uBack := reflected_carry u L q hu hq
  rw [hUB] at uBack
  change 0=(u q+eta)/10 at uBack
  have uLow : carry u (q+1)=u q/10 := by
    change (u q+carry u q)/10=u q/10
    rw [hUL,Nat.add_zero]
  have uEq := nongrowth_equation u L q hu hq hU0
  change T q+10*(carry u (q+1)+carry u (L-q))=
    2*u q+carry u q+eta at uEq
  rw [htSeven,hUB,hUL,Nat.add_zero] at uEq
  exact (zero_back_zero_low_seven (u q) eta (carry u (q+1))
    he uBack uLow uEq).1

private theorem variable_eight_twelve_three_three_impossible
    (e : Nat → Nat) (E p : Nat) (he : Admissible E e)
    (hp0 : 1≤p) (hroom : p+2<E) (hg : carry e E=1)
    (hPrevious : e (p-1)=8) (hLow : carry e p=0)
    (hBackPrevious : carry e (E-(p-1))=0) (hAtBound : e p≤13)
    (hU0 : nextColumns e E p=12)
    (hU1 : nextColumns e E (p+1)=3)
    (hU2 : nextColumns e E ((p+1)+1)=3) : False := by
  have h0 := growth_digit_equation e E p he (by omega) (by omega) hg
  have h1 := growth_digit_equation e E (p+1) he (by omega) (by omega) hg
  have h2 := growth_digit_equation e E ((p+1)+1) he (by omega) (by omega) hg
  have index1 : (p+1)-1=p := Nat.add_sub_cancel p 1
  have index2 : ((p+1)+1)-1=p+1 := Nat.add_sub_cancel (p+1) 1
  rw [index1] at h1
  rw [index2] at h2
  have hLow1 : carry e (p+1)=e p/10 := by
    change (e p+carry e p)/10=e p/10
    rw [hLow,Nat.add_zero]
  have hRef := reflected_carry e E p he (by omega)
  have hB0 : carry e (E-p)≤1 :=
    carry_bounded e E he.2.2.1 (E-p) (Nat.sub_le _ _)
  have hB1 : carry e (E-(p+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(p+1)) (Nat.sub_le _ _)
  have hE1 : e (p+1)≤18 := he.2.2.1 (p+1) (by omega)
  rw [hU0,hBackPrevious,hPrevious] at h0
  rw [hU1] at h1
  rw [hU2] at h2
  have h0' : 12=e p%10+8+carry e (E-p) := by
    change 12+10*0=(e p+carry e p)%10+8+carry e (E-p) at h0
    rw [hLow] at h0
    simpa only [Nat.add_zero,Nat.mul_zero] using h0
  change 3+10*carry e (E-p)=
    (e (p+1)+carry e (p+1))%10+e p+carry e (E-(p+1)) at h1
  exact incoming_scalar_exclusion (e p) (e (p+1)) (carry e (p+1))
    (carry e (E-p)) (carry e (E-(p+1))) (carry e (E-((p+1)+1)))
    (output e ((p+1)+1)) hAtBound hE1 hB0 hB1 hLow1 hRef h0' h1 h2

theorem physical_mirrored_incoming_next_profile
    (a e u : Nat → Nat) (A E L k : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ p, p<E → nextColumns a A p=e p)
    (heu : ∀ p, p<L → nextColumns e E p=u p)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hRoom : k+1<A)
    (hEPrevious : e k=8) (hEBack : carry e (E-k)=0)
    (hELow : carry e (k+1)=0)
    (hAPrevious : a k=3+9*carry a (A-k))
    (hALow : carry a (k+1)=carry a (A-k))
    (hUL : carry u (k+1)=0) (hUB : carry u (L-(k+1))=1)
    (hTL : carry (nextColumns u L) (k+1)=1)
    (hTB : carry (nextColumns u L) (L-(k+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (k+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(k+1))=1)
    (hQ9 : nextColumns (nextColumns (nextColumns u L) L) L (k+1)=9) :
    let p := k+1
    let Q := nextColumns (nextColumns (nextColumns u L) L) L
    let gamma := carry a (A-k)
    let back := carry a (A-p)
    Q p=9 ∧ MirroredInletFourRows u L p ∧
    2≤e p ∧ e p≤13 ∧ back≤1 ∧ gamma≤1 ∧ (a k=3 ∨ a k=12) ∧
    ((u p=9 ∧ e p=10 ∧ a p=7+9*back ∧ carry a (p+1)=back ∧
        carry e (E-p)=1 ∧ carry e (p+1)=1) ∨
     (u p=12 ∧ e p=4 ∧ a p=1+9*back ∧ carry a (p+1)=back ∧
        carry e (E-p)=0 ∧ carry e (p+1)=0) ∨
     (u p=12 ∧ e p=13 ∧ a p=9 ∧ back=1 ∧ carry a (p+1)=0 ∧
        carry a (A-(p+1))=1 ∧ gamma=0 ∧ a k=3 ∧
        carry e (E-p)=1 ∧ carry e (p+1)=1) ∨
     (u p=13 ∧ e p=5 ∧ a p=2+9*back ∧ carry a (p+1)=back ∧
        carry e (E-p)=0 ∧ carry e (p+1)=0) ∨
     (u p=14 ∧ e p=6 ∧ a p=3+9*back ∧ carry a (p+1)=back ∧
        carry e (E-p)=0 ∧ carry e (p+1)=0)) := by
  let p := k+1
  let Q := nextColumns (nextColumns (nextColumns u L) L) L
  let gamma := carry a (A-k)
  let back := carry a (A-p)
  have hp0 : 0<p := Nat.zero_lt_succ k
  have hpA : p<A := hRoom
  have hpE : p<E := by dsimp [p]; omega
  have hpL : p<L := by dsimp [p]; omega
  have hPrev : p-1=k := Nat.add_sub_cancel k 1
  have hRows := actual_four_rows u L p hu hpL hU0 hT0 hR0
    hUL hUB hTL hTB hRL hRB hQ9
  have hUCover : u p=9 ∨ u p=12 ∨ u p=13 ∨ u p=14 := by
    rcases hRows with h9 | h12 | h13 | h14
    · exact Or.inl h9.1
    · exact Or.inr (Or.inl h12.1)
    · exact Or.inr (Or.inr (Or.inl h13.1))
    · exact Or.inr (Or.inr (Or.inr h14.1))
  have hEBits : carry e (E-(p+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(p+1)) (Nat.sub_le _ _)
  have hERef := reflected_carry e E p he hpE
  have hEg := growth_digit_equation e E p he hp0 hpE heg
  rw [hPrev,heu p hpL,hEPrevious,hEBack,Nat.mul_zero,Nat.add_zero] at hEg
  change u p=(e p+carry e p)%10+8+carry e (E-p) at hEg
  rw [hELow,Nat.add_zero] at hEg
  have hGamma : gamma≤1 := carry_bounded a A ha.2.2.1 (A-k) (Nat.sub_le _ _)
  have hABit : back≤1 := carry_bounded a A ha.2.2.1 (A-p) (Nat.sub_le _ _)
  have hAOut := output_bounded a p
  have hAg := growth_digit_equation a A p ha hp0 hpA hag
  rw [hPrev,hae p hpE,hAPrevious] at hAg
  have hAIdentity : e p+gamma=output a p+3+back := by
    change e p+10*gamma=output a p+(3+9*gamma)+back at hAg
    omega
  have heLower : 2≤e p := by omega
  have heUpper : e p≤13 := by omega
  have hECases := incoming_next_e_cases (e p) (u p) (carry e (E-p))
    (carry e (E-(p+1))) heLower heUpper hEBits hERef hEg hUCover
  have hECover : e p=4 ∨ e p=5 ∨ e p=6 ∨ e p=10 ∨ e p=13 := by
    rcases hECases with h10 | h4 | h13 | h5 | h6
    · exact Or.inr (Or.inr (Or.inr (Or.inl h10.2.1)))
    · exact Or.inl h4.2.1
    · exact Or.inr (Or.inr (Or.inr (Or.inr h13.2.1)))
    · exact Or.inr (Or.inl h5.2.1)
    · exact Or.inr (Or.inr (Or.inl h6.2.1))
  have hAColumn := column_equation a p
  rw [hALow] at hAColumn
  change output a p+10*carry a (p+1)=a p+gamma at hAColumn
  have hBalance : a p+back+3=e p+10*carry a (p+1) := by omega
  have hAInner : carry a (A-(p+1))≤1 :=
    carry_bounded a A ha.2.2.1 (A-(p+1)) (Nat.sub_le _ _)
  have hARef := reflected_carry a A p ha hpA
  have hALowNext : carry a (p+1)=(a p+gamma)/10 := by
    change (a p+carry a p)/10=(a p+gamma)/10
    rw [hALow]
  have hAProfile := incoming_next_a_profile (a p) (e p) gamma
    (carry a (A-(p+1))) back (carry a (p+1))
    (ha.2.2.1 p hpA) hGamma hAInner hARef hALowNext hBalance hECover
  have hOldAliases : a k=3 ∨ a k=12 := by
    change a k=3+9*gamma at hAPrevious
    omega
  refine ⟨hQ9,hRows,heLower,heUpper,hABit,hGamma,hOldAliases,?_⟩
  rcases hECases with h10 | h4 | h13 | h5 | h6
  · have hCaseValue : e p=10 := h10.2.1
    have hNot : e p≠13 := by omega
    obtain ⟨hValue,hLow⟩ := hAProfile.2.1 hNot
    have haValue : a p=7+9*back := by omega
    exact Or.inl ⟨h10.1,h10.2.1,haValue,hLow,h10.2.2,
      next_low_exact e p 10 0 h10.2.1 hELow⟩
  · have hCaseValue : e p=4 := h4.2.1
    have hNot : e p≠13 := by omega
    obtain ⟨hValue,hLow⟩ := hAProfile.2.1 hNot
    have haValue : a p=1+9*back := by omega
    exact Or.inr (Or.inl ⟨h4.1,h4.2.1,haValue,hLow,h4.2.2,
      next_low_exact e p 4 0 h4.2.1 hELow⟩)
  · obtain ⟨hGammaZero,haNine,hBackOne,hInnerOne,hLowZero⟩ := hAProfile.2.2 h13.2.1
    have hOldThree : a k=3 := by
      change a k=3+9*gamma at hAPrevious
      simpa only [hGammaZero,Nat.mul_zero,Nat.add_zero] using hAPrevious
    exact Or.inr (Or.inr (Or.inl ⟨h13.1,h13.2.1,haNine,hBackOne,hLowZero,
      hInnerOne,hGammaZero,hOldThree,h13.2.2,
      next_low_exact e p 13 0 h13.2.1 hELow⟩))
  · have hCaseValue : e p=5 := h5.2.1
    have hNot : e p≠13 := by omega
    obtain ⟨hValue,hLow⟩ := hAProfile.2.1 hNot
    have haValue : a p=2+9*back := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h5.1,h5.2.1,haValue,hLow,h5.2.2,
      next_low_exact e p 5 0 h5.2.1 hELow⟩)))
  · have hCaseValue : e p=6 := h6.2.1
    have hNot : e p≠13 := by omega
    obtain ⟨hValue,hLow⟩ := hAProfile.2.1 hNot
    have haValue : a p=3+9*back := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h6.1,h6.2.1,haValue,hLow,h6.2.2,
      next_low_exact e p 6 0 h6.2.1 hELow⟩)))


theorem physical_mirrored_twelve_exit_bound
    (e u : Nat → Nat) (E L p t : Nat)
    (he : Admissible E e) (hu : Admissible L u) (hEL : L=E+1)
    (heg : carry e E=1)
    (heu : ∀ r, r<L → nextColumns e E r=u r)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hp0 : 1≤p) (hRoom : p+2<E)
    (hPrevious : e (p-1)=8) (hELow : carry e p=0)
    (hEBackPrevious : carry e (E-(p-1))=0)
    (hEAliases : (e p=4 ∧ carry e (E-p)=0) ∨
      (e p=13 ∧ carry e (E-p)=1))
    (hUTwelve : u p=12)
    (hUL : carry u p=0) (hUB : carry u (L-p)=1)
    (hTL : carry (nextColumns u L) p=1)
    (hTB : carry (nextColumns u L) (L-p)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) p=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-p)=1)
    (hBefore : p<t)
    (hNine : ∀ r, p≤r → r<t →
      nextColumns (nextColumns (nextColumns u L) L) L r=9) :
    t≤p+2 ∧ (e p=4 → t=p+1) := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let q := p+1
  let r := q+1
  have hpL : p<L := by omega
  have hqE : q<E := by dsimp [q]; omega
  have hqL : q<L := by dsimp [q]; omega
  have hrL : r<L := by dsimp [r,q]; omega
  have hq0 : 0<q := Nat.zero_lt_succ p
  have indexQ : q-1=p := Nat.add_sub_cancel p 1
  have hQp : Q p=9 := hNine p (Nat.le_refl p) hBefore
  have hRows := actual_four_rows u L p hu hpL hU0 hT0 hR0
    hUL hUB hTL hTB hRL hRB hQp
  have hRowTwelve :
      T p=4 ∧ R p=9 ∧ carry u (L-(p+1))=0 ∧
      carry T (L-(p+1))=0 ∧ carry R (L-(p+1))=1 ∧
      carry u (p+1)=1 ∧ carry T (p+1)=0 ∧ carry R (p+1)=0 := by
    rcases hRows with h9 | h12 | h13 | h14
    · have h := h9.1
      omega
    · exact h12.2
    · have h := h13.1
      omega
    · have h := h14.1
      omega
  obtain ⟨_hT4,_hR9,hUBq,hTBq,hRBq,hULq,hTLq,hRLq⟩ := hRowTwelve
  have hGrowQ := growth_digit_equation e E q he hq0 hqE heg
  rw [indexQ,heu q hqL] at hGrowQ
  have hULowerQ : 3≤u q := by
    rcases hEAliases with h4 | h13
    · rw [h4.1,h4.2] at hGrowQ
      omega
    · rw [h13.1,h13.2] at hGrowQ
      omega
  have hAtQ : q<t →
      u q=3 ∧ carry u (q+1)=0 ∧ carry u (L-(q+1))=0 ∧
      carry T (q+1)=0 ∧ carry T (L-(q+1))=0 ∧
      carry R (q+1)=1 ∧ carry R (L-(q+1))=1 := by
    intro hqt
    have hQq : Q q=9 := hNine q (by dsimp [q]; omega) hqt
    have hNext := after_twelve_point u L q hu hqL hU0 hT0 hR0
      hULq hUBq hTLq hTBq hRLq hRBq hQq
    have hThree : u q=3 := by
      rcases hNext.1 with hOne | hThree
      · omega
      · exact hThree
    exact ⟨hThree,hNext.2 hThree⟩
  have hAtBound : e p≤13 := by
    rcases hEAliases with ⟨h4,_hBack4⟩ | ⟨h13,_hBack13⟩ <;> omega
  have hBound : t≤p+2 := by
    by_cases h : t≤p+2
    · exact h
    · have hqt : q<t := by dsimp [q]; omega
      have hrt : r<t := by dsimp [r,q]; omega
      obtain ⟨hUq,hULr,hUBr,hTLr,hTBr,hRLr,hRBr⟩ := hAtQ hqt
      have hQr : Q r=9 := hNine r (by dsimp [r,q]; omega) hrt
      have hUr := after_three_point u L r hu hrL hU0 hT0 hR0
        hULr hUBr hTLr hTBr hRLr hRBr hQr
      have hBad := variable_eight_twelve_three_three_impossible e E p he hp0 hRoom heg
        hPrevious hELow hEBackPrevious hAtBound
        ((heu p hpL).trans hUTwelve)
        ((heu q hqL).trans hUq)
        ((heu r hrL).trans hUr)
      exact False.elim hBad
  refine ⟨hBound,?_⟩
  intro hEFour
  by_cases hSame : t=p+1
  · exact hSame
  · have hqt : q<t := by dsimp [q]; omega
    have hUq := (hAtQ hqt).1
    have hEBack : carry e (E-p)=0 := by
      rcases hEAliases with h4 | h13
      · exact h4.2
      · have hEThirteen := h13.1
        omega
    rw [hEFour,hEBack] at hGrowQ
    omega


#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredNext.physical_mirrored_incoming_next_profile
#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredNext.physical_mirrored_twelve_exit_bound

end P196.Direct196Nongrowth.ElevenFiveFourMirroredNext
