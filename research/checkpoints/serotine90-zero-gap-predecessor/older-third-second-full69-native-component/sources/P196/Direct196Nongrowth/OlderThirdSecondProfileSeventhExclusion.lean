import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED.
The first endpoint is a common actual M-to-K-to-J-to-C column6 necessity.
The second endpoint, when present, excludes the second nongrowing M profile
with the future F5=15 carries by actual column7 equations. No M-back6 premise.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory DecimalZeroGap
namespace P196.Direct196Nongrowth.OlderThirdSecondProfileSeventhExclusion

private theorem ng_emission (q : Nat → Nat) (L i : Nat)
    (hng : carry q L = 0) :
    nextColumns q L i = output q i + backOutput q L i := by
  simp only [nextColumns, hng, if_true, columnSum, reflected, backOutput]

private theorem growing_emission_six (q : Nat → Nat) (L : Nat)
    (hL : 6 < L) (hg : carry q L = 1) :
    nextColumns q L 6 = output q 6 + backOutput q L 5 := by
  have he := folded_emission_overflow q L 6 hL hg
  have hi : L - 6 < L := by omega
  simp only [extended, if_pos hi] at he
  change nextColumns q L 6 = output q 6 + output q (L - 6) at he
  have hind : L - 6 = L - 1 - 5 := by omega
  simpa only [hind, backOutput] using he

private theorem growing_emission_seven (q : Nat → Nat) (L : Nat)
    (hL : 7 < L) (hg : carry q L = 1) :
    nextColumns q L 7 = output q 7 + backOutput q L 6 := by
  have he := folded_emission_overflow q L 7 hL hg
  have hi : L - 7 < L := by omega
  simp only [extended, if_pos hi] at he
  change nextColumns q L 7 = output q 7 + output q (L - 7) at he
  have hind : L - 7 = L - 1 - 6 := by omega
  simpa only [hind, backOutput] using he

private theorem low_bounds (q : Nat → Nat) (i : Nat) :
    10 * carry q (i+1) ≤ q i + carry q i ∧
    q i + carry q i ≤ 10 * carry q (i+1) + 9 := by
  have he := column_equation q i
  have ho := output_bounded q i
  omega

private theorem back_bounds (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    10 * backCarry q L i ≤ q i + backCarry q L (i+1) ∧
    q i + backCarry q L (i+1) ≤ 10 * backCarry q L i + 9 := by
  have he := back_column_equation q L i ha.2.2.2.1 hi
  have ho := output_bounded q (L-1-i)
  change backOutput q L i ≤ 9 at ho
  omega

private theorem ng_relation (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hng : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i+1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i+1) := by
  have ef := column_equation q i
  have eb := back_column_equation q L i ha.2.2.2.1 hi
  have ee := ng_emission q L i hng
  omega

private theorem back_five_bounds (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hRoom : 5 < L) :
    (q 5 ≤ 8 → carry q (L-5) = 0) ∧
    (10 ≤ q 5 → carry q (L-5) = 1) := by
  have hStep := (FoldedDecimal.folded_carry_transition q L 5 hRoom
    hq.2.2.2.1).2
  rw [show L-1-5 = L-6 by omega] at hStep
  have hCarry : carry q (L-6) ≤ 1 :=
    carry_bounded q L hq.2.2.1 (L-6) (Nat.sub_le _ _)
  have hBound : q 5 ≤ 18 := hq.2.2.1 5 hRoom
  constructor <;> intro h <;> omega


private theorem low_bit (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i ≤ L) : carry q i ≤ 1 :=
  carry_bounded q L hq.2.2.1 i hi

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L hq.2.2.1 (L-i) (Nat.sub_le _ _)

private theorem growing_relation_six (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 6 < L) (hg : carry q L=1) :
    nextColumns q L 6 + 10*(carry q 7 + backCarry q L 5) =
      q 6 + carry q 6 + q 5 + backCarry q L 6 := by
  have ef := column_equation q 6
  have eb := back_column_equation q L 5 hq.2.2.2.1 (by omega)
  have ee := growing_emission_six q L hL hg
  simp only [Nat.reduceAdd] at ef eb
  omega

private theorem growing_relation_seven (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 7 < L) (hg : carry q L=1) :
    nextColumns q L 7 + 10*(carry q 8 + backCarry q L 6) =
      q 7 + carry q 7 + q 6 + backCarry q L 7 := by
  have ef := column_equation q 7
  have eb := back_column_equation q L 6 hq.2.2.2.1 (by omega)
  have ee := growing_emission_seven q L hL hg
  simp only [Nat.reduceAdd] at ef eb
  omega

private theorem back_one_lower (q b : Nat)
    (hb : b ≤ 1) (h : 10 ≤ q+b) : 9 ≤ q := by omega

private theorem low_one_after_nine (q l : Nat)
    (hl : 9 ≤ q) (hu : q ≤ 18)
    (h : 10*l ≤ q+1 ∧ q+1 ≤ 10*l+9) : l=1 := by omega

private theorem back_nine_bit (b : Nat)
    (hb : b ≤ 1) (h : 10 ≤ 9+b) : b=1 := by omega

private theorem growing_fifteen_reduce (q l b k : Nat)
    (h : k+10*(l+1) = q+1+15+b) :
    k+10*l = q+6+b := by omega

private theorem twenty_zero (q : Nat) (h : q+20=20) : q=0 := by omega


private theorem growing_fifteen_window
    (q lo back inner out : Nat) (hq : q ≤ 18) (hb : inner ≤ 1)
    (hLow : 10*lo ≤ q+1 ∧ q+1 ≤ 10*lo+9)
    (hBack : 10*back ≤ q+inner ∧ q+inner ≤ 10*back+9)
    (hEq : out+10*lo = q+6+back) :
    out ≤ 15 ∧
    (out=14 →
      (q=8 ∧ back=0 ∧ lo=0) ∨
      (q=17 ∧ back=1 ∧ lo=1)) := by
  by_cases hSmall : q ≤ 8
  · have hLo : lo=0 := by omega
    have hB : back=0 := by omega
    refine ⟨by omega,?_⟩
    intro hOut
    exact Or.inl ⟨by omega,hB,hLo⟩
  · by_cases hNine : q=9
    · have hLo : lo=1 := by omega
      have hB : back ≤ 1 := by omega
      refine ⟨by omega,?_⟩
      intro hOut
      omega
    · have hTen : 10 ≤ q := by omega
      have hLo : lo=1 := by omega
      have hB : back=1 := by omega
      refine ⟨by omega,?_⟩
      intro hOut
      exact Or.inr ⟨by omega,hB,hLo⟩

private theorem fourteen_nine_corner
    (k j c bk bj lj : Nat)
    (hKUpper : k ≤ 15)
    (hJLower : 9 ≤ j) (hCLower : 9 ≤ c)
    (hBK : bk ≤ 1) (hBJ : bj ≤ 1)
    (hJBack : 10 ≤ j+bj)
    (hJLow : 10*lj ≤ j ∧ j ≤ 10*lj+9)
    (hKJ : j+20 = 2*k+1+bk)
    (hJC : c+10*(lj+1) = 2*j+bj) :
    k=14 ∧ j=9 ∧ c=9 ∧ bk=0 ∧ bj=1 ∧ lj=0 := by
  have hJUpper : j ≤ 12 := by omega
  by_cases hNine : j=9
  · have hLo : lj=0 := by omega
    have hBack : bj=1 := by omega
    exact ⟨by omega,hNine,by omega,by omega,hBack,hLo⟩
  · have hTen : 10 ≤ j := by omega
    have hLo : lj=1 := by omega
    omega

theorem physical_fifteen_forward_necessity
    (m k j c : Nat → Nat) (N : Nat)
    (hm : Admissible N m)
    (hk : Admissible (N+1) k)
    (hj : Admissible (N+1) j)
    (hc : Admissible (N+1) c)
    (hRoom : 6 < N)
    (hMGrow : carry m N=1)
    (hKZero : carry k (N+1)=0)
    (hJZero : carry j (N+1)=0)
    (hCZero : carry c (N+1)=0)
    (hMK : nextColumns m N 6=k 6)
    (hKJ : nextColumns k (N+1) 6=j 6)
    (hJC : nextColumns j (N+1) 6=c 6)
    (hM5 : m 5=15)
    (hMLow : carry m 6=1)
    (hKLow : carry k 6=1)
    (hJLow : carry j 6=0)
    (hCLow : carry c 6=1)
    (hKBack : backCarry k (N+1) 6=1)
    (hJBack : backCarry j (N+1) 6=1)
    (hCBack : backCarry c (N+1) 6=1) :
    k 6=14 ∧ j 6=9 ∧ c 6=9 ∧ nextColumns c (N+1) 6=0 ∧
    backCarry k (N+1) 7=0 ∧
    backCarry j (N+1) 7=1 ∧
    backCarry c (N+1) 7=1 ∧
    ((m 6=8 ∧ backCarry m N 6=0 ∧ carry m 7=0) ∨
     (m 6=17 ∧ backCarry m N 6=1 ∧ carry m 7=1)) := by
  have hSix : 6 < N+1 := by omega
  have hM6Bound : m 6 ≤ 18 := hm.2.2.1 6 hRoom
  have hM7Bit := back_bit m N 7 hm
  have hMBack5 : backCarry m N 5=1 :=
    (back_five_bounds m N hm (by omega)).2 (by omega)
  have hMLowBounds := low_bounds m 6
  rw [hMLow] at hMLowBounds
  have hMBackBounds := back_bounds m N 6 hm hRoom
  have hMG := growing_relation_six m N hm hRoom hMGrow
  rw [hMK,hMLow,hM5,hMBack5] at hMG
  have hMGReduced := growing_fifteen_reduce
    (m 6) (carry m 7) (backCarry m N 6) (k 6) hMG
  have hGrowWindow := growing_fifteen_window
    (m 6) (carry m 7) (backCarry m N 6) (backCarry m N 7) (k 6)
    hM6Bound hM7Bit hMLowBounds hMBackBounds hMGReduced
  have hK7Bit := back_bit k (N+1) 7 hk
  have hJ7Bit := back_bit j (N+1) 7 hj
  have hC7Bit := back_bit c (N+1) 7 hc
  have hKBackBounds := back_bounds k (N+1) 6 hk hSix
  have hJBackBounds := back_bounds j (N+1) 6 hj hSix
  have hCBackBounds := back_bounds c (N+1) 6 hc hSix
  rw [hKBack] at hKBackBounds
  rw [hJBack] at hJBackBounds
  rw [hCBack] at hCBackBounds
  have hKLower : 9 ≤ k 6 :=
    back_one_lower _ _ hK7Bit hKBackBounds.1
  have hJLower : 9 ≤ j 6 :=
    back_one_lower _ _ hJ7Bit hJBackBounds.1
  have hCLower : 9 ≤ c 6 :=
    back_one_lower _ _ hC7Bit hCBackBounds.1
  have hKLowBounds := low_bounds k 6
  have hJLowBounds := low_bounds j 6
  have hCLowBounds := low_bounds c 6
  rw [hKLow] at hKLowBounds
  rw [hJLow] at hJLowBounds
  rw [hCLow] at hCLowBounds
  have hKLow7 : carry k 7=1 :=
    low_one_after_nine (k 6) (carry k 7) hKLower
      (hk.2.2.1 6 hSix) hKLowBounds
  have hCLow7 : carry c 7=1 :=
    low_one_after_nine (c 6) (carry c 7) hCLower
      (hc.2.2.1 6 hSix) hCLowBounds
  have hKRelation := ng_relation k (N+1) 6 hk hSix hKZero
  have hJRelation := ng_relation j (N+1) 6 hj hSix hJZero
  rw [hKJ,hKLow,hKBack,hKLow7] at hKRelation
  rw [hJC,hJLow,hJBack] at hJRelation
  have hCorner := fourteen_nine_corner
    (k 6) (j 6) (c 6) (backCarry k (N+1) 7)
    (backCarry j (N+1) 7) (carry j 7)
    hGrowWindow.1 hJLower hCLower hK7Bit hJ7Bit
    hJBackBounds.1 hJLowBounds hKRelation hJRelation
  obtain ⟨hK14,hJ9,hC9,hKBack7,hJBack7,_hJLow7⟩ := hCorner
  have hCBack7 : backCarry c (N+1) 7=1 := by
    have hAt := hCBackBounds.1
    rw [hC9] at hAt
    exact back_nine_bit _ hC7Bit hAt
  have hCRelation := ng_relation c (N+1) 6 hc hSix hCZero
  rw [hC9,hCLow,hCBack,hCLow7,hCBack7] at hCRelation
  have hCNext : nextColumns c (N+1) 6=0 :=
    twenty_zero _ hCRelation
  exact ⟨hK14,hJ9,hC9,hCNext,hKBack7,hJBack7,hCBack7,hGrowWindow.2 hK14⟩

#print axioms physical_fifteen_forward_necessity


private theorem six_prefix_carries (q : Nat → Nat) (p : List Nat)
    (h : [q 0,q 1,q 2,q 3,q 4,q 5]=p) :
    q 5=p[5]! ∧
    carry q 5=carry (fun i => p[i]!) 5 ∧
    carry q 6=carry (fun i => p[i]!) 6 := by
  have hEq : ∀ i, i<6 → q i=p[i]! := by
    intro i hi
    have hCases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
    rcases hCases with h0 | h1 | h2 | h3 | h4 | h5
    · subst i
      exact congrArg (fun z : List Nat => z[0]!) h
    · subst i
      exact congrArg (fun z : List Nat => z[1]!) h
    · subst i
      exact congrArg (fun z : List Nat => z[2]!) h
    · subst i
      exact congrArg (fun z : List Nat => z[3]!) h
    · subst i
      exact congrArg (fun z : List Nat => z[4]!) h
    · subst i
      exact congrArg (fun z : List Nat => z[5]!) h
  exact ⟨hEq 5 (by decide),
    carry_congr_upto q (fun i => p[i]!) 6 hEq 5 (by decide),
    carry_congr_upto q (fun i => p[i]!) 6 hEq 6 (by decide)⟩

private theorem five_back_constants (b : Nat) :
    (23=22+b → b=1) ∧
    (7=7+b → b=0) ∧
    (15=14+b → b=1) ∧
    (26=25+b → b=1) ∧
    (13=12+b → b=1) := by omega

private theorem zero_low_below_ten (q l : Nat)
    (hq : q ≤ 9) (hl : 10*l ≤ q ∧ q ≤ 10*l+9) : l=0 := by omega

private theorem upstream_three_cases
    (w v s m bw bv bs ls : Nat)
    (hS : s ≤ 18)
    (hBW : bw ≤ 1) (hBV : bv ≤ 1) (hBS : bs ≤ 1)
    (hBack : 10 ≤ s+bs)
    (hLow : 10*ls ≤ s ∧ s ≤ 10*ls+9)
    (hWV : v+20=2*w+1+bw)
    (hVS : s=2*v+bv)
    (hSM : m+10*(ls+1)=2*s+bs)
    (hM : m=8 ∨ m=17) :
    (w=13 ∧ v=7 ∧ s=14 ∧ m=8 ∧ bw=0 ∧ bv=0 ∧ bs=0 ∧ ls=1) ∨
    (w=14 ∧ v=9 ∧ s=18 ∧ m=17 ∧ bw=0 ∧ bv=0 ∧ bs=1 ∧ ls=1) := by
  have hNine : 9 ≤ s := by omega
  by_cases hEqNine : s=9
  · have hCarry : ls=0 := by omega
    rcases hM with hM | hM <;> omega
  · have hTen : 10 ≤ s := by omega
    have hCarry : ls=1 := by omega
    rcases hM with hEight | hSeventeen
    · exact Or.inl ⟨by omega,by omega,by omega,hEight,
        by omega,by omega,by omega,hCarry⟩
    · exact Or.inr ⟨by omega,by omega,by omega,hSeventeen,
        by omega,by omega,by omega,hCarry⟩

private theorem eight_seventeen_cuts (x : Nat → Nat) (T : Nat)
    (hx : Admissible T x) (hRoom : 6 < T) (h5 : x 5=8 ∨ x 5=17) :
    x 5=8+9*carry x 6 ∧ backCarry x T 5=carry x 6 := by
  have hl := low_bounds x 5
  change 10*carry x 6 ≤ x 5+carry x 5 ∧
    x 5+carry x 5 ≤ 10*carry x 6+9 at hl
  have hb := low_bit x T 5 hx (by omega)
  have hBack := back_five_bounds x T hx (by omega)
  rcases h5 with hEight | hSeventeen
  · have hLow : carry x 6=0 := by omega
    have hB : backCarry x T 5=0 := hBack.1 (by omega)
    exact ⟨by omega,hB.trans hLow.symm⟩
  · have hLow : carry x 6=1 := by omega
    have hB : backCarry x T 5=1 := hBack.2 (by omega)
    exact ⟨by omega,hB.trans hLow.symm⟩

private theorem growing_six_cancel (q low lo back w : Nat)
    (h : w+10*(lo+low)=q+low+(8+9*low)+back) :
    w+10*lo=q+8+back := by omega

private theorem emission_lower (a b c : Nat) (h : c=a+b) : b ≤ c := by omega

private theorem growing_seven_lower
    (q low lo back inner high w6 w7 : Nat)
    (hq : q ≤ 18) (hLowBit : low ≤ 1) (hInner : inner ≤ 1)
    (hHigh : high ≤ 9)
    (hLow : 10*lo ≤ q+low ∧ q+low ≤ 10*lo+9)
    (hBack : high+10*back=q+inner)
    (hSix : w6+10*lo=q+8+back)
    (hW6 : 13 ≤ w6 ∧ w6 ≤ 14)
    (hSeven : high ≤ w7) : w6 ≤ w7+9 := by
  by_cases hSmall : q ≤ 8
  · have hLo : lo=0 := by omega
    have hB : back=0 := by omega
    omega
  · by_cases hNine : q=9
    · have hLo : lo ≤ 1 := by omega
      have hB : back ≤ 1 := by omega
      omega
    · have hTen : 10 ≤ q := by omega
      have hLo : lo=1 := by omega
      have hB : back=1 := by omega
      omega

private theorem small_back_seven
    (w v bw bv lo : Nat)
    (hW : 4 ≤ w)
    (hWB : w+bw ≤ 9) (hVB : v+bv ≤ 9)
    (hLow : 10*lo ≤ w+1 ∧ w+1 ≤ 10*lo+9)
    (hWV : v+10*lo=2*w+1+bw) :
    v=9 ∧ bv=0 ∧ (w=4 ∨ w=9) := by
  by_cases hSmall : w ≤ 8
  · have hLo : lo=0 := by omega
    exact ⟨by omega,by omega,Or.inl (by omega)⟩
  · have hNine : w=9 := by omega
    have hLo : lo=1 := by omega
    exact ⟨by omega,by omega,Or.inr hNine⟩

private theorem two_nine_eighteen (s : Nat) (h : s=2*9+0) : s=18 := by omega

private theorem seventeen_or_eighteen (m b : Nat)
    (hb : b ≤ 1) (h : m+20=37+b) : 17 ≤ m ∧ m ≤ 18 := by omega

private theorem high_back_one (q b inner : Nat)
    (hl : 17 ≤ q) (hu : q ≤ 18) (hi : inner ≤ 1)
    (h : 10*b ≤ q+inner ∧ q+inner ≤ 10*b+9) : b=1 := by omega

private theorem final_growth_collision (k m b : Nat)
    (hm : 17 ≤ m)
    (hGrowth : k+20=m+1+17+1)
    (hBack : k+b ≤ 9) : False := by omega


private theorem selected_seventeen_cuts (m b l : Nat)
    (h : (m=8 ∧ b=0 ∧ l=0) ∨ (m=17 ∧ b=1 ∧ l=1))
    (hm : m=17) : b=1 ∧ l=1 := by
  rcases h with h | h
  · omega
  · exact h.2

private theorem lower_from_thirteen (w6 w7 : Nat)
    (h6 : 13 ≤ w6) (h : w6 ≤ w7+9) : 4 ≤ w7 := by omega

private theorem eighteen_small_impossible (b : Nat) (h : 18+b ≤ 9) : False := by omega


private theorem sum_upper_nine (q b : Nat) (h : q+b ≤ 9) : q ≤ 9 := by omega


theorem physical_second_profile_fifteen_impossible
    (x w v s m k j c : Nat → Nat) (T N : Nat)
    (hx : Admissible T x)
    (hw : Admissible N w) (hv : Admissible N v)
    (hs : Admissible N s) (hm : Admissible N m)
    (hk : Admissible (N+1) k) (hj : Admissible (N+1) j)
    (hc : Admissible (N+1) c)
    (hTN : N=T+1) (hRoom : 9 ≤ N)
    (hXGrow : carry x T=1)
    (hWZero : carry w N=0) (hVZero : carry v N=0)
    (hSZero : carry s N=0) (hMGrow : carry m N=1)
    (hKZero : carry k (N+1)=0)
    (hJZero : carry j (N+1)=0)
    (hCZero : carry c (N+1)=0)
    (hXW : ∀ i, i<N → nextColumns x T i=w i)
    (hWV : ∀ i, i<N → nextColumns w N i=v i)
    (hVS : ∀ i, i<N → nextColumns v N i=s i)
    (hSM : ∀ i, i<N → nextColumns s N i=m i)
    (hMK : ∀ i, i<N+1 → nextColumns m N i=k i)
    (hKJ : ∀ i, i<N+1 → nextColumns k (N+1) i=j i)
    (hJC : ∀ i, i<N+1 → nextColumns j (N+1) i=c i)
    (hX5 : x 5=8 ∨ x 5=17)
    (hW : [w 0,w 1,w 2,w 3,w 4,w 5]=[1,6,8,5,5,11])
    (hV : [v 0,v 1,v 2,v 3,v 4,v 5]=[2,12,16,10,11,3])
    (hS : [s 0,s 1,s 2,s 3,s 4,s 5]=[5,5,14,2,3,7])
    (hM : [m 0,m 1,m 2,m 3,m 4,m 5]=[10,11,8,5,6,15])
    (hK : [k 0,k 1,k 2,k 3,k 4,k 5]=[1,3,10,13,11,12])
    (hJ : [j 0,j 1,j 2,j 3,j 4,j 5]=[2,7,1,8,4,6])
    (hC : [c 0,c 1,c 2,c 3,c 4,c 5]=[4,14,2,16,8,13])
    (hCBack6 : backCarry c (N+1) 6=1) : False := by
  have hSix : 6<N := by omega
  have hSeven : 7<N := by omega
  have hXSix : 6<T := by omega
  have hXSeven : 7<T := by omega
  have hWData := six_prefix_carries w [1,6,8,5,5,11] hW
  change w 5=11 ∧ carry w 5=0 ∧ carry w 6=1 at hWData
  obtain ⟨hW5,hWLow5,hWLow6⟩ := hWData
  have hVData := six_prefix_carries v [2,12,16,10,11,3] hV
  change v 5=3 ∧ carry v 5=1 ∧ carry v 6=0 at hVData
  obtain ⟨hV5,hVLow5,hVLow6⟩ := hVData
  have hSData := six_prefix_carries s [5,5,14,2,3,7] hS
  change s 5=7 ∧ carry s 5=0 ∧ carry s 6=0 at hSData
  obtain ⟨hS5,hSLow5,hSLow6⟩ := hSData
  have hMData := six_prefix_carries m [10,11,8,5,6,15] hM
  change m 5=15 ∧ carry m 5=0 ∧ carry m 6=1 at hMData
  obtain ⟨hM5,hMLow5,hMLow6⟩ := hMData
  have hKData := six_prefix_carries k [1,3,10,13,11,12] hK
  change k 5=12 ∧ carry k 5=1 ∧ carry k 6=1 at hKData
  obtain ⟨hK5,hKLow5,hKLow6⟩ := hKData
  have hJData := six_prefix_carries j [2,7,1,8,4,6] hJ
  change j 5=6 ∧ carry j 5=0 ∧ carry j 6=0 at hJData
  obtain ⟨hJ5,hJLow5,hJLow6⟩ := hJData
  have hCData := six_prefix_carries c [4,14,2,16,8,13] hC
  change c 5=13 ∧ carry c 5=0 ∧ carry c 6=1 at hCData
  obtain ⟨hC5,hCLow5,hCLow6⟩ := hCData

  have hWBack5 : backCarry w N 5=1 :=
    (back_five_bounds w N hw (by omega)).2 (by omega)
  have hVBack5 : backCarry v N 5=0 :=
    (back_five_bounds v N hv (by omega)).1 (by omega)
  have hSBack5 : backCarry s N 5=0 :=
    (back_five_bounds s N hs (by omega)).1 (by omega)
  have hKBack5 : backCarry k (N+1) 5=1 :=
    (back_five_bounds k (N+1) hk (by omega)).2 (by omega)
  have hJBack5 : backCarry j (N+1) 5=0 :=
    (back_five_bounds j (N+1) hj (by omega)).1 (by omega)
  have eW5 := ng_relation w N 5 hw (by omega) hWZero
  have eV5 := ng_relation v N 5 hv (by omega) hVZero
  have eS5 := ng_relation s N 5 hs (by omega) hSZero
  have eK5 := ng_relation k (N+1) 5 hk (by omega) hKZero
  have eJ5 := ng_relation j (N+1) 5 hj (by omega) hJZero
  simp only [Nat.reduceAdd] at eW5 eV5 eS5 eK5 eJ5
  rw [hWV 5 (by omega),hV5,hW5,hWLow5,hWLow6,hWBack5] at eW5
  rw [hVS 5 (by omega),hS5,hV5,hVLow5,hVLow6,hVBack5] at eV5
  rw [hSM 5 (by omega),hM5,hS5,hSLow5,hSLow6,hSBack5] at eS5
  rw [hKJ 5 (by omega),hJ5,hK5,hKLow5,hKLow6,hKBack5] at eK5
  rw [hJC 5 (by omega),hC5,hJ5,hJLow5,hJLow6,hJBack5] at eJ5
  have hWBack6 : backCarry w N 6=1 :=
    (five_back_constants (backCarry w N 6)).1 eW5
  have hVBack6 : backCarry v N 6=0 :=
    (five_back_constants (backCarry v N 6)).2.1 eV5
  have hSBack6 : backCarry s N 6=1 :=
    (five_back_constants (backCarry s N 6)).2.2.1 eS5
  have hKBack6 : backCarry k (N+1) 6=1 :=
    (five_back_constants (backCarry k (N+1) 6)).2.2.2.1 eK5
  have hJBack6 : backCarry j (N+1) 6=1 :=
    (five_back_constants (backCarry j (N+1) 6)).2.2.2.2 eJ5
  have hForward := physical_fifteen_forward_necessity m k j c N
    hm hk hj hc hSix hMGrow hKZero hJZero hCZero
    (hMK 6 (by omega)) (hKJ 6 (by omega)) (hJC 6 (by omega))
    hM5 hMLow6 hKLow6 hJLow6 hCLow6 hKBack6 hJBack6 hCBack6
  obtain ⟨_hK14,_hJ9,_hC9,_hCNext,hKBack7,_hJBack7,_hCBack7,hMCases⟩ := hForward
  have hMNumber : m 6=8 ∨ m 6=17 := by
    rcases hMCases with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have bW6 := back_bounds w N 6 hw hSix
  have bV6 := back_bounds v N 6 hv hSix
  have bS6 := back_bounds s N 6 hs hSix
  simp only [Nat.reduceAdd] at bW6 bV6 bS6
  rw [hWBack6] at bW6
  rw [hVBack6] at bV6
  rw [hSBack6] at bS6
  have hWLower : 9 ≤ w 6 :=
    back_one_lower _ _ (back_bit w N 7 hw) bW6.1
  have hVUpper : v 6 ≤ 9 := sum_upper_nine _ _ bV6.2
  have lW6 := low_bounds w 6
  have lV6 := low_bounds v 6
  have lS6 := low_bounds s 6
  simp only [Nat.reduceAdd] at lW6 lV6 lS6
  rw [hWLow6] at lW6
  rw [hVLow6] at lV6
  rw [hSLow6] at lS6
  have hWLow7 : carry w 7=1 :=
    low_one_after_nine (w 6) (carry w 7) hWLower (hw.2.2.1 6 hSix) lW6
  have hVLow7 : carry v 7=0 :=
    zero_low_below_ten (v 6) (carry v 7) hVUpper lV6
  have eW6 := ng_relation w N 6 hw hSix hWZero
  have eV6 := ng_relation v N 6 hv hSix hVZero
  have eS6 := ng_relation s N 6 hs hSix hSZero
  simp only [Nat.reduceAdd] at eW6 eV6 eS6
  rw [hWV 6 hSix,hWLow6,hWLow7,hWBack6] at eW6
  rw [hVS 6 hSix,hVLow6,hVLow7,hVBack6] at eV6
  rw [hSM 6 hSix,hSLow6,hSBack6] at eS6
  have hUpstream := upstream_three_cases
    (w 6) (v 6) (s 6) (m 6)
    (backCarry w N 7) (backCarry v N 7) (backCarry s N 7) (carry s 7)
    (hs.2.2.1 6 hSix) (back_bit w N 7 hw) (back_bit v N 7 hv)
    (back_bit s N 7 hs) bS6.1 lS6 eW6 eV6 eS6 hMNumber
  have hShared : (13 ≤ w 6 ∧ w 6 ≤ 14) ∧
      backCarry w N 7=0 ∧ backCarry v N 7=0 ∧ carry s 7=1 := by
    rcases hUpstream with h | h
    · refine ⟨?_,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.2⟩
      rw [h.1]
      decide
    · refine ⟨?_,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.2⟩
      rw [h.1]
      decide
  obtain ⟨hWRange,hWBack7,hVBack7,hSLow7⟩ := hShared

  have hXCut := eight_seventeen_cuts x T hx hXSix hX5
  have eX6 := growing_relation_six x T hx hXSix hXGrow
  rw [hXW 6 hSix,hXCut.1,hXCut.2] at eX6
  have hXReduced := growing_six_cancel
    (x 6) (carry x 6) (carry x 7) (backCarry x T 6) (w 6) eX6
  have bX6 := back_column_equation x T 6 hx.2.2.2.1 hXSix
  simp only [Nat.reduceAdd] at bX6
  have eX7 := growing_emission_seven x T hXSeven hXGrow
  rw [hXW 7 hSeven] at eX7
  have hXHigh : backOutput x T 6 ≤ 9 := output_bounded x (T-1-6)
  have hWDistance := growing_seven_lower
    (x 6) (carry x 6) (carry x 7) (backCarry x T 6) (backCarry x T 7)
    (backOutput x T 6) (w 6) (w 7)
    (hx.2.2.1 6 hXSix) (low_bit x T 6 hx (by omega))
    (back_bit x T 7 hx) hXHigh (low_bounds x 6) bX6 hXReduced hWRange
    (emission_lower _ _ _ eX7)
  have hWSevenLower : 4 ≤ w 7 :=
    lower_from_thirteen (w 6) (w 7) hWRange.1 hWDistance
  have bW7 := back_bounds w N 7 hw hSeven
  have bV7 := back_bounds v N 7 hv hSeven
  have bS7 := back_bounds s N 7 hs hSeven
  have lW7 := low_bounds w 7
  simp only [Nat.reduceAdd] at bW7 bV7 bS7 lW7
  rw [hWBack7] at bW7
  rw [hVBack7] at bV7
  rw [hWLow7] at lW7
  have eW7 := ng_relation w N 7 hw hSeven hWZero
  simp only [Nat.reduceAdd] at eW7
  rw [hWV 7 hSeven,hWLow7,hWBack7] at eW7
  have hSmall := small_back_seven
    (w 7) (v 7) (backCarry w N 8) (backCarry v N 8) (carry w 8)
    hWSevenLower bW7.2 bV7.2 lW7 eW7
  obtain ⟨hVSeven,hVBack8,_hWSeven⟩ := hSmall
  have lV7 := low_bounds v 7
  simp only [Nat.reduceAdd] at lV7
  rw [hVLow7,hVSeven] at lV7
  have hVLow8 : carry v 8=0 :=
    zero_low_below_ten 9 (carry v 8) (by decide) lV7
  have eV7 := ng_relation v N 7 hv hSeven hVZero
  simp only [Nat.reduceAdd] at eV7
  rw [hVS 7 hSeven,hVLow7,hVLow8,hVBack7,hVBack8,hVSeven] at eV7
  have hSSeven : s 7=18 := two_nine_eighteen _ eV7
  rcases hUpstream with hEight | hSeventeen
  · have hSBack7 : backCarry s N 7=0 := hEight.2.2.2.2.2.2.1
    have hImpossible := bS7.2
    rw [hSBack7,hSSeven] at hImpossible
    exact eighteen_small_impossible _ hImpossible
  · have hMSeventeen : m 6=17 := hSeventeen.2.2.2.1
    have hSBack7 : backCarry s N 7=1 := hSeventeen.2.2.2.2.2.2.1
    have hMCuts := selected_seventeen_cuts
      (m 6) (backCarry m N 6) (carry m 7) hMCases hMSeventeen
    have lS7 := low_bounds s 7
    simp only [Nat.reduceAdd] at lS7
    rw [hSLow7,hSSeven] at lS7
    have hSLow8 : carry s 8=1 :=
      low_one_after_nine 18 (carry s 8) (by decide) (by decide) lS7
    have eS7 := ng_relation s N 7 hs hSeven hSZero
    simp only [Nat.reduceAdd] at eS7
    rw [hSM 7 hSeven,hSLow7,hSLow8,hSBack7,hSSeven] at eS7
    have hMSevenRange := seventeen_or_eighteen
      (m 7) (backCarry s N 8) (back_bit s N 8 hs) eS7
    have bM7 := back_bounds m N 7 hm hSeven
    simp only [Nat.reduceAdd] at bM7
    have hMBack7 : backCarry m N 7=1 :=
      high_back_one (m 7) (backCarry m N 7) (backCarry m N 8)
        hMSevenRange.1 hMSevenRange.2 (back_bit m N 8 hm) bM7
    have lM7 := low_bounds m 7
    simp only [Nat.reduceAdd] at lM7
    rw [hMCuts.2] at lM7
    have hMLow8 : carry m 8=1 :=
      low_one_after_nine (m 7) (carry m 8) (by omega) hMSevenRange.2 lM7
    have eM7 := growing_relation_seven m N hm hSeven hMGrow
    rw [hMK 7 (by omega),hMCuts.1,hMCuts.2,hMLow8,hMSeventeen,hMBack7] at eM7
    have bK7 := back_bounds k (N+1) 7 hk (by omega)
    simp only [Nat.reduceAdd] at bK7
    rw [hKBack7] at bK7
    exact final_growth_collision (k 7) (m 7) (backCarry k (N+1) 8)
      hMSevenRange.1 eM7 bK7.2

#print axioms physical_second_profile_fifteen_impossible
end P196.Direct196Nongrowth.OlderThirdSecondProfileSeventhExclusion
