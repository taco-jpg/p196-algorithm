import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.
Four exact incoming-prefix facts for genuine folded transitions.
The first three edges force nongrowth and preserve all four low/high cuts.
The final fourth1 obstruction specializes the retained011 proof donor;
no fifth/sixth old result is reproved as a public endpoint here.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem folded_step
    (a : Nat → Nat) (K j lo hi T : Nat) (ha : Admissible K a)
    (hc : carry a K=0) (hj : j<K)
    (hlo : carry a j=lo) (hhi : carry a (K-j)=hi)
    (ht : nextColumns a K j=T) :
    a j≤18 ∧ carry a (j+1)≤1 ∧ carry a (K-(j+1))≤1 ∧
    carry a (j+1)=(a j+lo)/10 ∧
    hi=(a j+carry a (K-(j+1)))/10 ∧
    T+10*(carry a (j+1)+hi)=2*a j+lo+carry a (K-(j+1)) := by
  have hs := ha.2.2.2.1
  have hb := carry_bounded a K ha.2.2.1
  have hlow : carry a (j+1)=(a j+lo)/10 := by
    change (a j+carry a j)/10=(a j+lo)/10
    rw [hlo]
  have hback := (folded_carry_transition a K j hj hs).2
  have hback' : hi=(a j+carry a (K-(j+1)))/10 := by
    simpa only [hhi,show K-1-j=K-(j+1) by omega] using hback
  have he := next_column_no_overflow a K j hj hs hc
  have he' : T+10*(carry a (j+1)+hi)=2*a j+lo+carry a (K-(j+1)) := by
    simpa only [ht,hlo,hhi,show K-1-j=K-(j+1) by omega] using he
  exact ⟨ha.2.2.1 j hj,hb (j+1) (by omega),
    hb (K-(j+1)) (Nat.sub_le K (j+1)),hlow,hback',he'⟩

private structure Growth (T e l h x l' h' : Nat) : Prop where
  prior_bound : e≤18
  source_bound : x≤18
  low_bound : l≤1
  high_bound : h≤1
  next_low_bound : l'≤1
  next_high_bound : h'≤1
  low : l'=(x+l)/10
  high : h=(x+h')/10
  label : T+10*(l'+(e+h)/10)=x+e+l+h

private theorem growth_at
    (a : Nat → Nat) (K j : Nat) (ha : Admissible K a)
    (hc : carry a K=1) (hj0 : 0<j) (hj : j<K) :
    Growth (nextColumns a K j) (a (j-1))
      (carry a j) (carry a (K-j)) (a j)
      (carry a (j+1)) (carry a (K-(j+1))) := by
  have hs := ha.2.2.2.1
  have hb := carry_bounded a K ha.2.2.1
  have low : carry a (j+1)=(a j+carry a j)/10 := rfl
  have back := (folded_carry_transition a K j hj hs).2
  have back' : carry a (K-j)=(a j+carry a (K-(j+1)))/10 := by
    simpa only [show K-1-j=K-(j+1) by omega] using back
  have prior := (folded_carry_transition a K (j-1) (by omega) hs).2
  have prior' : carry a (K-j+1)=(a (j-1)+carry a (K-j))/10 := by
    simpa only [show K-(j-1)=K-j+1 by omega,
      show K-1-(j-1)=K-j by omega] using prior
  have label := next_column_overflow_interior a K j hj0 hj hs hc
  rw [prior'] at label
  exact {
    prior_bound := ha.2.2.1 (j-1) (by omega)
    source_bound := ha.2.2.1 j hj
    low_bound := hb j (by omega)
    high_bound := hb (K-j) (Nat.sub_le K j)
    next_low_bound := hb (j+1) (by omega)
    next_high_bound := hb (K-(j+1)) (Nat.sub_le K (j+1))
    low := low
    high := back'
    label := label
  }

private theorem decimal_quotient_bounds
    (x q : Nat) (hq : q=x/10) : 10*q≤x ∧ x<10*(q+1) := by
  have hrem := Nat.mod_lt x (by decide : 0<10)
  have hsum := Nat.mod_add_div x 10
  rw [←hq] at hsum
  clear hq
  omega

private theorem overflow_head
    (a : Nat → Nat) (K q : Nat) (ha : Admissible K a)
    (hc : carry a K=1) (hq : nextColumns a K 0=q) :
    a 0≤18 ∧ carry a 1=a 0/10 ∧ q+10*carry a 1=a 0+1 ∧
      carry a (K-1)≤1 ∧ 1=(a 0+carry a (K-1))/10 := by
  have hlow : carry a 1=a 0/10 := by simp only [carry,Nat.add_zero]
  have hlabel := next_column_overflow_outer a K ha.1 hc
  rw [hq] at hlabel
  have hhigh := carry_bounded a K ha.2.2.1 (K-1) (Nat.sub_le K 1)
  have hfolded := (folded_carry_transition a K 0 ha.1 ha.2.2.2.1).2
  have hback : 1=(a 0+carry a (K-1))/10 := by
    simpa only [Nat.sub_zero,hc] using hfolded
  exact ⟨ha.2.2.1 0 ha.1,hlow,hlabel,hhigh,hback⟩

private theorem ordinary_head_one_false
    (a : Nat → Nat) (K : Nat) (ha : Admissible K a)
    (hc : carry a K=0) (h0 : nextColumns a K 0=1) : False := by
  have hhigh : carry a (K-0)=0 := by simpa only [Nat.sub_zero] using hc
  obtain ⟨hq,hlb,hhb,el,eh,eq⟩ :=
    folded_step a K 0 0 0 1 ha hc ha.1 rfl hhigh h0
  have hpositive := ha.2.1
  omega

private theorem growing_one_head
    (a : Nat → Nat) (K : Nat) (ha : Admissible K a)
    (hc : carry a K=1) (h0 : nextColumns a K 0=1) :
    a 0=10 ∧ carry a 1=1 := by
  obtain ⟨hx,el,eq,hh,eh⟩ := overflow_head a K 1 ha hc h0
  have hLowRange := decimal_quotient_bounds _ _ el
  have hHighRange := decimal_quotient_bounds _ _ eh
  have hpositive := ha.2.1
  clear el eh
  omega

private theorem growth_affine_equation
    (c b T h x l h' : Nat) (hc1 : 1≤c) (hc8 : c≤8) (hb : b≤1)
    (hg : Growth T (c+9*b) b h x l h') :
    T+10*l=x+c+h := by
  have hh := hg.high_bound
  have hprior : (c+9*b+h)/10=b := by
    have bCases : b=0 ∨ b=1 := by omega
    rcases bCases with rfl | rfl
    · simp only [Nat.mul_zero,Nat.add_zero]
      omega
    · simp only [Nat.mul_one]
      omega
  have heq := hg.label
  rw [hprior] at heq
  omega

private theorem growth_affine_small_delta
    (c d b h x l h' : Nat)
    (hc1 : 1≤c) (hc8 : c≤8) (hd1 : 1≤d) (hd8 : d≤8) (hb : b≤1)
    (hg : Growth (c+d) (c+9*b) b h x l h') :
    x=d+9*l ∧ h=l := by
  have heq := growth_affine_equation c b (c+d) h x l h' hc1 hc8 hb hg
  have hHighRange := decimal_quotient_bounds _ _ hg.high
  have hl := hg.next_low_bound
  have hh := hg.high_bound
  have hh' := hg.next_high_bound
  omega

def NongrowingFiveSixSeventeenEight (a : Nat → Nat) (K : Nat) : Prop :=
  carry a K = 0 ∧
  a 0 = 5 ∧
  a 1 = 6 ∧
  a 2 = 17 ∧
  a 3 = 8 ∧
  carry a 1 = 0 ∧
  carry a 2 = 0 ∧
  carry a 3 = 1 ∧
  carry a 4 = 0 ∧
  carry a (K-1) = 0 ∧
  carry a (K-2) = 1 ∧
  carry a (K-3) = 0 ∧
  carry a (K-4) = 1

def NongrowingTwoThirteenEightFour (a : Nat → Nat) (K : Nat) : Prop :=
  carry a K = 0 ∧
  a 0 = 2 ∧
  a 1 = 13 ∧
  a 2 = 8 ∧
  a 3 = 4 ∧
  carry a 1 = 0 ∧
  carry a 2 = 1 ∧
  carry a 3 = 0 ∧
  carry a 4 = 0 ∧
  carry a (K-1) = 1 ∧
  carry a (K-2) = 0 ∧
  carry a (K-3) = 0 ∧
  carry a (K-4) = 0

def NongrowingOneSixFourteenOne (a : Nat → Nat) (K : Nat) : Prop :=
  carry a K = 0 ∧
  a 0 = 1 ∧
  a 1 = 6 ∧
  a 2 = 14 ∧
  a 3 = 1 ∧
  carry a 1 = 0 ∧
  carry a 2 = 0 ∧
  carry a 3 = 1 ∧
  carry a 4 = 0 ∧
  carry a (K-1) = 0 ∧
  carry a (K-2) = 1 ∧
  carry a (K-3) = 0 ∧
  carry a (K-4) = 1

private theorem growing_ten_thirteen_impossible
    (a : Nat → Nat) (K : Nat) (ha : Admissible K a) (hK : 4 ≤ K)
    (hg : carry a K = 1)
    (h0 : nextColumns a K 0 = 10)
    (h1 : nextColumns a K 1 = 13) : False := by
  obtain ⟨hx, el, eq, hh, eh⟩ := overflow_head a K 10 ha hg h0
  have hloRange := decimal_quotient_bounds _ _ el
  have hhiRange := decimal_quotient_bounds _ _ eh
  have ha0 : a 0 = 9 := by omega
  have hl1 : carry a 1 = 0 := by omega
  have hh1 : carry a (K-1) = 1 := by omega
  have g1 := growth_at a K 1 ha hg (by decide) (by omega)
  simp only [Nat.reduceAdd, Nat.reduceSub, h1, ha0, hl1, hh1] at g1
  have he1 : 13+10*(carry a 2+1) = a 1+10 := g1.label
  have lo1 := decimal_quotient_bounds _ _ g1.low
  omega

private theorem growing_five_six_seventeen_impossible
    (a : Nat → Nat) (K : Nat) (ha : Admissible K a) (hK : 4 ≤ K)
    (hg : carry a K = 1)
    (h0 : nextColumns a K 0 = 5)
    (h1 : nextColumns a K 1 = 6)
    (h2 : nextColumns a K 2 = 17) : False := by
  obtain ⟨hx, el, eq, hh, eh⟩ := overflow_head a K 5 ha hg h0
  have hloRange := decimal_quotient_bounds _ _ el
  have hhiRange := decimal_quotient_bounds _ _ eh
  have ha0 : a 0 = 14 := by omega
  have hl1 : carry a 1 = 1 := by omega
  have g1 := growth_at a K 1 ha hg (by decide) (by omega)
  simp only [Nat.reduceAdd, Nat.reduceSub, h1, ha0, hl1] at g1
  obtain ⟨ha1, hh1⟩ := growth_affine_small_delta
    5 1 1 _ _ _ _ (by decide) (by decide)
      (by decide) (by decide) (by decide) g1
  have g2 := growth_at a K 2 ha hg (by decide) (by omega)
  simp only [Nat.reduceAdd, Nat.reduceSub, h2, ha1] at g2
  have hb2 : carry a 2 ≤ 1 := carry_bounded a K ha.2.2.1 2 (by omega)
  have he2 := growth_affine_equation
    1 (carry a 2) 17 _ _ _ _ (by decide) (by decide) hb2 g2
  have lo2 := decimal_quotient_bounds _ _ g2.low
  have hh2 := g2.high_bound
  omega

private theorem growing_two_thirteen_impossible
    (a : Nat → Nat) (K : Nat) (ha : Admissible K a) (hK : 4 ≤ K)
    (hg : carry a K = 1)
    (h0 : nextColumns a K 0 = 2)
    (h1 : nextColumns a K 1 = 13) : False := by
  obtain ⟨hx, el, eq, hh, eh⟩ := overflow_head a K 2 ha hg h0
  have hloRange := decimal_quotient_bounds _ _ el
  have hhiRange := decimal_quotient_bounds _ _ eh
  have ha0 : a 0 = 11 := by omega
  have hl1 : carry a 1 = 1 := by omega
  have g1 := growth_at a K 1 ha hg (by decide) (by omega)
  simp only [Nat.reduceAdd, Nat.reduceSub, h1, ha0, hl1] at g1
  have he1 := growth_affine_equation
    2 1 13 _ _ _ _ (by decide) (by decide) (by decide) g1
  have lo1 := decimal_quotient_bounds _ _ g1.low
  have hh1 := g1.high_bound
  omega

theorem ten_thirteen_fourteen_eighteen_forces_nongrowing
    (a : Nat → Nat) (K : Nat) (ha : Admissible K a) (hK : 4 ≤ K)
    (h0 : nextColumns a K 0 = 10)
    (h1 : nextColumns a K 1 = 13)
    (h2 : nextColumns a K 2 = 14)
    (h3 : nextColumns a K 3 = 18) :
    NongrowingFiveSixSeventeenEight a K := by
  have hcarry : carry a K ≤ 1 := carry_bounded a K ha.2.2.1 K (by omega)
  by_cases hg : carry a K = 0
  ·
    obtain ⟨n0xBound, n0lowBound, n0highBound,
      n0lowEq, n0highEq, n0emit⟩ :=
      folded_step a K 0 0 0 10 ha hg (by omega) (by rfl) (by simpa only [Nat.sub_zero] using hg) h0
    change a 0 ≤ 18 at n0xBound
    change carry a 1 ≤ 1 at n0lowBound
    change carry a (K-1) ≤ 1 at n0highBound
    change carry a 1 = (a 0+0)/10 at n0lowEq
    change 0 = (a 0+carry a (K-1))/10 at n0highEq
    change 10+10*(carry a 1+0) = 2*a 0+0+carry a (K-1) at n0emit
    have n0lowRange := decimal_quotient_bounds _ _ n0lowEq
    have n0highRange := decimal_quotient_bounds _ _ n0highEq
    clear n0lowEq n0highEq
    have hq0 : a 0 = 5 := by omega
    have hl1 : carry a 1 = 0 := by omega
    have hh1 : carry a (K-1) = 0 := by omega
    obtain ⟨n1xBound, n1lowBound, n1highBound,
      n1lowEq, n1highEq, n1emit⟩ :=
      folded_step a K 1 0 0 13 ha hg (by omega) hl1 hh1 h1
    change a 1 ≤ 18 at n1xBound
    change carry a 2 ≤ 1 at n1lowBound
    change carry a (K-2) ≤ 1 at n1highBound
    change carry a 2 = (a 1+0)/10 at n1lowEq
    change 0 = (a 1+carry a (K-2))/10 at n1highEq
    change 13+10*(carry a 2+0) = 2*a 1+0+carry a (K-2) at n1emit
    have n1lowRange := decimal_quotient_bounds _ _ n1lowEq
    have n1highRange := decimal_quotient_bounds _ _ n1highEq
    clear n1lowEq n1highEq
    have hq1 : a 1 = 6 := by omega
    have hl2 : carry a 2 = 0 := by omega
    have hh2 : carry a (K-2) = 1 := by omega
    obtain ⟨n2xBound, n2lowBound, n2highBound,
      n2lowEq, n2highEq, n2emit⟩ :=
      folded_step a K 2 0 1 14 ha hg (by omega) hl2 hh2 h2
    change a 2 ≤ 18 at n2xBound
    change carry a 3 ≤ 1 at n2lowBound
    change carry a (K-3) ≤ 1 at n2highBound
    change carry a 3 = (a 2+0)/10 at n2lowEq
    change 1 = (a 2+carry a (K-3))/10 at n2highEq
    change 14+10*(carry a 3+1) = 2*a 2+0+carry a (K-3) at n2emit
    have n2lowRange := decimal_quotient_bounds _ _ n2lowEq
    have n2highRange := decimal_quotient_bounds _ _ n2highEq
    clear n2lowEq n2highEq
    have hq2 : a 2 = 17 := by omega
    have hl3 : carry a 3 = 1 := by omega
    have hh3 : carry a (K-3) = 0 := by omega
    obtain ⟨n3xBound, n3lowBound, n3highBound,
      n3lowEq, n3highEq, n3emit⟩ :=
      folded_step a K 3 1 0 18 ha hg (by omega) hl3 hh3 h3
    change a 3 ≤ 18 at n3xBound
    change carry a 4 ≤ 1 at n3lowBound
    change carry a (K-4) ≤ 1 at n3highBound
    change carry a 4 = (a 3+1)/10 at n3lowEq
    change 0 = (a 3+carry a (K-4))/10 at n3highEq
    change 18+10*(carry a 4+0) = 2*a 3+1+carry a (K-4) at n3emit
    have n3lowRange := decimal_quotient_bounds _ _ n3lowEq
    have n3highRange := decimal_quotient_bounds _ _ n3highEq
    clear n3lowEq n3highEq
    have hq3 : a 3 = 8 := by omega
    have hl4 : carry a 4 = 0 := by omega
    have hh4 : carry a (K-4) = 1 := by omega
    exact ⟨hg, hq0, hq1, hq2, hq3, hl1, hl2, hl3, hl4, hh1, hh2, hh3, hh4⟩
  · have hg1 : carry a K = 1 := by omega
    exact False.elim (growing_ten_thirteen_impossible a K ha hK hg1 h0 h1)

theorem five_six_seventeen_eight_forces_nongrowing
    (a : Nat → Nat) (K : Nat) (ha : Admissible K a) (hK : 4 ≤ K)
    (h0 : nextColumns a K 0 = 5)
    (h1 : nextColumns a K 1 = 6)
    (h2 : nextColumns a K 2 = 17)
    (h3 : nextColumns a K 3 = 8) :
    NongrowingTwoThirteenEightFour a K := by
  have hcarry : carry a K ≤ 1 := carry_bounded a K ha.2.2.1 K (by omega)
  by_cases hg : carry a K = 0
  ·
    obtain ⟨n0xBound, n0lowBound, n0highBound,
      n0lowEq, n0highEq, n0emit⟩ :=
      folded_step a K 0 0 0 5 ha hg (by omega) (by rfl) (by simpa only [Nat.sub_zero] using hg) h0
    change a 0 ≤ 18 at n0xBound
    change carry a 1 ≤ 1 at n0lowBound
    change carry a (K-1) ≤ 1 at n0highBound
    change carry a 1 = (a 0+0)/10 at n0lowEq
    change 0 = (a 0+carry a (K-1))/10 at n0highEq
    change 5+10*(carry a 1+0) = 2*a 0+0+carry a (K-1) at n0emit
    have n0lowRange := decimal_quotient_bounds _ _ n0lowEq
    have n0highRange := decimal_quotient_bounds _ _ n0highEq
    clear n0lowEq n0highEq
    have hq0 : a 0 = 2 := by omega
    have hl1 : carry a 1 = 0 := by omega
    have hh1 : carry a (K-1) = 1 := by omega
    obtain ⟨n1xBound, n1lowBound, n1highBound,
      n1lowEq, n1highEq, n1emit⟩ :=
      folded_step a K 1 0 1 6 ha hg (by omega) hl1 hh1 h1
    change a 1 ≤ 18 at n1xBound
    change carry a 2 ≤ 1 at n1lowBound
    change carry a (K-2) ≤ 1 at n1highBound
    change carry a 2 = (a 1+0)/10 at n1lowEq
    change 1 = (a 1+carry a (K-2))/10 at n1highEq
    change 6+10*(carry a 2+1) = 2*a 1+0+carry a (K-2) at n1emit
    have n1lowRange := decimal_quotient_bounds _ _ n1lowEq
    have n1highRange := decimal_quotient_bounds _ _ n1highEq
    clear n1lowEq n1highEq
    have hq1 : a 1 = 13 := by omega
    have hl2 : carry a 2 = 1 := by omega
    have hh2 : carry a (K-2) = 0 := by omega
    obtain ⟨n2xBound, n2lowBound, n2highBound,
      n2lowEq, n2highEq, n2emit⟩ :=
      folded_step a K 2 1 0 17 ha hg (by omega) hl2 hh2 h2
    change a 2 ≤ 18 at n2xBound
    change carry a 3 ≤ 1 at n2lowBound
    change carry a (K-3) ≤ 1 at n2highBound
    change carry a 3 = (a 2+1)/10 at n2lowEq
    change 0 = (a 2+carry a (K-3))/10 at n2highEq
    change 17+10*(carry a 3+0) = 2*a 2+1+carry a (K-3) at n2emit
    have n2lowRange := decimal_quotient_bounds _ _ n2lowEq
    have n2highRange := decimal_quotient_bounds _ _ n2highEq
    clear n2lowEq n2highEq
    have hq2 : a 2 = 8 := by omega
    have hl3 : carry a 3 = 0 := by omega
    have hh3 : carry a (K-3) = 0 := by omega
    obtain ⟨n3xBound, n3lowBound, n3highBound,
      n3lowEq, n3highEq, n3emit⟩ :=
      folded_step a K 3 0 0 8 ha hg (by omega) hl3 hh3 h3
    change a 3 ≤ 18 at n3xBound
    change carry a 4 ≤ 1 at n3lowBound
    change carry a (K-4) ≤ 1 at n3highBound
    change carry a 4 = (a 3+0)/10 at n3lowEq
    change 0 = (a 3+carry a (K-4))/10 at n3highEq
    change 8+10*(carry a 4+0) = 2*a 3+0+carry a (K-4) at n3emit
    have n3lowRange := decimal_quotient_bounds _ _ n3lowEq
    have n3highRange := decimal_quotient_bounds _ _ n3highEq
    clear n3lowEq n3highEq
    have hq3 : a 3 = 4 := by omega
    have hl4 : carry a 4 = 0 := by omega
    have hh4 : carry a (K-4) = 0 := by omega
    exact ⟨hg, hq0, hq1, hq2, hq3, hl1, hl2, hl3, hl4, hh1, hh2, hh3, hh4⟩
  · have hg1 : carry a K = 1 := by omega
    exact False.elim (growing_five_six_seventeen_impossible a K ha hK hg1 h0 h1 h2)

theorem two_thirteen_eight_four_forces_nongrowing
    (a : Nat → Nat) (K : Nat) (ha : Admissible K a) (hK : 4 ≤ K)
    (h0 : nextColumns a K 0 = 2)
    (h1 : nextColumns a K 1 = 13)
    (h2 : nextColumns a K 2 = 8)
    (h3 : nextColumns a K 3 = 4) :
    NongrowingOneSixFourteenOne a K := by
  have hcarry : carry a K ≤ 1 := carry_bounded a K ha.2.2.1 K (by omega)
  by_cases hg : carry a K = 0
  ·
    obtain ⟨n0xBound, n0lowBound, n0highBound,
      n0lowEq, n0highEq, n0emit⟩ :=
      folded_step a K 0 0 0 2 ha hg (by omega) (by rfl) (by simpa only [Nat.sub_zero] using hg) h0
    change a 0 ≤ 18 at n0xBound
    change carry a 1 ≤ 1 at n0lowBound
    change carry a (K-1) ≤ 1 at n0highBound
    change carry a 1 = (a 0+0)/10 at n0lowEq
    change 0 = (a 0+carry a (K-1))/10 at n0highEq
    change 2+10*(carry a 1+0) = 2*a 0+0+carry a (K-1) at n0emit
    have n0lowRange := decimal_quotient_bounds _ _ n0lowEq
    have n0highRange := decimal_quotient_bounds _ _ n0highEq
    clear n0lowEq n0highEq
    have hq0 : a 0 = 1 := by omega
    have hl1 : carry a 1 = 0 := by omega
    have hh1 : carry a (K-1) = 0 := by omega
    obtain ⟨n1xBound, n1lowBound, n1highBound,
      n1lowEq, n1highEq, n1emit⟩ :=
      folded_step a K 1 0 0 13 ha hg (by omega) hl1 hh1 h1
    change a 1 ≤ 18 at n1xBound
    change carry a 2 ≤ 1 at n1lowBound
    change carry a (K-2) ≤ 1 at n1highBound
    change carry a 2 = (a 1+0)/10 at n1lowEq
    change 0 = (a 1+carry a (K-2))/10 at n1highEq
    change 13+10*(carry a 2+0) = 2*a 1+0+carry a (K-2) at n1emit
    have n1lowRange := decimal_quotient_bounds _ _ n1lowEq
    have n1highRange := decimal_quotient_bounds _ _ n1highEq
    clear n1lowEq n1highEq
    have hq1 : a 1 = 6 := by omega
    have hl2 : carry a 2 = 0 := by omega
    have hh2 : carry a (K-2) = 1 := by omega
    obtain ⟨n2xBound, n2lowBound, n2highBound,
      n2lowEq, n2highEq, n2emit⟩ :=
      folded_step a K 2 0 1 8 ha hg (by omega) hl2 hh2 h2
    change a 2 ≤ 18 at n2xBound
    change carry a 3 ≤ 1 at n2lowBound
    change carry a (K-3) ≤ 1 at n2highBound
    change carry a 3 = (a 2+0)/10 at n2lowEq
    change 1 = (a 2+carry a (K-3))/10 at n2highEq
    change 8+10*(carry a 3+1) = 2*a 2+0+carry a (K-3) at n2emit
    have n2lowRange := decimal_quotient_bounds _ _ n2lowEq
    have n2highRange := decimal_quotient_bounds _ _ n2highEq
    clear n2lowEq n2highEq
    have hq2 : a 2 = 14 := by omega
    have hl3 : carry a 3 = 1 := by omega
    have hh3 : carry a (K-3) = 0 := by omega
    obtain ⟨n3xBound, n3lowBound, n3highBound,
      n3lowEq, n3highEq, n3emit⟩ :=
      folded_step a K 3 1 0 4 ha hg (by omega) hl3 hh3 h3
    change a 3 ≤ 18 at n3xBound
    change carry a 4 ≤ 1 at n3lowBound
    change carry a (K-4) ≤ 1 at n3highBound
    change carry a 4 = (a 3+1)/10 at n3lowEq
    change 0 = (a 3+carry a (K-4))/10 at n3highEq
    change 4+10*(carry a 4+0) = 2*a 3+1+carry a (K-4) at n3emit
    have n3lowRange := decimal_quotient_bounds _ _ n3lowEq
    have n3highRange := decimal_quotient_bounds _ _ n3highEq
    clear n3lowEq n3highEq
    have hq3 : a 3 = 1 := by omega
    have hl4 : carry a 4 = 0 := by omega
    have hh4 : carry a (K-4) = 1 := by omega
    exact ⟨hg, hq0, hq1, hq2, hq3, hl1, hl2, hl3, hl4, hh1, hh2, hh3, hh4⟩
  · have hg1 : carry a K = 1 := by omega
    exact False.elim (growing_two_thirteen_impossible a K ha hK hg1 h0 h1)

theorem one_six_fourteen_one_incoming_impossible
    (a : Nat → Nat) (K : Nat) (ha : Admissible K a) (hK : 4 ≤ K)
    (h0 : nextColumns a K 0 = 1)
    (h1 : nextColumns a K 1 = 6)
    (h2 : nextColumns a K 2 = 14)
    (h3 : nextColumns a K 3 = 1) : False := by
  have hb := carry_bounded a K ha.2.2.1
  have hc : carry a K=1 := by
    by_cases hz : carry a K=0
    · exact False.elim (ordinary_head_one_false a K ha hz h0)
    · have ht := hb K (Nat.le_refl K)
      omega
  obtain ⟨ha0,hl1⟩ := growing_one_head a K ha hc h0
  have g1 := growth_at a K 1 ha hc (by decide) (by omega)
  simp only [Nat.reduceAdd,Nat.reduceSub,h1,ha0,hl1] at g1
  obtain ⟨ha1,hh1⟩ := growth_affine_small_delta
    1 5 1 _ _ _ _ (by decide) (by decide)
      (by decide) (by decide) (by decide) g1
  have g2 := growth_at a K 2 ha hc (by decide) (by omega)
  simp only [Nat.reduceAdd,Nat.reduceSub,h2,ha1] at g2
  have e2 := growth_affine_equation
    5 (carry a 2) 14 _ _ _ _ (by decide) (by decide)
      (hb 2 (by omega)) g2
  have lo2 := decimal_quotient_bounds _ _ g2.low
  have hi2 := decimal_quotient_bounds _ _ g2.high
  have x2 := g2.source_bound
  have l2 := g2.low_bound
  have l3 := g2.next_low_bound
  have B2 := g2.high_bound
  have B3 := g2.next_high_bound
  have hL3 : carry a 3=0 ∨ carry a 3=1 := by omega
  rcases hL3 with hzero | hone
  · have ha2 : a 2=9 := by omega
    have hh3 : carry a (K-3)=0 := by omega
    have g3 := growth_at a K 3 ha hc (by decide) (by omega)
    simp only [Nat.reduceAdd,Nat.reduceSub,h3,ha2,hzero,hh3] at g3
    have e3 : 1+10*carry a 4=a 3+9 := g3.label
    have lo3 := decimal_quotient_bounds _ _ g3.low
    omega
  · have ha2 : a 2=18 := by omega
    have g3 := growth_at a K 3 ha hc (by decide) (by omega)
    simp only [Nat.reduceAdd,Nat.reduceSub,h3,ha2,hone] at g3
    have prior3 : (18+carry a (K-3))/10=1 := by
      have hbit := g3.high_bound
      have hcases : carry a (K-3)=0 ∨ carry a (K-3)=1 := by omega
      rcases hcases with hzero | hone
      · rw [hzero] <;> decide
      · rw [hone] <;> decide
    have e3 := g3.label
    rw [prior3] at e3
    have lo3 := decimal_quotient_bounds _ _ g3.low
    omega

#print axioms ten_thirteen_fourteen_eighteen_forces_nongrowing
#print axioms five_six_seventeen_eight_forces_nongrowing
#print axioms two_thirteen_eight_four_forces_nongrowing
#print axioms one_six_fourteen_one_incoming_impossible

end P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion
