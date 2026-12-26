import P196.Direct196Overflow.ZeroGapASecondActual

/-!
SOURCE_ONLY_UNCOMPILED. A necessary restriction for the supplied nongrowing
target prefix [9,17,1,8,15,3+9*p]. The optional sixth bit is forced to zero
by three earlier actual predecessors of the retained incoming row.
All correlated source and carry alternatives are preserved. No F2/F7,
parity, center, or terminal-family disjunction is assumed.
Twenty-four private declarations are literal copies from bound source-only
donors. Diagnostic commands are not copied. No inverse/orbit enumeration,
compiler, accepted-object replay, or actual-occurrence claim is made.
-/
namespace P196Research82.BWideCThreeNongrowingZeroZeroOne
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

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

private theorem outer_growth_four
    (x l h : Nat) (hx : x≤18) (hh : h≤1)
    (hl : l=x/10) (hback : 1=(x+h)/10)
    (he : 4+10*l=x+1) : x=13 ∧ l=1 := by
  omega

private theorem second_growth_eighteen
    (x l h : Nat) (_hx : x≤18) (hh : h≤1)
    (hl : l=(x+1)/10)
    (he : 18+10*(l+1)=x+14+h) : False := by
  omega

private theorem no_growth_four_eighteen
    (a : Nat → Nat) (K : Nat) (ha : Admissible K a) (hK : 3≤K)
    (h0 : nextColumns a K 0=4)
    (h1 : nextColumns a K 1=18) :
    carry a K=0 := by
  have hb := carry_bounded a K ha.2.2.1
  have hterminal := hb K (Nat.le_refl K)
  apply Classical.byContradiction
  intro hz
  have hg : carry a K=1 := by omega
  have hs := ha.2.2.2.1
  have hq0 := ha.2.2.1 0 (by omega)
  have hq1 := ha.2.2.1 1 (by omega)
  have hh1 := hb (K-1) (Nat.sub_le K 1)
  have low1 : carry a 1=a 0/10 := by
    simp only [carry,Nat.add_zero]
  have back0 := (folded_carry_transition a K 0 (by omega) hs).2
  simp only [Nat.sub_zero] at back0
  have back0' : 1=(a 0+carry a (K-1))/10 := by
    simpa only [hg] using back0
  have raw0 := next_column_overflow_outer a K ha.1 hg
  rw [h0] at raw0
  obtain ⟨ha0,hl1⟩ := outer_growth_four (a 0) (carry a 1)
    (carry a (K-1)) hq0 hh1 low1 back0' raw0
  have low2 : carry a 2=(a 1+1)/10 := by
    change (a 1+carry a 1)/10=(a 1+1)/10
    rw [hl1]
  have raw1 := next_column_overflow_interior a K 1 (by decide)
    (by omega) hs hg
  change nextColumns a K 1+10*(carry a 2+carry a (K-1+1)) =
    a 1+a 0+carry a 1+carry a (K-1) at raw1
  rw [h1,show K-1+1=K by omega,hg,ha0,hl1] at raw1
  have eq1 : 18+10*(carry a 2+1)=a 1+14+carry a (K-1) := by omega
  exact second_growth_eighteen (a 1) (carry a 2)
    (carry a (K-1)) hq1 hh1 low2 eq1

private theorem outer_growth_two
    (x l h : Nat) (hx : x ≤ 18) (hh : h ≤ 1)
    (hl : l = x / 10) (hback : 1 = (x+h)/10)
    (he : 2+10*l=x+1) : x=11 ∧ l=1 := by
  omega

private theorem second_growth_nine
    (x l h k : Nat) (hx : x ≤ 18) (hh : h ≤ 1) (hk : k ≤ 1)
    (hl : l = (x+1)/10) (hback : h = (x+k)/10)
    (he : 9+10*(l+1)=x+12+h) :
    (x=7 ∧ l=0 ∧ h=0) ∨ (x=16 ∧ l=1 ∧ h=1) := by
  have hLowRange := decimal_quotient_bounds _ _ hl
  have hHighRange := decimal_quotient_bounds _ _ hback
  clear hl hback
  have hCases : h=0 ∨ h=1 := by omega
  rcases hCases with rfl | rfl <;> omega

private theorem third_growth_five_zero
    (x l h : Nat) (hl : l=x/10)
    (he : 5+10*l=x+7+h) : False := by
  omega

private theorem third_growth_five_one
    (x l h : Nat) (hl : l=(x+1)/10)
    (he : 5+10*(l+1)=x+17+h) : False := by
  omega

private theorem no_growth_two_nine_five
    (a : Nat → Nat) (K : Nat) (ha : Admissible K a) (hK : 3 ≤ K)
    (h0 : nextColumns a K 0=2)
    (h1 : nextColumns a K 1=9)
    (h2 : nextColumns a K 2=5) :
    carry a K=0 := by
  have hb := carry_bounded a K ha.2.2.1
  have hterminal := hb K (Nat.le_refl K)
  apply Classical.byContradiction
  intro hz
  have hg : carry a K=1 := by omega
  have hs := ha.2.2.2.1
  have hq0 := ha.2.2.1 0 (by omega)
  have hq1 := ha.2.2.1 1 (by omega)
  have hh1 := hb (K-1) (Nat.sub_le K 1)
  have hh2 := hb (K-2) (Nat.sub_le K 2)
  have hl1 : carry a 1=a 0/10 := by
    simp only [carry,Nat.add_zero]
  have hl2 : carry a 2=(a 1+carry a 1)/10 := rfl
  have hl3 : carry a 3=(a 2+carry a 2)/10 := rfl
  have back0 := (folded_carry_transition a K 0 (by omega) hs).2
  simp only [Nat.sub_zero] at back0
  have back0' : 1=(a 0+carry a (K-1))/10 := by
    simpa only [hg] using back0
  have raw0 := next_column_overflow_outer a K ha.1 hg
  rw [h0] at raw0
  obtain ⟨ha0,hlo1⟩ := outer_growth_two (a 0) (carry a 1)
    (carry a (K-1)) hq0 hh1 hl1 back0' raw0
  have low2 : carry a 2=(a 1+1)/10 := by
    simpa only [hlo1] using hl2
  have back1 := (folded_carry_transition a K 1 (by omega) hs).2
  rw [show K-1-1=K-2 by omega] at back1
  have raw1 := next_column_overflow_interior a K 1 (by decide)
    (by omega) hs hg
  change nextColumns a K 1+10*(carry a 2+carry a (K-1+1)) =
    a 1+a 0+carry a 1+carry a (K-1) at raw1
  rw [h1,show K-1+1=K by omega,hg,ha0,hlo1] at raw1
  have eq1 : 9+10*(carry a 2+1)=a 1+12+carry a (K-1) := by omega
  have hsecond := second_growth_nine (a 1) (carry a 2)
    (carry a (K-1)) (carry a (K-2)) hq1 hh1 hh2 low2 back1 eq1
  have raw2 := next_column_overflow_interior a K 2 (by decide)
    (by omega) hs hg
  change nextColumns a K 2+10*(carry a 3+carry a (K-2+1)) =
    a 2+a 1+carry a 2+carry a (K-2) at raw2
  rw [h2,show K-2+1=K-1 by omega] at raw2
  rcases hsecond with ⟨ha1,hlo2,hhi1⟩ | ⟨ha1,hlo2,hhi1⟩
  · have low3 : carry a 3=a 2/10 := by
      simpa only [hlo2,Nat.add_zero] using hl3
    rw [ha1,hlo2,hhi1] at raw2
    have eq2 : 5+10*carry a 3=a 2+7+carry a (K-2) := by omega
    exact False.elim (third_growth_five_zero (a 2) (carry a 3)
      (carry a (K-2)) low3 eq2)
  · have low3 : carry a 3=(a 2+1)/10 := by
      simpa only [hlo2] using hl3
    rw [ha1,hlo2,hhi1] at raw2
    have eq2 : 5+10*(carry a 3+1)=a 2+17+carry a (K-2) := by omega
    exact False.elim (third_growth_five_one (a 2) (carry a 3)
      (carry a (K-2)) low3 eq2)

private theorem ordinary_head_one_false
    (a : Nat → Nat) (K : Nat) (ha : Admissible K a)
    (hc : carry a K=0) (h0 : nextColumns a K 0=1) : False := by
  have hhigh : carry a (K-0)=0 := by simpa only [Nat.sub_zero] using hc
  obtain ⟨hq,hlb,hhb,el,eh,eq⟩ :=
    folded_step a K 0 0 0 1 ha hc ha.1 rfl hhigh h0
  have hpositive := ha.2.1
  omega

private theorem grow_4_after_10
    (h x l h' : Nat) (hg : Growth 4 10 1 h x l h') :
    (x=3 ∧ l=0 ∧ h=0) ∨ (x=12 ∧ l=1 ∧ h=1) := by
  rcases hg with ⟨_,hx,_,hh,hl,hh',el,eh,eq⟩
  have hLowRange := decimal_quotient_bounds _ _ el
  have hHighRange := decimal_quotient_bounds _ _ eh
  clear el eh
  have hprior : (10+h)/10=1 := by omega
  rw [hprior] at eq
  have hCases : h=0 ∨ h=1 := by omega
  rcases hCases with rfl | rfl <;> omega

private theorem grow_12_after_3_12
    (e lo h x l h' : Nat)
    (he : (e=3 ∧ lo=0) ∨ (e=12 ∧ lo=1))
    (hg : Growth 12 e lo h x l h') :
    (x=9 ∧ l=0 ∧ h=0 ∧ h'=0) ∨ (x=18 ∧ l=1 ∧ h=1) := by
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases hg with ⟨he,hx,hlo,hh,hl,hh',el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    have hprior : (3+h)/10=0 := by omega
    rw [hprior] at eq
    have hCases : h=0 ∨ h=1 := by omega
    rcases hCases with rfl | rfl <;> omega
  · rcases hg with ⟨he,hx,hlo,hh,hl,hh',el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    have hprior : (12+h)/10=1 := by omega
    rw [hprior] at eq
    have hCases : h=0 ∨ h=1 := by omega
    rcases hCases with rfl | rfl <;> omega

private def NGCell (T lo hi x l h : Nat) : Prop :=
  x≤18 ∧ l≤1 ∧ h≤1 ∧
  l=(x+lo)/10 ∧ hi=(x+h)/10 ∧
  T+10*(l+hi)=2*x+lo+h

private theorem ng_4_0_0
    (x l h : Nat) (hc : NGCell 4 0 0 x l h) :
    x=2 ∧ l=0 ∧ h=0 := by
  rcases hc with ⟨hx,hl,hh,el,eh,eq⟩
  have hLowRange := decimal_quotient_bounds _ _ el
  have hHighRange := decimal_quotient_bounds _ _ eh
  clear el eh
  omega

private theorem ng_18_0_0
    (x l h : Nat) (hc : NGCell 18 0 0 x l h) :
    x=9 ∧ l=0 ∧ h=0 := by
  rcases hc with ⟨hx,hl,hh,el,eh,eq⟩
  have hLowRange := decimal_quotient_bounds _ _ el
  have hHighRange := decimal_quotient_bounds _ _ eh
  clear el eh
  omega

private theorem ng_17_0_1
    (x l h : Nat) (hc : NGCell 17 0 1 x l h) :
    x=18 ∧ l=1 ∧ h=1 := by
  rcases hc with ⟨hx,hl,hh,el,eh,eq⟩
  have hLowRange := decimal_quotient_bounds _ _ el
  have hHighRange := decimal_quotient_bounds _ _ eh
  clear el eh
  omega

private theorem ng_2_0_0
    (x l h : Nat) (hc : NGCell 2 0 0 x l h) :
    x=1 ∧ l=0 ∧ h=0 := by
  rcases hc with ⟨hx,hl,hh,el,eh,eq⟩
  have hLowRange := decimal_quotient_bounds _ _ el
  have hHighRange := decimal_quotient_bounds _ _ eh
  clear el eh
  omega

private theorem ng_9_0_0
    (x l h : Nat) (hc : NGCell 9 0 0 x l h) :
    x=4 ∧ l=0 ∧ h=1 := by
  rcases hc with ⟨hx,hl,hh,el,eh,eq⟩
  have hLowRange := decimal_quotient_bounds _ _ el
  have hHighRange := decimal_quotient_bounds _ _ eh
  clear el eh
  omega

private theorem ng_1_1_1
    (x l h : Nat) (hc : NGCell 1 1 1 x l h) :
    x=10 ∧ l=1 ∧ h=0 := by
  rcases hc with ⟨hx,hl,hh,el,eh,eq⟩
  have hLowRange := decimal_quotient_bounds _ _ el
  have hHighRange := decimal_quotient_bounds _ _ eh
  clear el eh
  omega

private theorem ng_8_1_0
    (x l h : Nat) (hc : NGCell 8 1 0 x l h) :
    x=3 ∧ l=0 ∧ h=1 := by
  rcases hc with ⟨hx,hl,hh,el,eh,eq⟩
  have hLowRange := decimal_quotient_bounds _ _ el
  have hHighRange := decimal_quotient_bounds _ _ eh
  clear el eh
  omega

private theorem ng_15_0_1
    (x l h : Nat) (hc : NGCell 15 0 1 x l h) :
    x=17 ∧ l=1 ∧ h=1 := by
  rcases hc with ⟨hx,hl,hh,el,eh,eq⟩
  have hLowRange := decimal_quotient_bounds _ _ el
  have hHighRange := decimal_quotient_bounds _ _ eh
  clear el eh
  omega

private theorem ng_10_0_0
    (x l h : Nat) (hc : NGCell 10 0 0 x l h) :
    x=5 ∧ l=0 ∧ h=0 := by
  rcases hc with ⟨hx,hl,hh,el,eh,eq⟩
  have hLowRange := decimal_quotient_bounds _ _ el
  have hHighRange := decimal_quotient_bounds _ _ eh
  clear el eh
  omega

private theorem ng_3_0_0
    (x l h : Nat) (hc : NGCell 3 0 0 x l h) :
    x=1 ∧ l=0 ∧ h=1 := by
  rcases hc with ⟨hx,hl,hh,el,eh,eq⟩
  have hLowRange := decimal_quotient_bounds _ _ el
  have hHighRange := decimal_quotient_bounds _ _ eh
  clear el eh
  omega

private theorem ng_5_0_1
    (x l h : Nat) (hc : NGCell 5 0 1 x l h) :
    x=12 ∧ l=1 ∧ h=1 := by
  rcases hc with ⟨hx,hl,hh,el,eh,eq⟩
  have hLowRange := decimal_quotient_bounds _ _ el
  have hHighRange := decimal_quotient_bounds _ _ eh
  clear el eh
  omega

private theorem ng_18_1_0
    (x l h : Nat) (hc : NGCell 18 1 0 x l h) :
    x=8 ∧ l=0 ∧ h=1 := by
  rcases hc with ⟨hx,hl,hh,el,eh,eq⟩
  have hLowRange := decimal_quotient_bounds _ _ el
  have hHighRange := decimal_quotient_bounds _ _ eh
  clear el eh
  omega

private theorem ng_first_sixth
    (p x l h : Nat) (hp : p≤1) (hc : NGCell (3+9*p) 1 1 x l h) :
    x=11+4*p ∧ l=1 ∧ h=p := by
  rcases hc with ⟨hx,hl,hh,el,eh,eq⟩
  have hLowRange := decimal_quotient_bounds _ _ el
  have hHighRange := decimal_quotient_bounds _ _ eh
  clear el eh
  have hCases : p=0 ∨ p=1 := by omega
  rcases hCases with rfl | rfl <;> omega

private theorem ng_second_sixth
    (p x l h : Nat) (hp : p≤1) (hc : NGCell (11+4*p) 1 1 x l h) :
    x=15+2*p ∧ l=1 ∧ h=0 := by
  rcases hc with ⟨hx,hl,hh,el,eh,eq⟩
  have hLowRange := decimal_quotient_bounds _ _ el
  have hHighRange := decimal_quotient_bounds _ _ eh
  clear el eh
  have hCases : p=0 ∨ p=1 := by omega
  rcases hCases with rfl | rfl <;> omega

private theorem ng_third_sixth
    (p x l h : Nat) (hp : p≤1) (hc : NGCell (15+2*p) 0 1 x l h) :
    x=17+p ∧ l=1 ∧ h=1 := by
  rcases hc with ⟨hx,hl,hh,el,eh,eq⟩
  have hLowRange := decimal_quotient_bounds _ _ el
  have hHighRange := decimal_quotient_bounds _ _ eh
  clear el eh
  have hCases : p=0 ∨ p=1 := by omega
  rcases hCases with rfl | rfl <;> omega

private theorem grow_ten_after_nine_or_eighteen
    (e lo H x l H' : Nat)
    (he : (e=9 ∧ lo=0 ∧ H=0) ∨ (e=18 ∧ lo=1))
    (hg : Growth 10 e lo H x l H') :
    (x=1 ∧ l=0 ∧ H=0) ∨ (x=10 ∧ l=1 ∧ H=1) := by
  rcases he with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases hg with ⟨_,hx,_,_,hl,hh,el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    have hprior : (9+0)/10=0 := by decide
    rw [hprior] at eq
    exact Or.inl (by omega)
  · rcases hg with ⟨_,hx,_,hH,hl,hh,el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    have hprior : (18+H)/10=1 := by omega
    rw [hprior] at eq
    have hCases : H=0 ∨ H=1 := by omega
    rcases hCases with rfl | rfl <;> omega

private theorem grow_eight_after_one_or_ten
    (e lo H x l H' : Nat)
    (he : (e=1 ∧ lo=0) ∨ (e=10 ∧ lo=1))
    (hg : Growth 8 e lo H x l H') :
    (x=7 ∧ l=0 ∧ H=0) ∨ (x=16 ∧ l=1 ∧ H=1) := by
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases hg with ⟨_,hx,_,hH,hl,hh,el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    have hprior : (1+H)/10=0 := by omega
    rw [hprior] at eq
    have hCases : H=0 ∨ H=1 := by omega
    rcases hCases with rfl | rfl <;> omega
  · rcases hg with ⟨_,hx,_,hH,hl,hh,el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    have hprior : (10+H)/10=1 := by omega
    rw [hprior] at eq
    have hCases : H=0 ∨ H=1 := by omega
    rcases hCases with rfl | rfl <;> omega

private theorem grow_seventeen_plus_after_seven_or_sixteen
    (p e lo H x l H' : Nat) (hp : p≤1)
    (he : (e=7 ∧ lo=0) ∨ (e=16 ∧ lo=1))
    (hg : Growth (17+p) e lo H x l H') :
    p=0 ∧ e=7 ∧ lo=0 ∧ x=9 ∧ l=0 ∧ H=1 ∧ H'=1 := by
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases hg with ⟨_,hx,_,hH,hl,hh,el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    have hprior : (7+H)/10=0 := by omega
    rw [hprior] at eq
    have hCases : p=0 ∨ p=1 := by omega
    have hHCases : H=0 ∨ H=1 := by omega
    rcases hCases with rfl | rfl <;>
      rcases hHCases with rfl | rfl <;> omega
  · rcases hg with ⟨_,hx,_,hH,hl,hh,el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    have hprior : (16+H)/10=1 := by omega
    rw [hprior] at eq
    have hCases : p=0 ∨ p=1 := by omega
    rcases hCases with rfl | rfl <;> omega

theorem nongrowing_zero_zero_one_prefix_six
    (a : Nat → Nat) (K p : Nat) (ha : Admissible K a)
    (hc : carry a K=0)
    (hK : 6≤K) (hp : p≤1)
    (hprefix : wordPrefix (nextColumns a K) 6=[9,17,1,8,15,3+9*p]) :
    wordPrefix a 6=[4,18,10,3,17,11+4*p] ∧
    wordPrefix (carry a) 7=[0,0,1,1,0,1,1] ∧
    wordPrefix (fun i => carry a (K-i)) 7=[0,1,1,0,1,1,p] := by
  have hv0 : nextColumns a K 0=9 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 6 [9,17,1,8,15,3+9*p] hprefix 0 (by decide)
  have hv1 : nextColumns a K 1=17 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 6 [9,17,1,8,15,3+9*p] hprefix 1 (by decide)
  have hv2 : nextColumns a K 2=1 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 6 [9,17,1,8,15,3+9*p] hprefix 2 (by decide)
  have hv3 : nextColumns a K 3=8 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 6 [9,17,1,8,15,3+9*p] hprefix 3 (by decide)
  have hv4 : nextColumns a K 4=15 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 6 [9,17,1,8,15,3+9*p] hprefix 4 (by decide)
  have hv5 : nextColumns a K 5=3+9*p := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 6 [9,17,1,8,15,3+9*p] hprefix 5 (by decide)
  have hh0 : carry a (K-0)=0 := by simpa only [Nat.sub_zero] using hc
  have cell0 : NGCell (9) 0 0
      (a 0) (carry a 1) (carry a (K-1)) :=
    folded_step a K 0 0 0 (9) ha hc
      (by omega) rfl hh0 hv0
  obtain ⟨ha0,hl1,hh1⟩ := ng_9_0_0 _ _ _ cell0
  have cell1 : NGCell (17) 0 1
      (a 1) (carry a 2) (carry a (K-2)) :=
    folded_step a K 1 0 1 (17) ha hc
      (by omega) hl1 hh1 hv1
  obtain ⟨ha1,hl2,hh2⟩ := ng_17_0_1 _ _ _ cell1
  have cell2 : NGCell (1) 1 1
      (a 2) (carry a 3) (carry a (K-3)) :=
    folded_step a K 2 1 1 (1) ha hc
      (by omega) hl2 hh2 hv2
  obtain ⟨ha2,hl3,hh3⟩ := ng_1_1_1 _ _ _ cell2
  have cell3 : NGCell (8) 1 0
      (a 3) (carry a 4) (carry a (K-4)) :=
    folded_step a K 3 1 0 (8) ha hc
      (by omega) hl3 hh3 hv3
  obtain ⟨ha3,hl4,hh4⟩ := ng_8_1_0 _ _ _ cell3
  have cell4 : NGCell (15) 0 1
      (a 4) (carry a 5) (carry a (K-5)) :=
    folded_step a K 4 0 1 (15) ha hc
      (by omega) hl4 hh4 hv4
  obtain ⟨ha4,hl5,hh5⟩ := ng_15_0_1 _ _ _ cell4
  have cell5 : NGCell (3+9*p) 1 1
      (a 5) (carry a 6) (carry a (K-6)) :=
    folded_step a K 5 1 1 (3+9*p) ha hc
      (by omega) hl5 hh5 hv5
  obtain ⟨ha5,hl6,hh6⟩ := ng_first_sixth p _ _ _ hp cell5
  refine ⟨?_,?_,?_⟩
  · change [a 0,a 1,a 2,a 3,a 4,a 5]=[4,18,10,3,17,11+4*p]
    rw [ha0,ha1,ha2,ha3,ha4,ha5]
  · change [0,carry a 1,carry a 2,carry a 3,carry a 4,carry a 5,carry a 6]=[0,0,1,1,0,1,1]
    rw [hl1,hl2,hl3,hl4,hl5,hl6]
  · change [carry a (K-0),carry a (K-1),carry a (K-2),carry a (K-3),carry a (K-4),carry a (K-5),carry a (K-6)]=[0,1,1,0,1,1,p]
    simp only [Nat.sub_zero,hc,hh1,hh2,hh3,hh4,hh5,hh6]

private theorem incoming_four_eighteen_ten_three_seventeen
    (a : Nat → Nat) (K p : Nat) (ha : Admissible K a)
    (hK : 6≤K) (hp : p≤1)
    (hprefix : wordPrefix (nextColumns a K) 6=[4,18,10,3,17,11+4*p]) :
    carry a K=0 ∧ wordPrefix a 6=[2,9,5,1,18,15+2*p] ∧
    wordPrefix (carry a) 7=[0,0,0,0,0,1,1] ∧
    wordPrefix (fun i => carry a (K-i)) 7=[0,0,0,0,1,1,0] := by
  have hv0 : nextColumns a K 0=4 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 6 [4,18,10,3,17,11+4*p] hprefix 0 (by decide)
  have hv1 : nextColumns a K 1=18 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 6 [4,18,10,3,17,11+4*p] hprefix 1 (by decide)
  have hv2 : nextColumns a K 2=10 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 6 [4,18,10,3,17,11+4*p] hprefix 2 (by decide)
  have hv3 : nextColumns a K 3=3 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 6 [4,18,10,3,17,11+4*p] hprefix 3 (by decide)
  have hv4 : nextColumns a K 4=17 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 6 [4,18,10,3,17,11+4*p] hprefix 4 (by decide)
  have hv5 : nextColumns a K 5=11+4*p := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 6 [4,18,10,3,17,11+4*p] hprefix 5 (by decide)
  have hc : carry a K=0 := no_growth_four_eighteen a K ha (by omega) hv0 hv1
  have hh0 : carry a (K-0)=0 := by simpa only [Nat.sub_zero] using hc
  have cell0 : NGCell (4) 0 0
      (a 0) (carry a 1) (carry a (K-1)) :=
    folded_step a K 0 0 0 (4) ha hc
      (by omega) rfl hh0 hv0
  obtain ⟨ha0,hl1,hh1⟩ := ng_4_0_0 _ _ _ cell0
  have cell1 : NGCell (18) 0 0
      (a 1) (carry a 2) (carry a (K-2)) :=
    folded_step a K 1 0 0 (18) ha hc
      (by omega) hl1 hh1 hv1
  obtain ⟨ha1,hl2,hh2⟩ := ng_18_0_0 _ _ _ cell1
  have cell2 : NGCell (10) 0 0
      (a 2) (carry a 3) (carry a (K-3)) :=
    folded_step a K 2 0 0 (10) ha hc
      (by omega) hl2 hh2 hv2
  obtain ⟨ha2,hl3,hh3⟩ := ng_10_0_0 _ _ _ cell2
  have cell3 : NGCell (3) 0 0
      (a 3) (carry a 4) (carry a (K-4)) :=
    folded_step a K 3 0 0 (3) ha hc
      (by omega) hl3 hh3 hv3
  obtain ⟨ha3,hl4,hh4⟩ := ng_3_0_0 _ _ _ cell3
  have cell4 : NGCell (17) 0 1
      (a 4) (carry a 5) (carry a (K-5)) :=
    folded_step a K 4 0 1 (17) ha hc
      (by omega) hl4 hh4 hv4
  obtain ⟨ha4,hl5,hh5⟩ := ng_17_0_1 _ _ _ cell4
  have cell5 : NGCell (11+4*p) 1 1
      (a 5) (carry a 6) (carry a (K-6)) :=
    folded_step a K 5 1 1 (11+4*p) ha hc
      (by omega) hl5 hh5 hv5
  obtain ⟨ha5,hl6,hh6⟩ := ng_second_sixth p _ _ _ hp cell5
  refine ⟨hc,?_ ,?_,?_⟩
  · change [a 0,a 1,a 2,a 3,a 4,a 5]=[2,9,5,1,18,15+2*p]
    rw [ha0,ha1,ha2,ha3,ha4,ha5]
  · change [0,carry a 1,carry a 2,carry a 3,carry a 4,carry a 5,carry a 6]=[0,0,0,0,0,1,1]
    rw [hl1,hl2,hl3,hl4,hl5,hl6]
  · change [carry a (K-0),carry a (K-1),carry a (K-2),carry a (K-3),carry a (K-4),carry a (K-5),carry a (K-6)]=[0,0,0,0,1,1,0]
    simp only [Nat.sub_zero,hc,hh1,hh2,hh3,hh4,hh5,hh6]

private theorem incoming_two_nine_five_one_eighteen
    (a : Nat → Nat) (K p : Nat) (ha : Admissible K a)
    (hK : 6≤K) (hp : p≤1)
    (hprefix : wordPrefix (nextColumns a K) 6=[2,9,5,1,18,15+2*p]) :
    carry a K=0 ∧ wordPrefix a 6=[1,4,12,10,8,17+p] ∧
    wordPrefix (carry a) 7=[0,0,0,1,1,0,1] ∧
    wordPrefix (fun i => carry a (K-i)) 7=[0,0,1,1,0,1,1] := by
  have hv0 : nextColumns a K 0=2 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 6 [2,9,5,1,18,15+2*p] hprefix 0 (by decide)
  have hv1 : nextColumns a K 1=9 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 6 [2,9,5,1,18,15+2*p] hprefix 1 (by decide)
  have hv2 : nextColumns a K 2=5 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 6 [2,9,5,1,18,15+2*p] hprefix 2 (by decide)
  have hv3 : nextColumns a K 3=1 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 6 [2,9,5,1,18,15+2*p] hprefix 3 (by decide)
  have hv4 : nextColumns a K 4=18 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 6 [2,9,5,1,18,15+2*p] hprefix 4 (by decide)
  have hv5 : nextColumns a K 5=15+2*p := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 6 [2,9,5,1,18,15+2*p] hprefix 5 (by decide)
  have hc : carry a K=0 := no_growth_two_nine_five a K ha (by omega) hv0 hv1 hv2
  have hh0 : carry a (K-0)=0 := by simpa only [Nat.sub_zero] using hc
  have cell0 : NGCell (2) 0 0
      (a 0) (carry a 1) (carry a (K-1)) :=
    folded_step a K 0 0 0 (2) ha hc
      (by omega) rfl hh0 hv0
  obtain ⟨ha0,hl1,hh1⟩ := ng_2_0_0 _ _ _ cell0
  have cell1 : NGCell (9) 0 0
      (a 1) (carry a 2) (carry a (K-2)) :=
    folded_step a K 1 0 0 (9) ha hc
      (by omega) hl1 hh1 hv1
  obtain ⟨ha1,hl2,hh2⟩ := ng_9_0_0 _ _ _ cell1
  have cell2 : NGCell (5) 0 1
      (a 2) (carry a 3) (carry a (K-3)) :=
    folded_step a K 2 0 1 (5) ha hc
      (by omega) hl2 hh2 hv2
  obtain ⟨ha2,hl3,hh3⟩ := ng_5_0_1 _ _ _ cell2
  have cell3 : NGCell (1) 1 1
      (a 3) (carry a 4) (carry a (K-4)) :=
    folded_step a K 3 1 1 (1) ha hc
      (by omega) hl3 hh3 hv3
  obtain ⟨ha3,hl4,hh4⟩ := ng_1_1_1 _ _ _ cell3
  have cell4 : NGCell (18) 1 0
      (a 4) (carry a 5) (carry a (K-5)) :=
    folded_step a K 4 1 0 (18) ha hc
      (by omega) hl4 hh4 hv4
  obtain ⟨ha4,hl5,hh5⟩ := ng_18_1_0 _ _ _ cell4
  have cell5 : NGCell (15+2*p) 0 1
      (a 5) (carry a 6) (carry a (K-6)) :=
    folded_step a K 5 0 1 (15+2*p) ha hc
      (by omega) hl5 hh5 hv5
  obtain ⟨ha5,hl6,hh6⟩ := ng_third_sixth p _ _ _ hp cell5
  refine ⟨hc,?_ ,?_,?_⟩
  · change [a 0,a 1,a 2,a 3,a 4,a 5]=[1,4,12,10,8,17+p]
    rw [ha0,ha1,ha2,ha3,ha4,ha5]
  · change [0,carry a 1,carry a 2,carry a 3,carry a 4,carry a 5,carry a 6]=[0,0,0,1,1,0,1]
    rw [hl1,hl2,hl3,hl4,hl5,hl6]
  · change [carry a (K-0),carry a (K-1),carry a (K-2),carry a (K-3),carry a (K-4),carry a (K-5),carry a (K-6)]=[0,0,1,1,0,1,1]
    simp only [Nat.sub_zero,hc,hh1,hh2,hh3,hh4,hh5,hh6]

theorem incoming_one_four_twelve_ten_eight_terminal
    (a : Nat → Nat) (K p : Nat) (ha : Admissible K a)
    (hK : 6≤K) (hp : p≤1)
    (hprefix : wordPrefix (nextColumns a K) 6=[1,4,12,10,8,17+p]) :
    carry a K=1 ∧ p=0 ∧
    ∃ b c d : Nat, b≤1 ∧ c≤1 ∧ d≤1 ∧
      wordPrefix a 6=[10,3+9*b,9+9*c,1+9*d,7,9] ∧
      wordPrefix (carry a) 7=[0,1,b,c,d,0,0] ∧
      wordPrefix (fun i => carry a (K-i)) 7=[1,b,c,d,0,1,1] ∧
      (c=0 → b=0 ∧ d=0) := by
  have hv0 : nextColumns a K 0=1 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 6 [1,4,12,10,8,17+p] hprefix 0 (by decide)
  have hv1 : nextColumns a K 1=4 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 6 [1,4,12,10,8,17+p] hprefix 1 (by decide)
  have hv2 : nextColumns a K 2=12 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 6 [1,4,12,10,8,17+p] hprefix 2 (by decide)
  have hv3 : nextColumns a K 3=10 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 6 [1,4,12,10,8,17+p] hprefix 3 (by decide)
  have hv4 : nextColumns a K 4=8 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 6 [1,4,12,10,8,17+p] hprefix 4 (by decide)
  have hv5 : nextColumns a K 5=17+p := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 6 [1,4,12,10,8,17+p] hprefix 5 (by decide)
  have hb := carry_bounded a K ha.2.2.1
  have hterminal := hb K (Nat.le_refl K)
  have hc : carry a K=1 := by
    by_cases hz : carry a K=0
    · exact False.elim (ordinary_head_one_false a K ha hz hv0)
    · omega
  obtain ⟨hx0,hlow,hlabel,hhigh,hback⟩ := overflow_head a K 1 ha hc hv0
  have hpositive := ha.2.1
  have hLowRange := decimal_quotient_bounds _ _ hlow
  have ha0 : a 0=10 := by omega
  have hl1 : carry a 1=1 := by omega
  have g1 := growth_at a K 1 ha hc (by decide) (by omega)
  simp only [Nat.reduceSub,Nat.reduceAdd] at g1
  rw [hv1,ha0,hl1] at g1
  have g2 := growth_at a K 2 ha hc (by decide) (by omega)
  simp only [Nat.reduceSub,Nat.reduceAdd] at g2
  rw [hv2] at g2
  have g3 := growth_at a K 3 ha hc (by decide) (by omega)
  simp only [Nat.reduceSub,Nat.reduceAdd] at g3
  rw [hv3] at g3
  have g4 := growth_at a K 4 ha hc (by decide) (by omega)
  simp only [Nat.reduceSub,Nat.reduceAdd] at g4
  rw [hv4] at g4
  have g5 := growth_at a K 5 ha hc (by decide) (by omega)
  simp only [Nat.reduceSub,Nat.reduceAdd] at g5
  rw [hv5] at g5
  have c1 := grow_4_after_10 _ _ _ _ g1
  have pair1 : (a 1=3 ∧ carry a 2=0) ∨ (a 1=12 ∧ carry a 2=1) := by
    rcases c1 with ⟨hx,hl,hh⟩ | ⟨hx,hl,hh⟩
    · exact Or.inl ⟨hx,hl⟩
    · exact Or.inr ⟨hx,hl⟩
  have c2 := grow_12_after_3_12 _ _ _ _ _ _ pair1 g2
  have pair2 : (a 2=9 ∧ carry a 3=0 ∧ carry a (K-3)=0) ∨
      (a 2=18 ∧ carry a 3=1) := by
    rcases c2 with ⟨hx,hl,hh,hnext⟩ | ⟨hx,hl,hh⟩
    · exact Or.inl ⟨hx,hl,hnext⟩
    · exact Or.inr ⟨hx,hl⟩
  have c3 := grow_ten_after_nine_or_eighteen _ _ _ _ _ _ pair2 g3
  have pair3 : (a 3=1 ∧ carry a 4=0) ∨ (a 3=10 ∧ carry a 4=1) := by
    rcases c3 with ⟨hx,hl,hh⟩ | ⟨hx,hl,hh⟩
    · exact Or.inl ⟨hx,hl⟩
    · exact Or.inr ⟨hx,hl⟩
  have c4 := grow_eight_after_one_or_ten _ _ _ _ _ _ pair3 g4
  have pair4 : (a 4=7 ∧ carry a 5=0) ∨ (a 4=16 ∧ carry a 5=1) := by
    rcases c4 with ⟨hx,hl,hh⟩ | ⟨hx,hl,hh⟩
    · exact Or.inl ⟨hx,hl⟩
    · exact Or.inr ⟨hx,hl⟩
  obtain ⟨hp0,ha4,hl5,ha5,hl6,hh5,hh6⟩ :=
    grow_seventeen_plus_after_seven_or_sixteen p _ _ _ _ _ _ hp pair4 g5
  have hh4 : carry a (K-4)=0 := by
    rcases c4 with ⟨hx,hl,hh⟩ | ⟨hx,hl,hh⟩ <;> omega
  have prof1 : a 1=3+9*carry a 2 ∧ carry a (K-1)=carry a 2 := by
    rcases c1 with ⟨hx,hl,hh⟩ | ⟨hx,hl,hh⟩ <;> omega
  have prof2 : a 2=9+9*carry a 3 ∧ carry a (K-2)=carry a 3 := by
    rcases c2 with ⟨hx,hl,hh,hnext⟩ | ⟨hx,hl,hh⟩ <;> omega
  have prof3 : a 3=1+9*carry a 4 ∧ carry a (K-3)=carry a 4 := by
    rcases c3 with ⟨hx,hl,hh⟩ | ⟨hx,hl,hh⟩ <;> omega
  have small : carry a 3=0 → carry a 2=0 ∧ carry a 4=0 := by
    intro hz
    have ha2 : a 2=9 := by omega
    have hforward := g2.low
    rw [ha2,hz] at hforward
    have hb2 := hb 2 (by omega)
    have hlow2 : carry a 2=0 := by omega
    have hhigh3 : carry a (K-3)=0 := by
      rcases c2 with ⟨hx,hl,hh,hnext⟩ | ⟨hx,hl,hh⟩ <;> omega
    exact ⟨hlow2,by omega⟩
  refine ⟨hc,hp0,carry a 2,carry a 3,carry a 4,
    hb 2 (by omega),hb 3 (by omega),hb 4 (by omega),?_,?_,?_,small⟩
  · change [a 0,a 1,a 2,a 3,a 4,a 5]=
      [10,3+9*carry a 2,9+9*carry a 3,1+9*carry a 4,7,9]
    rw [ha0,prof1.1,prof2.1,prof3.1,ha4,ha5]
  · change [0,carry a 1,carry a 2,carry a 3,carry a 4,carry a 5,carry a 6]=
      [0,1,carry a 2,carry a 3,carry a 4,0,0]
    rw [hl1,hl5,hl6]
  · change [carry a (K-0),carry a (K-1),carry a (K-2),carry a (K-3),
      carry a (K-4),carry a (K-5),carry a (K-6)]=
      [1,carry a 2,carry a 3,carry a 4,0,1,1]
    simp only [Nat.sub_zero,hc,prof1.2,prof2.2,prof3.2,hh4,hh5,hh6]

private theorem six_prefix_congr
    (q r : Nat → Nat) (W : Nat) (hW : 6≤W)
    (h : ∀ i, i<W → q i=r i) : wordPrefix q 6=wordPrefix r 6 := by
  change [q 0,q 1,q 2,q 3,q 4,q 5]=[r 0,r 1,r 2,r 3,r 4,r 5]
  rw [h 0 (by omega),h 1 (by omega),h 2 (by omega),
    h 3 (by omega),h 4 (by omega),h 5 (by omega)]

private theorem previous_zero_profile
    (s W : Nat) (v : Nat → Nat) (p q lo hi : List Nat)
    (hs : 0<s) (hW : 7≤W) (hv : Canonical (orbit 196 s) v W)
    (hp : wordPrefix (columnSum v W) 6=p)
    (hclass : ∀ (a : Nat → Nat) (K : Nat),
      Admissible K a → 6≤K → wordPrefix (nextColumns a K) 6=p →
      carry a K=0 ∧ wordPrefix a 6=q ∧
        wordPrefix (carry a) 7=lo ∧ wordPrefix (fun i => carry a (K-i)) 7=hi) :
    ∃ z : Nat → Nat, Canonical (orbit 196 (s-1)) z W ∧
      carry (columnSum z W) W=0 ∧ nextWidth (columnSum z W) W=W ∧
      wordPrefix (columnSum z W) 6=q ∧
      wordPrefix (carry (columnSum z W)) 7=lo ∧
      wordPrefix (fun i => carry (columnSum z W) (W-i)) 7=hi ∧
      (∀ i, i<W → output (columnSum z W) i=v i) ∧
      (∀ i, i<W → nextColumns (columnSum z W) W i=columnSum v W i) := by
  obtain ⟨z,K,hz,hwidth,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns s W v hs hv
  have ha : Admissible K (columnSum z K) :=
    NormalizationBridge.canonical_admissible _ _ _ hz
  have hmax : nextWidth (columnSum z K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 6≤K := by omega
  have hpnext : wordPrefix (nextColumns (columnSum z K) K) 6=p :=
    (six_prefix_congr _ _ W (by omega) hcols).trans hp
  obtain ⟨hc,hq,hlo,hhi⟩ := hclass (columnSum z K) K ha hK hpnext
  have hKW : K=W := by simpa only [nextWidth,hc,ite_true] using hwidth
  have hzW : Canonical (orbit 196 (s-1)) z W := by simpa only [hKW] using hz
  have hcW : carry (columnSum z W) W=0 := by simpa only [hKW] using hc
  have hwW : nextWidth (columnSum z W) W=W := by simpa only [hKW] using hwidth
  have hqW : wordPrefix (columnSum z W) 6=q := by simpa only [hKW] using hq
  have hloW : wordPrefix (carry (columnSum z W)) 7=lo := by simpa only [hKW] using hlo
  have hhiW : wordPrefix (fun i => carry (columnSum z W) (W-i)) 7=hi := by
    simpa only [hKW] using hhi
  have hcolsW : ∀ i, i<W → nextColumns (columnSum z W) W i=columnSum v W i := by
    simpa only [hKW] using hcols
  have hnext := canonical_next_no_overflow (orbit 196 (s-1)) z W hzW hcW
  change Canonical (orbit 196 ((s-1)+1)) (output (columnSum z W)) W at hnext
  rw [show (s-1)+1=s by omega] at hnext
  obtain ⟨_,hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique hnext hv
  exact ⟨z,hzW,hcW,hwW,hqW,hloW,hhiW,hdigits,hcolsW⟩

theorem supplied_nongrowing_zero_zero_one_sixth_bit
    (s W p : Nat) (z v : Nat → Nat)
    (hs : 3≤s) (hW : 7≤W)
    (hz : Canonical (orbit 196 s) z W)
    (hc : carry (columnSum z W) W=0) (hp : p≤1)
    (hcols : ∀ i, i<W →
      nextColumns (columnSum z W) W i=columnSum v W i)
    (hprefix : wordPrefix (columnSum v W) 6=[9,17,1,8,15,3+9*p]) :
    p=0 ∧
    wordPrefix (columnSum z W) 6=[4,18,10,3,17,11+4*p] ∧
    wordPrefix (carry (columnSum z W)) 7=[0,0,1,1,0,1,1] ∧
    wordPrefix (fun i => carry (columnSum z W) (W-i)) 7=[0,1,1,0,1,1,p] ∧
    (∀ i, i<W → nextColumns (columnSum z W) W i=columnSum v W i) ∧
    ∃ y x r : Nat → Nat,
      Canonical (orbit 196 (s-1)) y W ∧
      carry (columnSum y W) W=0 ∧ nextWidth (columnSum y W) W=W ∧
      wordPrefix (columnSum y W) 6=[2,9,5,1,18,15+2*p] ∧
      wordPrefix (carry (columnSum y W)) 7=[0,0,0,0,0,1,1] ∧
      wordPrefix (fun i => carry (columnSum y W) (W-i)) 7=[0,0,0,0,1,1,0] ∧
      (∀ i, i<W → output (columnSum y W) i=z i) ∧
      (∀ i, i<W → nextColumns (columnSum y W) W i=columnSum z W i) ∧
      Canonical (orbit 196 (s-2)) x W ∧
      carry (columnSum x W) W=0 ∧ nextWidth (columnSum x W) W=W ∧
      wordPrefix (columnSum x W) 6=[1,4,12,10,8,17+p] ∧
      wordPrefix (carry (columnSum x W)) 7=[0,0,0,1,1,0,1] ∧
      wordPrefix (fun i => carry (columnSum x W) (W-i)) 7=[0,0,1,1,0,1,1] ∧
      (∀ i, i<W → output (columnSum x W) i=y i) ∧
      (∀ i, i<W → nextColumns (columnSum x W) W i=columnSum y W i) ∧
      Canonical (orbit 196 (s-3)) r (W-1) ∧
      carry (columnSum r (W-1)) (W-1)=1 ∧
      nextWidth (columnSum r (W-1)) (W-1)=W ∧
      (∀ i, i<W → extended (columnSum r (W-1)) (W-1) i=x i) ∧
      (∀ i, i<W → nextColumns (columnSum r (W-1)) (W-1) i=columnSum x W i) ∧
      (∃ b c d : Nat, b≤1 ∧ c≤1 ∧ d≤1 ∧
        wordPrefix (columnSum r (W-1)) 6=[10,3+9*b,9+9*c,1+9*d,7,9] ∧
        wordPrefix (carry (columnSum r (W-1))) 7=[0,1,b,c,d,0,0] ∧
        wordPrefix (fun i => carry (columnSum r (W-1)) ((W-1)-i)) 7=
          [1,b,c,d,0,1,1] ∧
        (c=0 → b=0 ∧ d=0)) := by
  have ha : Admissible W (columnSum z W) :=
    NormalizationBridge.canonical_admissible _ _ _ hz
  have hnext : wordPrefix (nextColumns (columnSum z W) W) 6=
      [9,17,1,8,15,3+9*p] :=
    (six_prefix_congr _ _ W (by omega) hcols).trans hprefix
  obtain ⟨hpz,hlz,hhz⟩ :=
    nongrowing_zero_zero_one_prefix_six (columnSum z W) W p ha hc (by omega) hp hnext
  obtain ⟨y,hy,hcy,hwy,hpy,hly,hhy,hoy,hjy⟩ :=
    previous_zero_profile s W z
      [4,18,10,3,17,11+4*p] [2,9,5,1,18,15+2*p]
      [0,0,0,0,0,1,1] [0,0,0,0,1,1,0]
      (by omega) hW hz hpz
      (fun a K ha hK ht =>
        incoming_four_eighteen_ten_three_seventeen a K p ha hK hp ht)
  obtain ⟨x,hx,hcx,hwx,hpx,hlx,hhx,hox,hjx⟩ :=
    previous_zero_profile (s-1) W y
      [2,9,5,1,18,15+2*p] [1,4,12,10,8,17+p]
      [0,0,0,1,1,0,1] [0,0,1,1,0,1,1]
      (by omega) hW hy hpy
      (fun a K ha hK ht =>
        incoming_two_nine_five_one_eighteen a K p ha hK hp ht)
  rw [show (s-1)-1=s-2 by omega] at hx
  obtain ⟨r,K,hr,hwidth,hrcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns (s-2) W x (by omega) hx
  rw [show (s-2)-1=s-3 by omega] at hr
  have har : Admissible K (columnSum r K) :=
    NormalizationBridge.canonical_admissible _ _ _ hr
  have hmax : nextWidth (columnSum r K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 6≤K := by omega
  have hrtarget : wordPrefix (nextColumns (columnSum r K) K) 6=
      [1,4,12,10,8,17+p] :=
    (six_prefix_congr _ _ W (by omega) hrcols).trans hpx
  obtain ⟨hcr,hp0,hprofile⟩ :=
    incoming_one_four_twelve_ten_eight_terminal (columnSum r K) K p har hK hp hrtarget
  have hKWplus : K+1=W := by simpa [nextWidth,hcr] using hwidth
  have hKW : K=W-1 := by omega
  have hn := canonical_next_overflow (orbit 196 (s-3)) r K hr hcr
  change Canonical (orbit 196 ((s-3)+1))
    (extended (columnSum r K) K) (K+1) at hn
  rw [show (s-3)+1=s-2 by omega,hKWplus] at hn
  obtain ⟨_,hrdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique hn hx
  simp only [hKW] at hr hcr hwidth hrcols hrdigits hprofile
  exact ⟨hp0,hpz,hlz,hhz,hcols,y,x,r,
    hy,hcy,hwy,hpy,hly,hhy,hoy,hjy,
    hx,hcx,hwx,hpx,hlx,hhx,hox,hjx,
    hr,hcr,hwidth,hrdigits,hrcols,hprofile⟩

theorem late_supplied_nongrowing_zero_zero_one_sixth_bit
    (t W p : Nat) (z v : Nat → Nat)
    (ht : 110≤t) (hW : 28≤W)
    (hz : Canonical (orbit 196 (t-6)) z W)
    (hc : carry (columnSum z W) W=0) (hp : p≤1)
    (hcols : ∀ i, i<W →
      nextColumns (columnSum z W) W i=columnSum v W i)
    (hprefix : wordPrefix (columnSum v W) 6=[9,17,1,8,15,3+9*p]) :
    p=0 ∧
    wordPrefix (columnSum z W) 6=[4,18,10,3,17,11+4*p] ∧
    wordPrefix (carry (columnSum z W)) 7=[0,0,1,1,0,1,1] ∧
    wordPrefix (fun i => carry (columnSum z W) (W-i)) 7=[0,1,1,0,1,1,p] ∧
    (∀ i, i<W → nextColumns (columnSum z W) W i=columnSum v W i) ∧
    ∃ y x r : Nat → Nat,
      Canonical (orbit 196 (t-7)) y W ∧
      carry (columnSum y W) W=0 ∧ nextWidth (columnSum y W) W=W ∧
      wordPrefix (columnSum y W) 6=[2,9,5,1,18,15+2*p] ∧
      wordPrefix (carry (columnSum y W)) 7=[0,0,0,0,0,1,1] ∧
      wordPrefix (fun i => carry (columnSum y W) (W-i)) 7=[0,0,0,0,1,1,0] ∧
      (∀ i, i<W → output (columnSum y W) i=z i) ∧
      (∀ i, i<W → nextColumns (columnSum y W) W i=columnSum z W i) ∧
      Canonical (orbit 196 (t-8)) x W ∧
      carry (columnSum x W) W=0 ∧ nextWidth (columnSum x W) W=W ∧
      wordPrefix (columnSum x W) 6=[1,4,12,10,8,17+p] ∧
      wordPrefix (carry (columnSum x W)) 7=[0,0,0,1,1,0,1] ∧
      wordPrefix (fun i => carry (columnSum x W) (W-i)) 7=[0,0,1,1,0,1,1] ∧
      (∀ i, i<W → output (columnSum x W) i=y i) ∧
      (∀ i, i<W → nextColumns (columnSum x W) W i=columnSum y W i) ∧
      Canonical (orbit 196 (t-9)) r (W-1) ∧
      carry (columnSum r (W-1)) (W-1)=1 ∧
      nextWidth (columnSum r (W-1)) (W-1)=W ∧
      (∀ i, i<W → extended (columnSum r (W-1)) (W-1) i=x i) ∧
      (∀ i, i<W → nextColumns (columnSum r (W-1)) (W-1) i=columnSum x W i) ∧
      (∃ b c d : Nat, b≤1 ∧ c≤1 ∧ d≤1 ∧
        wordPrefix (columnSum r (W-1)) 6=[10,3+9*b,9+9*c,1+9*d,7,9] ∧
        wordPrefix (carry (columnSum r (W-1))) 7=[0,1,b,c,d,0,0] ∧
        wordPrefix (fun i => carry (columnSum r (W-1)) ((W-1)-i)) 7=
          [1,b,c,d,0,1,1] ∧
        (c=0 → b=0 ∧ d=0)) := by
  have h := supplied_nongrowing_zero_zero_one_sixth_bit
    (t-6) W p z v (by omega) (by omega) hz hc hp hcols hprefix
  simpa only [show (t-6)-1=t-7 by omega,
    show (t-6)-2=t-8 by omega,show (t-6)-3=t-9 by omega] using h

#print axioms nongrowing_zero_zero_one_prefix_six
#print axioms incoming_one_four_twelve_ten_eight_terminal
#print axioms supplied_nongrowing_zero_zero_one_sixth_bit
#print axioms late_supplied_nongrowing_zero_zero_one_sixth_bit

end P196Research82.BWideCThreeNongrowingZeroZeroOne
