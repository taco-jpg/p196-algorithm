import P196.Direct196Overflow.ZeroGapASecondActual

/-!
SOURCE_ONLY_UNCOMPILED. Necessary ancestry restrictions for the remaining
nongrowing Fourteen prefix with first bit zero and second bit one.
All functions named a below are paired coefficients, not individual digits.
The first private section is copied literally from frozen corrected Prefix83
source cb7273920e19f9d3dbb217cd7636db651afaf8b2, without diagnostic commands.
This new module has not been compiled or admitted. No native execution,
inverse search, orbit evaluation, or successor computation was performed.
-/
namespace P196Research82.BWideCThreeNongrowingZeroOne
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

private theorem ordinary_head_one_false
    (a : Nat → Nat) (K : Nat) (ha : Admissible K a)
    (hc : carry a K=0) (h0 : nextColumns a K 0=1) : False := by
  have hhigh : carry a (K-0)=0 := by simpa only [Nat.sub_zero] using hc
  obtain ⟨hq,hlb,hhb,el,eh,eq⟩ :=
    folded_step a K 0 0 0 1 ha hc ha.1 rfl hhigh h0
  have hpositive := ha.2.1
  omega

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

private theorem grow_11_after_9_18
    (e lo h x l h' : Nat)
    (he : (e=9 ∧ lo=0 ∧ h=0) ∨ (e=18 ∧ lo=1))
    (hg : Growth 11 e lo h x l h') :
    (x=2 ∧ l=0 ∧ h=0) ∨ (x=11 ∧ l=1 ∧ h=1) := by
  rcases he with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases hg with ⟨he,hx,hlo,hh,hl,hh',el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    have hprior : (9+0)/10=0 := by omega
    rw [hprior] at eq
    omega
  · rcases hg with ⟨he,hx,hlo,hh,hl,hh',el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    have hprior : (18+h)/10=1 := by omega
    rw [hprior] at eq
    have hCases : h=0 ∨ h=1 := by omega
    rcases hCases with rfl | rfl <;> omega

private theorem grow_10_after_2_11
    (e lo h x l h' : Nat)
    (he : (e=2 ∧ lo=0) ∨ (e=11 ∧ lo=1))
    (hg : Growth 10 e lo h x l h') :
    (x=8 ∧ l=0 ∧ h=0) ∨ (x=17 ∧ l=1 ∧ h=1) := by
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases hg with ⟨he,hx,hlo,hh,hl,hh',el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    have hprior : (2+h)/10=0 := by omega
    rw [hprior] at eq
    have hCases : h=0 ∨ h=1 := by omega
    rcases hCases with rfl | rfl <;> omega
  · rcases hg with ⟨he,hx,hlo,hh,hl,hh',el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    have hprior : (11+h)/10=1 := by omega
    rw [hprior] at eq
    have hCases : h=0 ∨ h=1 := by omega
    rcases hCases with rfl | rfl <;> omega

private def NGCell (T lo hi x l h : Nat) : Prop :=
  x≤18 ∧ l≤1 ∧ h≤1 ∧
  l=(x+lo)/10 ∧ hi=(x+h)/10 ∧
  T+10*(l+hi)=2*x+lo+h

private theorem grow_eleven_after_two_or_eleven
    (e lo h x l h' : Nat)
    (he : (e=2 ∧ lo=0) ∨ (e=11 ∧ lo=1))
    (hg : Growth 11 e lo h x l h') :
    (x=9 ∧ l=0 ∧ h=0 ∧ h'=0) ∨ (x=18 ∧ l=1 ∧ h=1) := by
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases hg with ⟨he,hx,hlo,hh,hl,hh',el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    have hprior : (2+h)/10=0 := by omega
    rw [hprior] at eq
    have hCases : h=0 ∨ h=1 := by omega
    rcases hCases with rfl | rfl <;> omega
  · rcases hg with ⟨he,hx,hlo,hh,hl,hh',el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    have hprior : (11+h)/10=1 := by omega
    rw [hprior] at eq
    have hCases : h=0 ∨ h=1 := by omega
    rcases hCases with rfl | rfl <;> omega

private theorem grow_after_eight_or_seventeen_lower_bound
    (T e lo h x l h' : Nat)
    (he : (e=8 ∧ lo=0) ∨ (e=17 ∧ lo=1))
    (hg : Growth T e lo h x l h') : 7≤T := by
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases hg with ⟨he,hx,hlo,hh,hl,hh',el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    have hprior : (8+h)/10=0 := by omega
    rw [hprior] at eq
    omega
  · rcases hg with ⟨he,hx,hlo,hh,hl,hh',el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    have hprior : (17+h)/10=1 := by omega
    rw [hprior] at eq
    omega

private theorem grow_after_nine_or_eighteen_lower_bound
    (T e lo h x l h' : Nat)
    (he : (e=9 ∧ lo=0 ∧ h=0) ∨ (e=18 ∧ lo=1))
    (hg : Growth T e lo h x l h') :
    8≤T ∧ (T=8 → e=18 ∧ lo=1 ∧ x=9 ∧ l=1 ∧ h=0 ∧ h'=0) := by
  rcases he with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases hg with ⟨he,hx,hlo,hh,hl,hh',el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    have hprior : (9+0)/10=0 := by decide
    rw [hprior] at eq
    constructor
    · omega
    · intro hT
      omega
  · rcases hg with ⟨he,hx,hlo,hh,hl,hh',el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    have hprior : (18+h)/10=1 := by omega
    rw [hprior] at eq
    constructor
    · omega
    · intro hT
      have hCases : h=0 ∨ h=1 := by omega
      rcases hCases with rfl | rfl <;> omega

private theorem first_five_profile
    (a : Nat → Nat) (K eta : Nat) (ha : Admissible K a)
    (hc : carry a K=0) (hK : 5≤K) (heta : eta≤1)
    (hp : wordPrefix (nextColumns a K) 5=[9,17,1,17,6+9*eta]) :
    wordPrefix a 5=[4,18,10,8,3+4*eta] ∧
    wordPrefix (carry a) 6=[0,0,1,1,0,0] ∧
    wordPrefix (fun i => carry a (K-i)) 6=[0,1,1,0,0,eta] := by
  have hl0 : carry a 0=0 := rfl
  have hh0 : carry a (K-0)=0 := by simpa only [Nat.sub_zero] using hc
  have hp0 : nextColumns a K 0=9 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 5 [9,17,1,17,6+9*eta] hp 0 (by decide)
  have cell0 := folded_step a K 0 0 0 9
    ha hc (by omega) hl0 hh0 hp0
  have out0 : a 0=4 ∧ carry a 1=0 ∧
      carry a (K-1)=1 := by
    simp only [Nat.reduceAdd,Nat.reduceSub] at cell0
    rcases cell0 with ⟨hq,hlb,hhb,el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    omega
  obtain ⟨ha0,hl1,hh1⟩ := out0
  have hp1 : nextColumns a K 1=17 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 5 [9,17,1,17,6+9*eta] hp 1 (by decide)
  have cell1 := folded_step a K 1 0 1 17
    ha hc (by omega) hl1 hh1 hp1
  have out1 : a 1=18 ∧ carry a 2=1 ∧
      carry a (K-2)=1 := by
    simp only [Nat.reduceAdd,Nat.reduceSub] at cell1
    rcases cell1 with ⟨hq,hlb,hhb,el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    omega
  obtain ⟨ha1,hl2,hh2⟩ := out1
  have hp2 : nextColumns a K 2=1 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 5 [9,17,1,17,6+9*eta] hp 2 (by decide)
  have cell2 := folded_step a K 2 1 1 1
    ha hc (by omega) hl2 hh2 hp2
  have out2 : a 2=10 ∧ carry a 3=1 ∧
      carry a (K-3)=0 := by
    simp only [Nat.reduceAdd,Nat.reduceSub] at cell2
    rcases cell2 with ⟨hq,hlb,hhb,el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    omega
  obtain ⟨ha2,hl3,hh3⟩ := out2
  have hp3 : nextColumns a K 3=17 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 5 [9,17,1,17,6+9*eta] hp 3 (by decide)
  have cell3 := folded_step a K 3 1 0 17
    ha hc (by omega) hl3 hh3 hp3
  have out3 : a 3=8 ∧ carry a 4=0 ∧
      carry a (K-4)=0 := by
    simp only [Nat.reduceAdd,Nat.reduceSub] at cell3
    rcases cell3 with ⟨hq,hlb,hhb,el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    omega
  obtain ⟨ha3,hl4,hh4⟩ := out3
  have hp4 : nextColumns a K 4=6+9*eta := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 5 [9,17,1,17,6+9*eta] hp 4 (by decide)
  have cell4 := folded_step a K 4 0 0 (6+9*eta)
    ha hc (by omega) hl4 hh4 hp4
  have out4 : a 4=3+4*eta ∧ carry a 5=0 ∧
      carry a (K-5)=eta := by
    simp only [Nat.reduceAdd,Nat.reduceSub] at cell4
    rcases cell4 with ⟨hq,hlb,hhb,el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    have hCases : eta=0 ∨ eta=1 := by omega
    rcases hCases with rfl | rfl <;> omega
  obtain ⟨ha4,hl5,hh5⟩ := out4
  refine ⟨?_,?_,?_⟩
  · change [a 0,a 1,a 2,a 3,a 4]=[4,18,10,8,3+4*eta]
    rw [ha0,ha1,ha2,ha3,ha4]
  · change [carry a 0,carry a 1,carry a 2,carry a 3,carry a 4,carry a 5]=[0,0,1,1,0,0]
    rw [hl0,hl1,hl2,hl3,hl4,hl5]
  · change [carry a (K-0),carry a (K-1),carry a (K-2),
      carry a (K-3),carry a (K-4),carry a (K-5)]=[0,1,1,0,0,eta]
    rw [hh0,hh1,hh2,hh3,hh4,hh5]

private theorem second_five_profile
    (a : Nat → Nat) (K eta : Nat) (ha : Admissible K a)
    (hc : carry a K=0) (hK : 5≤K) (heta : eta≤1)
    (hp : wordPrefix (nextColumns a K) 5=[4,18,10,8,3+4*eta]) :
    wordPrefix a 5=[2,9,5,4,1+2*eta] ∧
    wordPrefix (carry a) 6=[0,0,0,0,0,0] ∧
    wordPrefix (fun i => carry a (K-i)) 6=[0,0,0,0,0,1] := by
  have hl0 : carry a 0=0 := rfl
  have hh0 : carry a (K-0)=0 := by simpa only [Nat.sub_zero] using hc
  have hp0 : nextColumns a K 0=4 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 5 [4,18,10,8,3+4*eta] hp 0 (by decide)
  have cell0 := folded_step a K 0 0 0 4
    ha hc (by omega) hl0 hh0 hp0
  have out0 : a 0=2 ∧ carry a 1=0 ∧
      carry a (K-1)=0 := by
    simp only [Nat.reduceAdd,Nat.reduceSub] at cell0
    rcases cell0 with ⟨hq,hlb,hhb,el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    omega
  obtain ⟨ha0,hl1,hh1⟩ := out0
  have hp1 : nextColumns a K 1=18 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 5 [4,18,10,8,3+4*eta] hp 1 (by decide)
  have cell1 := folded_step a K 1 0 0 18
    ha hc (by omega) hl1 hh1 hp1
  have out1 : a 1=9 ∧ carry a 2=0 ∧
      carry a (K-2)=0 := by
    simp only [Nat.reduceAdd,Nat.reduceSub] at cell1
    rcases cell1 with ⟨hq,hlb,hhb,el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    omega
  obtain ⟨ha1,hl2,hh2⟩ := out1
  have hp2 : nextColumns a K 2=10 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 5 [4,18,10,8,3+4*eta] hp 2 (by decide)
  have cell2 := folded_step a K 2 0 0 10
    ha hc (by omega) hl2 hh2 hp2
  have out2 : a 2=5 ∧ carry a 3=0 ∧
      carry a (K-3)=0 := by
    simp only [Nat.reduceAdd,Nat.reduceSub] at cell2
    rcases cell2 with ⟨hq,hlb,hhb,el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    omega
  obtain ⟨ha2,hl3,hh3⟩ := out2
  have hp3 : nextColumns a K 3=8 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 5 [4,18,10,8,3+4*eta] hp 3 (by decide)
  have cell3 := folded_step a K 3 0 0 8
    ha hc (by omega) hl3 hh3 hp3
  have out3 : a 3=4 ∧ carry a 4=0 ∧
      carry a (K-4)=0 := by
    simp only [Nat.reduceAdd,Nat.reduceSub] at cell3
    rcases cell3 with ⟨hq,hlb,hhb,el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    omega
  obtain ⟨ha3,hl4,hh4⟩ := out3
  have hp4 : nextColumns a K 4=3+4*eta := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 5 [4,18,10,8,3+4*eta] hp 4 (by decide)
  have cell4 := folded_step a K 4 0 0 (3+4*eta)
    ha hc (by omega) hl4 hh4 hp4
  have out4 : a 4=1+2*eta ∧ carry a 5=0 ∧
      carry a (K-5)=1 := by
    simp only [Nat.reduceAdd,Nat.reduceSub] at cell4
    rcases cell4 with ⟨hq,hlb,hhb,el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    have hCases : eta=0 ∨ eta=1 := by omega
    rcases hCases with rfl | rfl <;> omega
  obtain ⟨ha4,hl5,hh5⟩ := out4
  refine ⟨?_,?_,?_⟩
  · change [a 0,a 1,a 2,a 3,a 4]=[2,9,5,4,1+2*eta]
    rw [ha0,ha1,ha2,ha3,ha4]
  · change [carry a 0,carry a 1,carry a 2,carry a 3,carry a 4,carry a 5]=[0,0,0,0,0,0]
    rw [hl0,hl1,hl2,hl3,hl4,hl5]
  · change [carry a (K-0),carry a (K-1),carry a (K-2),
      carry a (K-3),carry a (K-4),carry a (K-5)]=[0,0,0,0,0,1]
    rw [hh0,hh1,hh2,hh3,hh4,hh5]

private theorem third_five_profile
    (a : Nat → Nat) (K eta : Nat) (ha : Admissible K a)
    (hc : carry a K=0) (hK : 5≤K) (heta : eta≤1)
    (hp : wordPrefix (nextColumns a K) 5=[2,9,5,4,1+2*eta]) :
    wordPrefix a 5=[1,4,12,11,10+eta] ∧
    wordPrefix (carry a) 6=[0,0,0,1,1,1] ∧
    wordPrefix (fun i => carry a (K-i)) 6=[0,0,1,1,1,0] := by
  have hl0 : carry a 0=0 := rfl
  have hh0 : carry a (K-0)=0 := by simpa only [Nat.sub_zero] using hc
  have hp0 : nextColumns a K 0=2 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 5 [2,9,5,4,1+2*eta] hp 0 (by decide)
  have cell0 := folded_step a K 0 0 0 2
    ha hc (by omega) hl0 hh0 hp0
  have out0 : a 0=1 ∧ carry a 1=0 ∧
      carry a (K-1)=0 := by
    simp only [Nat.reduceAdd,Nat.reduceSub] at cell0
    rcases cell0 with ⟨hq,hlb,hhb,el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    omega
  obtain ⟨ha0,hl1,hh1⟩ := out0
  have hp1 : nextColumns a K 1=9 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 5 [2,9,5,4,1+2*eta] hp 1 (by decide)
  have cell1 := folded_step a K 1 0 0 9
    ha hc (by omega) hl1 hh1 hp1
  have out1 : a 1=4 ∧ carry a 2=0 ∧
      carry a (K-2)=1 := by
    simp only [Nat.reduceAdd,Nat.reduceSub] at cell1
    rcases cell1 with ⟨hq,hlb,hhb,el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    omega
  obtain ⟨ha1,hl2,hh2⟩ := out1
  have hp2 : nextColumns a K 2=5 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 5 [2,9,5,4,1+2*eta] hp 2 (by decide)
  have cell2 := folded_step a K 2 0 1 5
    ha hc (by omega) hl2 hh2 hp2
  have out2 : a 2=12 ∧ carry a 3=1 ∧
      carry a (K-3)=1 := by
    simp only [Nat.reduceAdd,Nat.reduceSub] at cell2
    rcases cell2 with ⟨hq,hlb,hhb,el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    omega
  obtain ⟨ha2,hl3,hh3⟩ := out2
  have hp3 : nextColumns a K 3=4 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 5 [2,9,5,4,1+2*eta] hp 3 (by decide)
  have cell3 := folded_step a K 3 1 1 4
    ha hc (by omega) hl3 hh3 hp3
  have out3 : a 3=11 ∧ carry a 4=1 ∧
      carry a (K-4)=1 := by
    simp only [Nat.reduceAdd,Nat.reduceSub] at cell3
    rcases cell3 with ⟨hq,hlb,hhb,el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    omega
  obtain ⟨ha3,hl4,hh4⟩ := out3
  have hp4 : nextColumns a K 4=1+2*eta := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 5 [2,9,5,4,1+2*eta] hp 4 (by decide)
  have cell4 := folded_step a K 4 1 1 (1+2*eta)
    ha hc (by omega) hl4 hh4 hp4
  have out4 : a 4=10+eta ∧ carry a 5=1 ∧
      carry a (K-5)=0 := by
    simp only [Nat.reduceAdd,Nat.reduceSub] at cell4
    rcases cell4 with ⟨hq,hlb,hhb,el,eh,eq⟩
    have hLowRange := decimal_quotient_bounds _ _ el
    have hHighRange := decimal_quotient_bounds _ _ eh
    clear el eh
    have hCases : eta=0 ∨ eta=1 := by omega
    rcases hCases with rfl | rfl <;> omega
  obtain ⟨ha4,hl5,hh5⟩ := out4
  refine ⟨?_,?_,?_⟩
  · change [a 0,a 1,a 2,a 3,a 4]=[1,4,12,11,10+eta]
    rw [ha0,ha1,ha2,ha3,ha4]
  · change [carry a 0,carry a 1,carry a 2,carry a 3,carry a 4,carry a 5]=[0,0,0,1,1,1]
    rw [hl0,hl1,hl2,hl3,hl4,hl5]
  · change [carry a (K-0),carry a (K-1),carry a (K-2),
      carry a (K-3),carry a (K-4),carry a (K-5)]=[0,0,1,1,1,0]
    rw [hh0,hh1,hh2,hh3,hh4,hh5]

private theorem classified_second_five
    (a : Nat → Nat) (K eta : Nat) (ha : Admissible K a)
    (hK : 5≤K) (heta : eta≤1)
    (hp : wordPrefix (nextColumns a K) 5=[4,18,10,8,3+4*eta]) :
    carry a K=0 ∧ wordPrefix a 5=[2,9,5,4,1+2*eta] ∧
    wordPrefix (carry a) 6=[0,0,0,0,0,0] ∧
    wordPrefix (fun i => carry a (K-i)) 6=[0,0,0,0,0,1] := by
  have h0 : nextColumns a K 0=4 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 5 [4,18,10,8,3+4*eta] hp 0 (by decide)
  have h1 : nextColumns a K 1=18 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 5 [4,18,10,8,3+4*eta] hp 1 (by decide)
  have hc := no_growth_four_eighteen a K ha (by omega) h0 h1
  exact ⟨hc,second_five_profile a K eta ha hc hK heta hp⟩

private theorem classified_third_five
    (a : Nat → Nat) (K eta : Nat) (ha : Admissible K a)
    (hK : 5≤K) (heta : eta≤1)
    (hp : wordPrefix (nextColumns a K) 5=[2,9,5,4,1+2*eta]) :
    carry a K=0 ∧ wordPrefix a 5=[1,4,12,11,10+eta] ∧
    wordPrefix (carry a) 6=[0,0,0,1,1,1] ∧
    wordPrefix (fun i => carry a (K-i)) 6=[0,0,1,1,1,0] := by
  have h0 : nextColumns a K 0=2 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 5 [2,9,5,4,1+2*eta] hp 0 (by decide)
  have h1 : nextColumns a K 1=9 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 5 [2,9,5,4,1+2*eta] hp 1 (by decide)
  have h2 : nextColumns a K 2=5 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 5 [2,9,5,4,1+2*eta] hp 2 (by decide)
  have hc := no_growth_two_nine_five a K ha (by omega) h0 h1 h2
  exact ⟨hc,third_five_profile a K eta ha hc hK heta hp⟩

private theorem six_to_five_prefix
    (q : Nat → Nat) (a b c d e f : Nat)
    (hp : wordPrefix q 6=[a,b,c,d,e,f]) :
    wordPrefix q 5=[a,b,c,d,e] := by
  have ht := congrArg (List.take 5) hp
  change [q 0,q 1,q 2,q 3,q 4]=[a,b,c,d,e] at ht ⊢
  exact ht

private theorem sixth_three_ng_next_column
    (eta T A Al Ah B Bl Bh C Cl Ch : Nat)
    (_heta : eta≤1)
    (hA : NGCell T 0 eta A Al Ah)
    (hB : NGCell A 0 1 B Bl Bh)
    (hC : NGCell B 1 0 C Cl Ch)
    (hlower : 7+eta≤C) :
    (eta=0 → T=18 ∧ A=9 ∧ Al=0 ∧ Ah=0 ∧
      B=9 ∧ Bl=0 ∧ Bh=1 ∧ C=9 ∧ Cl=1 ∧ Ch=0) ∧
    (eta=1 →
      (T=9 ∧ A=9 ∧ Al=0 ∧ Ah=1 ∧
        B=9 ∧ Bl=0 ∧ Bh=1 ∧ C=9 ∧ Cl=1 ∧ Ch=0) ∨
      (C=8 ∧ Cl=0 ∧ B=17+Ch ∧ Bl=1 ∧
        A=14+2*Ch+Bh ∧ Al=1 ∧ T=8+4*Ch+2*Bh+Ah)) := by
  rcases hA with ⟨hA,hAl,hAh,eAl,eAh,eqA⟩
  rcases hB with ⟨hB,hBl,hBh,eBl,eBh,eqB⟩
  rcases hC with ⟨hC,hCl,hCh,eCl,eCh,eqC⟩
  have rAl := decimal_quotient_bounds _ _ eAl
  have rAh := decimal_quotient_bounds _ _ eAh
  have rBl := decimal_quotient_bounds _ _ eBl
  have rBh := decimal_quotient_bounds _ _ eBh
  have rCl := decimal_quotient_bounds _ _ eCl
  have rCh := decimal_quotient_bounds _ _ eCh
  clear eAl eAh eBl eBh eCl eCh
  constructor
  · intro h0
    omega
  · intro h1
    have hCases : C=8 ∨ C=9 := by omega
    rcases hCases with h8 | h9
    · right
      omega
    · left
      omega

private theorem five_prefix_congr
    (q r : Nat → Nat) (W : Nat) (hW : 5≤W)
    (h : ∀ i, i<W → q i=r i) : wordPrefix q 5=wordPrefix r 5 := by
  change [q 0,q 1,q 2,q 3,q 4]=[r 0,r 1,r 2,r 3,r 4]
  rw [h 0 (by omega),h 1 (by omega),h 2 (by omega),
    h 3 (by omega),h 4 (by omega)]

private theorem previous_five_profile
    (s W : Nat) (v : Nat → Nat) (p q lo hi : List Nat)
    (hs : 0<s) (hW : 6≤W) (hv : Canonical (orbit 196 s) v W)
    (hp : wordPrefix (columnSum v W) 5=p)
    (hclass : ∀ (a : Nat → Nat) (K : Nat),
      Admissible K a → 5≤K → wordPrefix (nextColumns a K) 5=p →
      carry a K=0 ∧ wordPrefix a 5=q ∧
        wordPrefix (carry a) 6=lo ∧ wordPrefix (fun i => carry a (K-i)) 6=hi) :
    ∃ z : Nat → Nat, Canonical (orbit 196 (s-1)) z W ∧
      carry (columnSum z W) W=0 ∧ nextWidth (columnSum z W) W=W ∧
      wordPrefix (columnSum z W) 5=q ∧
      wordPrefix (carry (columnSum z W)) 6=lo ∧
      wordPrefix (fun i => carry (columnSum z W) (W-i)) 6=hi ∧
      (∀ i, i<W → output (columnSum z W) i=v i) ∧
      (∀ i, i<W → nextColumns (columnSum z W) W i=columnSum v W i) := by
  obtain ⟨z,K,hz,hwidth,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns s W v hs hv
  have ha : Admissible K (columnSum z K) :=
    NormalizationBridge.canonical_admissible _ _ _ hz
  have hmax : nextWidth (columnSum z K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5≤K := by omega
  have hpnext : wordPrefix (nextColumns (columnSum z K) K) 5=p :=
    (five_prefix_congr _ _ W (by omega) hcols).trans hp
  obtain ⟨hc,hq,hlo,hhi⟩ := hclass (columnSum z K) K ha hK hpnext
  have hKW : K=W := by simpa only [nextWidth,hc,ite_true] using hwidth
  have hzW : Canonical (orbit 196 (s-1)) z W := by simpa only [hKW] using hz
  have hcW : carry (columnSum z W) W=0 := by simpa only [hKW] using hc
  have hwW : nextWidth (columnSum z W) W=W := by simpa only [hKW] using hwidth
  have hqW : wordPrefix (columnSum z W) 5=q := by simpa only [hKW] using hq
  have hloW : wordPrefix (carry (columnSum z W)) 6=lo := by simpa only [hKW] using hlo
  have hhiW : wordPrefix (fun i => carry (columnSum z W) (W-i)) 6=hi := by
    simpa only [hKW] using hhi
  have hcolsW : ∀ i, i<W → nextColumns (columnSum z W) W i=columnSum v W i := by
    simpa only [hKW] using hcols
  have hnext := canonical_next_no_overflow (orbit 196 (s-1)) z W hzW hcW
  change Canonical (orbit 196 ((s-1)+1)) (output (columnSum z W)) W at hnext
  rw [show (s-1)+1=s by omega] at hnext
  obtain ⟨_,hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique hnext hv
  exact ⟨z,hzW,hcW,hwW,hqW,hloW,hhiW,hdigits,hcolsW⟩

/-- A fifth-column family imposes a lower bound on the next paired column.
No sixth target value or actual-orbit hypothesis is assumed here. -/
theorem incoming_one_four_twelve_eleven_lower_bound
    (a : Nat → Nat) (K eta : Nat) (ha : Admissible K a)
    (hK : 6≤K) (heta : eta≤1)
    (hp : wordPrefix (nextColumns a K) 5=[1,4,12,11,10+eta]) :
    7+eta≤nextColumns a K 5 := by
  have h0 : nextColumns a K 0=1 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 5 [1,4,12,11,10+eta] hp 0 (by decide)
  have h1 : nextColumns a K 1=4 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 5 [1,4,12,11,10+eta] hp 1 (by decide)
  have h2 : nextColumns a K 2=12 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 5 [1,4,12,11,10+eta] hp 2 (by decide)
  have h3 : nextColumns a K 3=11 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 5 [1,4,12,11,10+eta] hp 3 (by decide)
  have h4 : nextColumns a K 4=10+eta := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (nextColumns a K) 5 [1,4,12,11,10+eta] hp 4 (by decide)
  by_cases hc : carry a K=0
  · exact False.elim (ordinary_head_one_false a K ha hc h0)
  have hterminal := carry_bounded a K ha.2.2.1 K (Nat.le_refl K)
  have hg : carry a K=1 := by omega
  obtain ⟨ha0b,hl1e,eq0,hh0b,eh0⟩ := overflow_head a K 1 ha hg h0
  have hpositive := ha.2.1
  have ha0 : a 0=10 := by omega
  have hl1 : carry a 1=1 := by omega
  have g1 := growth_at a K 1 ha hg (by decide) (by omega)
  simp only [Nat.reduceSub,Nat.reduceAdd,h1,ha0,hl1] at g1
  have c1 := grow_4_after_10 _ _ _ _ g1
  have p1 : (a 1=3 ∧ carry a 2=0) ∨ (a 1=12 ∧ carry a 2=1) := by
    rcases c1 with ⟨hx,hl,_hh⟩ | ⟨hx,hl,_hh⟩
    · exact Or.inl ⟨hx,hl⟩
    · exact Or.inr ⟨hx,hl⟩
  have g2 := growth_at a K 2 ha hg (by decide) (by omega)
  simp only [Nat.reduceSub,Nat.reduceAdd,h2] at g2
  have c2 := grow_12_after_3_12 _ _ _ _ _ _ p1 g2
  have p2 : (a 2=9 ∧ carry a 3=0 ∧ carry a (K-3)=0) ∨
      (a 2=18 ∧ carry a 3=1) := by
    rcases c2 with ⟨hx,hl,_hh,hh'⟩ | ⟨hx,hl,_hh⟩
    · exact Or.inl ⟨hx,hl,hh'⟩
    · exact Or.inr ⟨hx,hl⟩
  have g3 := growth_at a K 3 ha hg (by decide) (by omega)
  simp only [Nat.reduceSub,Nat.reduceAdd,h3] at g3
  have c3 := grow_11_after_9_18 _ _ _ _ _ _ p2 g3
  have p3 : (a 3=2 ∧ carry a 4=0) ∨ (a 3=11 ∧ carry a 4=1) := by
    rcases c3 with ⟨hx,hl,_hh⟩ | ⟨hx,hl,_hh⟩
    · exact Or.inl ⟨hx,hl⟩
    · exact Or.inr ⟨hx,hl⟩
  have g4 := growth_at a K 4 ha hg (by decide) (by omega)
  simp only [Nat.reduceSub,Nat.reduceAdd,h4] at g4
  have g5 := growth_at a K 5 ha hg (by decide) (by omega)
  simp only [Nat.reduceSub,Nat.reduceAdd] at g5
  have hCases : eta=0 ∨ eta=1 := by omega
  rcases hCases with rfl | rfl
  · simp only [Nat.add_zero] at g4 ⊢
    have c4 := grow_10_after_2_11 _ _ _ _ _ _ p3 g4
    have p4 : (a 4=8 ∧ carry a 5=0) ∨ (a 4=17 ∧ carry a 5=1) := by
      rcases c4 with ⟨hx,hl,_hh⟩ | ⟨hx,hl,_hh⟩
      · exact Or.inl ⟨hx,hl⟩
      · exact Or.inr ⟨hx,hl⟩
    exact grow_after_eight_or_seventeen_lower_bound _ _ _ _ _ _ _ p4 g5
  · simp only [Nat.reduceAdd] at g4 ⊢
    have c4 := grow_eleven_after_two_or_eleven _ _ _ _ _ _ p3 g4
    have p4 : (a 4=9 ∧ carry a 5=0 ∧ carry a (K-5)=0) ∨
        (a 4=18 ∧ carry a 5=1) := by
      rcases c4 with ⟨hx,hl,_hh,hh'⟩ | ⟨hx,hl,_hh⟩
      · exact Or.inl ⟨hx,hl,hh'⟩
      · exact Or.inr ⟨hx,hl⟩
    exact (grow_after_nine_or_eighteen_lower_bound _ _ _ _ _ _ _ p4 g5).1

/-- The five-column target forces two further nongrowing actual rows.
The original supplied z, both canonical predecessors, all bounded joins, and
all six low/reflected cut entries remain tied to the same selected history. -/
theorem supplied_nongrowing_zero_one_five_ancestry
    (s K eta : Nat) (z v : Nat → Nat)
    (hs : 2≤s) (hK : 6≤K)
    (hz : Canonical (orbit 196 s) z K)
    (hc : carry (columnSum z K) K=0) (heta : eta≤1)
    (hcols : ∀ i, i<K →
      nextColumns (columnSum z K) K i=columnSum v K i)
    (hp : wordPrefix (columnSum v K) 5=[9,17,1,17,6+9*eta]) :
    wordPrefix (columnSum z K) 5=[4,18,10,8,3+4*eta] ∧
    wordPrefix (carry (columnSum z K)) 6=[0,0,1,1,0,0] ∧
    wordPrefix (fun i => carry (columnSum z K) (K-i)) 6=[0,1,1,0,0,eta] ∧
    ∃ y x : Nat → Nat,
      Canonical (orbit 196 (s-1)) y K ∧
      Canonical (orbit 196 (s-2)) x K ∧
      carry (columnSum y K) K=0 ∧ nextWidth (columnSum y K) K=K ∧
      wordPrefix (columnSum y K) 5=[2,9,5,4,1+2*eta] ∧
      wordPrefix (carry (columnSum y K)) 6=[0,0,0,0,0,0] ∧
      wordPrefix (fun i => carry (columnSum y K) (K-i)) 6=[0,0,0,0,0,1] ∧
      (∀ i, i<K → output (columnSum y K) i=z i) ∧
      (∀ i, i<K → nextColumns (columnSum y K) K i=columnSum z K i) ∧
      carry (columnSum x K) K=0 ∧ nextWidth (columnSum x K) K=K ∧
      wordPrefix (columnSum x K) 5=[1,4,12,11,10+eta] ∧
      wordPrefix (carry (columnSum x K)) 6=[0,0,0,1,1,1] ∧
      wordPrefix (fun i => carry (columnSum x K) (K-i)) 6=[0,0,1,1,1,0] ∧
      (∀ i, i<K → output (columnSum x K) i=y i) ∧
      (∀ i, i<K → nextColumns (columnSum x K) K i=columnSum y K i) := by
  have ha : Admissible K (columnSum z K) :=
    NormalizationBridge.canonical_admissible _ _ _ hz
  have hpnext : wordPrefix (nextColumns (columnSum z K) K) 5=
      [9,17,1,17,6+9*eta] :=
    (five_prefix_congr _ _ K (by omega) hcols).trans hp
  obtain ⟨hqz,hloz,hhiz⟩ :=
    first_five_profile (columnSum z K) K eta ha hc (by omega) heta hpnext
  obtain ⟨y,hy,hcy,hwy,hqy,hloy,hhiy,hoy,hjy⟩ :=
    previous_five_profile s K z
      [4,18,10,8,3+4*eta] [2,9,5,4,1+2*eta]
      [0,0,0,0,0,0] [0,0,0,0,0,1] (by omega) hK hz hqz
      (fun a J ha hJ hpa => classified_second_five a J eta ha hJ heta hpa)
  obtain ⟨x,hx,hcx,hwx,hqx,hlox,hhix,hox,hjx⟩ :=
    previous_five_profile (s-1) K y
      [2,9,5,4,1+2*eta] [1,4,12,11,10+eta]
      [0,0,0,1,1,1] [0,0,1,1,1,0] (by omega) hK hy hqy
      (fun a J ha hJ hpa => classified_third_five a J eta ha hJ heta hpa)
  have hx' : Canonical (orbit 196 (s-2)) x K := by
    simpa only [show s-1-1=s-2 by omega] using hx
  exact ⟨hqz,hloz,hhiz,y,x,hy,hx',hcy,hwy,hqy,hloy,hhiy,hoy,hjy,
    hcx,hwx,hqx,hlox,hhix,hox,hjx⟩

private theorem actual_lower_bound
    (s W eta : Nat) (x : Nat → Nat)
    (hs : 0<s) (hW : 7≤W)
    (hx : Canonical (orbit 196 s) x W) (heta : eta≤1)
    (hp : wordPrefix (columnSum x W) 5=[1,4,12,11,10+eta]) :
    7+eta≤columnSum x W 5 := by
  obtain ⟨d,J,hd,hwidth,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns s W x hs hx
  have ha : Admissible J (columnSum d J) :=
    NormalizationBridge.canonical_admissible _ _ _ hd
  have hmax : nextWidth (columnSum d J) J≤J+1 := by
    unfold nextWidth
    split <;> omega
  have hJ : 6≤J := by omega
  have hpnext : wordPrefix (nextColumns (columnSum d J) J) 5=
      [1,4,12,11,10+eta] :=
    (five_prefix_congr _ _ W (by omega) hcols).trans hp
  have hb := incoming_one_four_twelve_eleven_lower_bound
    (columnSum d J) J eta ha hJ heta hpnext
  rw [hcols 5 (by omega)] at hb
  exact hb

private theorem zero_one_next_column_numeric_guards
    (s K : Nat) (hs : 3≤s) (hK : 7≤K) :
    2≤s ∧ 6≤K ∧ 5<K ∧ 0<s-2 := by
  omega

private theorem zero_one_next_column_regular_bounds
    (T Ah Bh Ch : Nat) (hAh : Ah≤1) (hBh : Bh≤1) (hCh : Ch≤1)
    (hT : T=8+4*Ch+2*Bh+Ah) : 8≤T ∧ T≤15 := by
  omega

/-- Without assuming any sixth target coefficient, the actual predecessors
force the next paired-column restrictions below. In particular, the eta=0
arm requires coefficient 18, not coefficient 3 or 12. -/
theorem supplied_nongrowing_zero_one_next_column
    (s K eta : Nat) (z v : Nat → Nat)
    (hs : 3≤s) (hK : 7≤K)
    (hz : Canonical (orbit 196 s) z K)
    (hc : carry (columnSum z K) K=0) (heta : eta≤1)
    (hcols : ∀ i, i<K →
      nextColumns (columnSum z K) K i=columnSum v K i)
    (hprefix : wordPrefix (columnSum v K) 5=[9,17,1,17,6+9*eta]) :
    (eta=0 → columnSum v K 5=18) ∧
    (eta=1 → 8≤columnSum v K 5 ∧ columnSum v K 5≤15) := by
  obtain ⟨hsTwo,hKSix,hFive,hEarlier⟩ :=
    zero_one_next_column_numeric_guards s K hs hK
  obtain ⟨_hqz,hloz,hhiz,y,x,hy,hx,hcy,_hwy,_hqy,hloy,hhiy,_hoy,hjy,
      hcx,_hwx,hqx,hlox,hhix,_hox,hjx⟩ :=
    supplied_nongrowing_zero_one_five_ancestry s K eta z v
      hsTwo hKSix hz hc heta hcols hprefix
  have haz : Admissible K (columnSum z K) :=
    NormalizationBridge.canonical_admissible _ _ _ hz
  have hay : Admissible K (columnSum y K) :=
    NormalizationBridge.canonical_admissible _ _ _ hy
  have hax : Admissible K (columnSum x K) :=
    NormalizationBridge.canonical_admissible _ _ _ hx
  have hlz5 : carry (columnSum z K) 5=0 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (carry (columnSum z K)) 6 [0,0,1,1,0,0] hloz 5 (by decide)
  have hhz5 : carry (columnSum z K) (K-5)=eta := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (fun i => carry (columnSum z K) (K-i)) 6
      [0,1,1,0,0,eta] hhiz 5 (by decide)
  have hly5 : carry (columnSum y K) 5=0 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (carry (columnSum y K)) 6 [0,0,0,0,0,0] hloy 5 (by decide)
  have hhy5 : carry (columnSum y K) (K-5)=1 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (fun i => carry (columnSum y K) (K-i)) 6
      [0,0,0,0,0,1] hhiy 5 (by decide)
  have hlx5 : carry (columnSum x K) 5=1 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (carry (columnSum x K)) 6 [0,0,0,1,1,1] hlox 5 (by decide)
  have hhx5 : carry (columnSum x K) (K-5)=0 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (fun i => carry (columnSum x K) (K-i)) 6
      [0,0,1,1,1,0] hhix 5 (by decide)
  have cellZ := folded_step (columnSum z K) K 5 0 eta (columnSum v K 5)
    haz hc hFive hlz5 hhz5 (hcols 5 hFive)
  have cellY := folded_step (columnSum y K) K 5 0 1 (columnSum z K 5)
    hay hcy hFive hly5 hhy5 (hjy 5 hFive)
  have cellX := folded_step (columnSum x K) K 5 1 0 (columnSum y K 5)
    hax hcx hFive hlx5 hhx5 (hjx 5 hFive)
  simp only [Nat.reduceAdd,Nat.reduceSub] at cellZ cellY cellX
  have lower := actual_lower_bound (s-2) K eta x
    hEarlier hK hx heta hqx
  have classified := sixth_three_ng_next_column eta (columnSum v K 5)
    (columnSum z K 5) (carry (columnSum z K) 6) (carry (columnSum z K) (K-6))
    (columnSum y K 5) (carry (columnSum y K) 6) (carry (columnSum y K) (K-6))
    (columnSum x K 5) (carry (columnSum x K) 6) (carry (columnSum x K) (K-6))
    heta cellZ cellY cellX lower
  constructor
  · intro h0
    exact (classified.1 h0).1
  · intro h1
    have hAh : carry (columnSum z K) (K-6)≤1 := cellZ.2.2.1
    have hBh : carry (columnSum y K) (K-6)≤1 := cellY.2.2.1
    have hCh : carry (columnSum x K) (K-6)≤1 := cellX.2.2.1
    rcases classified.2 h1 with hspecial | hregular
    · have hT := hspecial.1
      simpa only [hT] using
        (show 8≤9 ∧ 9≤15 from ⟨by decide,by decide⟩)
    · have hT := hregular.2.2.2.2.2.2
      exact zero_one_next_column_regular_bounds (columnSum v K 5)
        (carry (columnSum z K) (K-6)) (carry (columnSum y K) (K-6))
        (carry (columnSum x K) (K-6)) hAh hBh hCh hT

/-- The sixth coefficient is supplied explicitly; no relation p<=eta is assumed. -/
theorem supplied_nongrowing_zero_one_sixth_forces_one_bits
    (s K eta p : Nat) (z v : Nat → Nat)
    (hs : 3≤s) (hK : 7≤K)
    (hz : Canonical (orbit 196 s) z K)
    (hc : carry (columnSum z K) K=0)
    (heta : eta≤1) (_hp : p≤1)
    (hcols : ∀ i, i<K →
      nextColumns (columnSum z K) K i=columnSum v K i)
    (hprefix : wordPrefix (columnSum v K) 6=
      [9,17,1,17,6+9*eta,3+9*p]) :
    eta=1 ∧ p=1 := by
  have hp5 : wordPrefix (columnSum v K) 5=[9,17,1,17,6+9*eta] :=
    six_to_five_prefix _ _ _ _ _ _ _ hprefix
  have next := supplied_nongrowing_zero_one_next_column s K eta z v
    hs hK hz hc heta hcols hp5
  have hv5 : columnSum v K 5=3+9*p := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (columnSum v K) 6 [9,17,1,17,6+9*eta,3+9*p] hprefix 5 (by decide)
  have hCases : eta=0 ∨ eta=1 := by omega
  rcases hCases with h0 | h1
  · have hT := next.1 h0
    omega
  · have hT := next.2 h1
    exact ⟨h1,by omega⟩

/-- Late original-history guards imply all ages and widths used above.
This endpoint reuses the supplied z and v; its earlier rows are obtained only
through the exact actual predecessor API used above. -/
theorem late_supplied_nongrowing_zero_one_sixth_forces_one_bits
    (t K eta p : Nat) (z v : Nat → Nat)
    (ht : 110≤t) (hK : 28≤K)
    (hz : Canonical (orbit 196 (t-6)) z K)
    (hc : carry (columnSum z K) K=0)
    (heta : eta≤1) (hp : p≤1)
    (hcols : ∀ i, i<K →
      nextColumns (columnSum z K) K i=columnSum v K i)
    (hprefix : wordPrefix (columnSum v K) 6=
      [9,17,1,17,6+9*eta,3+9*p]) :
    eta=1 ∧ p=1 := by
  exact supplied_nongrowing_zero_one_sixth_forces_one_bits
    (t-6) K eta p z v (by omega) (by omega) hz hc heta hp hcols hprefix

end P196Research82.BWideCThreeNongrowingZeroOne
