import P196.UniformSixRelaxationProbe.Query22TenthRightCarryZeroBoundary

/-! Necessary C0 continuation through the SAME row12 observed seam.
The core uses only Tenth laws, the existing right-zero profile, and three
explicit lower-depth anchors. No low10 law, hidden period, selected model,
converse, or realizability assertion is introduced. -/
namespace UniformSixRelaxationProbe.Query22RightCarryZeroSeamRestriction
open Query22ThirdObservedLapTenthRules
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem decimal_band (n q : Nat) (eq : q=n/10) :
    10*q≤n ∧ n≤10*q+9 := by
  have split := Nat.mod_add_div n 10
  rw [← eq] at split
  have remainder : n%10<10 := Nat.mod_lt n (by decide)
  constructor <;> omega

private theorem second_decimal_remainder (n : Nat)
    (lower : 10≤n) (upper : n≤19) : n%10+10=n := by
  have quotient : n/10=1 := by omega
  have split := Nat.mod_add_div n 10
  rw [quotient] at split
  simpa only [Nat.mul_one] using split

private theorem scalar_ten_high (p q : Nat) (hp : p≤1)
    (high : q=(10+p)/10) : q=1 := by
  obtain ⟨lo,hi⟩ := decimal_band (10+p) q high
  clear high
  omega

private theorem scalar_five_high (p q : Nat) (hp : p≤1)
    (high : q=(5+p)/10) : q=0 := by
  have small : 5+p<10 := by omega
  exact high.trans (Nat.div_eq_of_lt small)

private theorem row_twelve_scalar (v k b t : Nat)
    (hv : v≤18) (hk : k≤1) (hb : b≤1)
    (low : b=(v+k)/10)
    (step : t=(10+b)%10+(v+1)%10)
    (later : t=4 ∨ t=9) :
    (v=3 ∧ b=0 ∧ t=4) ∨
    (v=8 ∧ b=0 ∧ t=9) ∨
    (v=12 ∧ b=1 ∧ t=4) ∨
    (v=17 ∧ b=1 ∧ t=9) := by
  obtain ⟨lo,hi⟩ := decimal_band (v+k) b low
  clear low
  have rem_b : (10+b)%10=b := by omega
  rw [rem_b] at step
  by_cases small : v≤8
  · have bzero : b=0 := by omega
    have rem_v : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
    rw [bzero,rem_v] at step
    rcases later with four | nine
    · exact Or.inl ⟨by omega,bzero,four⟩
    · exact Or.inr (Or.inl ⟨by omega,bzero,nine⟩)
  · by_cases edge : v=9
    · have rem_v : (v+1)%10=0 := by omega
      rw [rem_v,Nat.add_zero] at step
      rcases later with four | nine <;> omega
    · have lower : 10≤v := by omega
      have bone : b=1 := by omega
      have rem_v : (v+1)%10+10=v+1 :=
        second_decimal_remainder (v+1) (by omega) (by omega)
      rcases later with four | nine
      · exact Or.inr (Or.inr (Or.inl ⟨by omega,bone,four⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega,bone,nine⟩))

private theorem row_eleven_scalar (y e v : Nat)
    (hy : y≤10) (he : e≤1)
    (step : v=(y+e)%10+y%10)
    (possible : v=3 ∨ v=8 ∨ v=12 ∨ v=17) :
    (y=1 ∧ e=1 ∧ v=3) ∨
    (y=4 ∧ e=0 ∧ v=8) ∨
    (y=6 ∧ e=0 ∧ v=12) ∨
    (y=8 ∧ e=1 ∧ v=17) := by
  have small : y≤8 := by
    by_cases hsmall : y≤8
    · exact hsmall
    have y_cases : y=9 ∨ y=10 := by omega
    have e_cases : e=0 ∨ e=1 := by omega
    rcases y_cases with hy9 | hy10
    · subst y
      rcases e_cases with he0 | he1
      · subst e
        rcases possible with h | h | h | h <;> omega
      · subst e
        rcases possible with h | h | h | h <;> omega
    · subst y
      rcases e_cases with he0 | he1
      · subst e
        rcases possible with h | h | h | h <;> omega
      · subst e
        rcases possible with h | h | h | h <;> omega
  have rem_sum : (y+e)%10=y+e := Nat.mod_eq_of_lt (by omega)
  have rem_y : y%10=y := Nat.mod_eq_of_lt (by omega)
  rw [rem_sum,rem_y] at step
  rcases possible with three | eight | twelve | seventeen
  · exact Or.inl ⟨by omega,by omega,three⟩
  · exact Or.inr (Or.inl ⟨by omega,by omega,eight⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,twelve⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega,seventeen⟩))

private theorem even_zero_remainder (w g b y : Nat)
    (hw : w≤18) (hg : g≤1) (_hb : b≤1) (hy : y≤8)
    (low : b=(w+g)/10) (step : y=b+w%10) : w=y+9*b := by
  obtain ⟨lo,hi⟩ := decimal_band (w+g) b low
  clear low
  by_cases small : w<10
  · have rem_w : w%10=w := Nat.mod_eq_of_lt small
    rw [rem_w] at step
    have bzero : b=0 := by omega
    omega
  · have lower : 10≤w := by omega
    have bone : b=1 := by omega
    have rem_w : w%10+10=w :=
      second_decimal_remainder w lower (by omega)
    omega

private theorem tenth_pair_scalar (z f b y : Nat)
    (hf : f≤1) (hb : b≤1)
    (eq : 2*z+f=y+9*b)
    (choices : y=1 ∨ y=4 ∨ y=6 ∨ y=8) :
    (z=0 ∧ f=1) ∨ (z=2 ∧ f=0) ∨
    (z=3 ∧ f=0) ∨ (z=4 ∧ f=0) ∨
    (z=5 ∧ f=0) ∨ (z=6 ∧ f=1) ∨
    (z=7 ∧ f=1) ∨ (z=8 ∧ f=1) := by
  have b_cases : b=0 ∨ b=1 := by omega
  rcases choices with hy_one | hy_four | hy_six | hy_eight <;>
    rcases b_cases with hb_zero | hb_one <;> omega

def RowTwelveCases (A L : Nat → Nat → Nat) : Prop :=
  (A 12 9=3 ∧ L 12 8=0 ∧ A 13 8=4) ∨
  (A 12 9=8 ∧ L 12 8=0 ∧ A 13 8=9) ∨
  (A 12 9=12 ∧ L 12 8=1 ∧ A 13 8=4) ∨
  (A 12 9=17 ∧ L 12 8=1 ∧ A 13 8=9)

def RowElevenCases (A L : Nat → Nat → Nat) : Prop :=
  (A 11 9=1 ∧ L 11 9=1 ∧ A 12 9=3) ∨
  (A 11 9=4 ∧ L 11 9=0 ∧ A 12 9=8) ∨
  (A 11 9=6 ∧ L 11 9=0 ∧ A 12 9=12) ∨
  (A 11 9=8 ∧ L 11 9=1 ∧ A 12 9=17)

def TenthPairCases (A L : Nat → Nat → Nat) : Prop :=
  (A 9 10=0 ∧ L 9 10=1) ∨ (A 9 10=2 ∧ L 9 10=0) ∨
  (A 9 10=3 ∧ L 9 10=0) ∨ (A 9 10=4 ∧ L 9 10=0) ∨
  (A 9 10=5 ∧ L 9 10=0) ∨ (A 9 10=6 ∧ L 9 10=1) ∨
  (A 9 10=7 ∧ L 9 10=1) ∨ (A 9 10=8 ∧ L 9 10=1)

def Profile (A L H : Nat → Nat → Nat) : Prop :=
  H 11 8=0 ∧ RowTwelveCases A L ∧ RowElevenCases A L ∧
  A 10 10=A 11 9+9*L 10 9 ∧ TenthPairCases A L

/-- The row12 seam constrains its actual ninth coefficient and outgoing value. -/
theorem row_twelve_seam_boundary {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (a128 : A 12 8=10)
    (later : A 13 8=4 ∨ A 13 8=9) : RowTwelveCases A L := by
  have low128 : L 12 8=(A 12 9+L 12 9)/10 :=
    r.low 12 (by decide) 8 (by decide) (by decide)
  have high128 : H 12 8=(A 12 8+H 12 7)/10 :=
    r.high 12 (by decide) 8 (by decide) (by decide)
  have h128 : H 12 8=1 :=
    scalar_ten_high (H 12 7) (H 12 8)
      (r.bounds 12 (by decide) 7).2.2
      (by simpa only [a128] using high128)
  have even128 : A 13 8=(A 12 8+L 12 8)%10+(A 12 9+H 12 8)%10 :=
    r.even 12 (by decide) (by decide) 8 (by decide) (by decide)
  exact row_twelve_scalar (A 12 9) (L 12 9) (L 12 8) (A 13 8)
    (r.bounds 12 (by decide) 9).1
    (r.bounds 12 (by decide) 9).2.1
    (r.bounds 12 (by decide) 8).2.1 low128
    (by simpa only [a128,h128] using even128) later

/-- C0 and the same-array seam leave eight necessary tenth-coordinate pairs.
No extra low10 law is used, and no surviving branch is asserted realizable. -/
theorem right_carry_zero_seam_restriction_core
    {A L H : Nat → Nat → Nat} (r : Rules A L H)
    (c0 : Query22TenthRightCarryZeroBoundary.RightCarryZeroProfile A L H)
    (a118 : A 11 8=5) (a128 : A 12 8=10)
    (later : A 13 8=4 ∨ A 13 8=9) : Profile A L H := by
  rcases c0 with
    ⟨_Bone,_bone,_eone,_a810,_h810,_a99,a109,_h99,h109,_h910,
      _small,wform,_residue,_lifts⟩
  have high118 : H 11 8=(A 11 8+H 11 7)/10 :=
    r.high 11 (by decide) 8 (by decide) (by decide)
  have h118 : H 11 8=0 :=
    scalar_five_high (H 11 7) (H 11 8)
      (r.bounds 11 (by decide) 7).2.2
      (by simpa only [a118] using high118)
  have even109 : A 11 9=(A 10 9+L 10 9)%10+(A 10 10+H 10 9)%10 :=
    r.even 10 (by decide) (by decide) 9 (by decide) (by decide)
  have bit109 : L 10 9≤1 := (r.bounds 10 (by decide) 9).2.1
  have rem_bit : (L 10 9)%10=L 10 9 := Nat.mod_eq_of_lt (by omega)
  have yform : A 11 9=L 10 9+(A 10 10)%10 := by
    simpa only [a109,h109,Nat.zero_add,Nat.add_zero,rem_bit] using even109
  have ybound : A 11 9≤10 := by
    have remainder : (A 10 10)%10<10 := Nat.mod_lt _ (by decide)
    omega
  have twelve : RowTwelveCases A L := row_twelve_seam_boundary r a128 later
  have possible : A 12 9=3 ∨ A 12 9=8 ∨ A 12 9=12 ∨ A 12 9=17 := by
    rcases twelve with h | h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr (Or.inl h.1))
    · exact Or.inr (Or.inr (Or.inr h.1))
  have odd119 : A 12 9=(A 11 9+L 11 9)%10+(A 11 9+H 11 8)%10 :=
    r.odd 11 (by decide) (by decide) 9 (by decide) (by decide)
  have eleven : RowElevenCases A L :=
    row_eleven_scalar (A 11 9) (L 11 9) (A 12 9)
      ybound (r.bounds 11 (by decide) 9).2.1
      (by simpa only [h118,Nat.add_zero] using odd119) possible
  have choices : A 11 9=1 ∨ A 11 9=4 ∨ A 11 9=6 ∨ A 11 9=8 := by
    rcases eleven with h | h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr (Or.inl h.1))
    · exact Or.inr (Or.inr (Or.inr h.1))
  have ysmall : A 11 9≤8 := by
    rcases choices with h | h | h | h <;> omega
  have low109 : L 10 9=(A 10 10+L 10 10)/10 :=
    r.low 10 (by decide) 9 (by decide) (by decide)
  have linear : A 10 10=A 11 9+9*L 10 9 :=
    even_zero_remainder (A 10 10) (L 10 10) (L 10 9) (A 11 9)
      (r.bounds 10 (by decide) 10).1
      (r.bounds 10 (by decide) 10).2.1 bit109 ysmall low109 yform
  have pairs : TenthPairCases A L :=
    tenth_pair_scalar (A 9 10) (L 9 10) (L 10 9) (A 11 9)
      (r.bounds 9 (by decide) 10).2.1 bit109
      (wform.symm.trans linear) choices
  exact ⟨h118,twelve,eleven,linear,pairs⟩

private theorem shifted_first_eighth {A L H : Nat → Nat → Nat}
    (p : Query22LeftBoundaryRigidity.Profile
      (fun i d => A (i+12) d)
      (fun i d => L (i+12) d)
      (fun i d => H (i+12) d)) :
    A 13 8=4 ∨ A 13 8=9 := by
  rcases p with
    ⟨_a06,_l06,_h06,_a07,_h07,_a08,_h08,_a16,_l16,_h16,
      _a17,_l17,_h17,cases8,_rest⟩
  exact cases8

/-- The original current and shifted observed windows supply every anchor. -/
theorem observed_right_carry_zero_seam_restriction
    {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (values : Values A) (inlets : Inlets L)
    (zero : L 9 9=0) : Profile A L H := by
  have c0 : Query22TenthRightCarryZeroBoundary.RightCarryZeroProfile A L H :=
    Query22TenthRightCarryZeroBoundary.observed_right_carry_zero_boundary
      r values inlets zero
  have seam : Query22NinthOverlapSeamRigidity.OverlapSeamProfile A L :=
    Query22NinthOverlapSeamRigidity.ninth_overlap_seam_rigidity A L H
      r.base.current values.1 inlets.1 r.base.shifted.base values.2 inlets.2
  obtain ⟨a118,a128⟩ : A 11 8=5 ∧ A 12 8=10 := by
    rcases seam.2.2.2.2.2 with
      ⟨_a88,_a98,_l98,_a107,_l107,_a108,a118,_l118,_l127,a128⟩
    exact ⟨a118,a128⟩
  have later_profile : Query22LeftBoundaryRigidity.Profile
      (fun i d => A (i+12) d)
      (fun i d => L (i+12) d)
      (fun i d => H (i+12) d) :=
    Query22LeftBoundaryRigidity.left_boundary_profile
      (fun i d => A (i+12) d)
      (fun i d => L (i+12) d)
      (fun i d => H (i+12) d)
      r.base.shifted.base values.2 inlets.2
  exact right_carry_zero_seam_restriction_core
    r c0 a118 a128 (shifted_first_eighth later_profile)

#print axioms UniformSixRelaxationProbe.Query22RightCarryZeroSeamRestriction.row_twelve_seam_boundary
#print axioms UniformSixRelaxationProbe.Query22RightCarryZeroSeamRestriction.right_carry_zero_seam_restriction_core
#print axioms UniformSixRelaxationProbe.Query22RightCarryZeroSeamRestriction.observed_right_carry_zero_seam_restriction
end UniformSixRelaxationProbe.Query22RightCarryZeroSeamRestriction
