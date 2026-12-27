import Query22C0HighPairScalar
import P196.UniformSixRelaxationProbe.Query22RightCarryZeroSeamRestriction
import P196.UniformSixRelaxationProbe.Query22C0ZeroPairEleventhProfile

/-! Actual-array continuation for the four high C0 pairs. The initial result
uses only Tenth Rules and the SAME shifted observed profiles. Root's six
already verified scalar lemmas are imported under their original leaf module.
The final extension adds the explicit depth-eleven Boundary and reuses the
shared-middle theorem; it does not repeat the scalar classification. -/
namespace UniformSixRelaxationProbe.Query22C0HighPairContinuation
open Query22ThirdObservedLapTenthRules
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

def InitialCases (y e v : Nat) : Prop :=
  (y=1 ∧ e=1 ∧ v=3) ∨ (y=4 ∧ e=0 ∧ v=8) ∨
  (y=6 ∧ e=0 ∧ v=12) ∨ (y=8 ∧ e=1 ∧ v=17)

def TwelveCases (v b t : Nat) : Prop :=
  (v=3 ∧ b=0 ∧ t=4) ∨ (v=8 ∧ b=0 ∧ t=9) ∨
  (v=12 ∧ b=1 ∧ t=4) ∨ (v=17 ∧ b=1 ∧ t=9)

private theorem initial_five (y e v b : Nat) (p : InitialCases y e v)
    (eq : 10=y+9*b) : y=1 ∧ e=1 ∧ v=3 ∧ b=1 := by
  rcases p with h | h | h | h <;> omega

private theorem initial_six (y e v b : Nat) (p : InitialCases y e v)
    (eq : 13=y+9*b) : y=4 ∧ e=0 ∧ v=8 ∧ b=1 := by
  rcases p with h | h | h | h <;> omega

private theorem initial_seven (y e v b : Nat) (p : InitialCases y e v)
    (eq : 15=y+9*b) : y=6 ∧ e=0 ∧ v=12 ∧ b=1 := by
  rcases p with h | h | h | h <;> omega

private theorem initial_eight (y e v b : Nat) (p : InitialCases y e v)
    (eq : 17=y+9*b) : y=8 ∧ e=1 ∧ v=17 ∧ b=1 := by
  rcases p with h | h | h | h <;> omega

private theorem initial_bound (y e v : Nat) (p : InitialCases y e v) : y≤8 := by
  rcases p with h | h | h | h <;> omega

private theorem output_four (v b t : Nat) (p : TwelveCases v b t)
    (hv : v=3 ∨ v=12) : t=4 := by
  rcases p with hp | hp | hp | hp <;> rcases hv with hv | hv <;> omega

private theorem output_nine (v b t : Nat) (p : TwelveCases v b t)
    (hv : v=8 ∨ v=17) : t=9 := by
  rcases p with hp | hp | hp | hp <;> rcases hv with hv | hv <;> omega

private theorem decimal_band (n q : Nat) (eq : q=n/10) :
    10*q≤n ∧ n≤10*q+9 := by
  have split := Nat.mod_add_div n 10
  rw [← eq] at split
  have remainder : n%10<10 := Nat.mod_lt n (by decide)
  constructor <;> omega

private theorem small_high (a p q : Nat) (ha : a≤8) (hp : p≤1)
    (eq : q=(a+p)/10) : q=0 := by
  exact eq.trans (Nat.div_eq_of_lt (by omega))

private theorem large_high (a p q : Nat) (lo : 10≤a) (hi : a≤18) (hp : p≤1)
    (eq : q=(a+p)/10) : q=1 := by
  obtain ⟨lower,upper⟩ := decimal_band (a+p) q eq
  clear eq
  omega

private theorem even_ten_upper (b v h x : Nat) (hb : b≤1)
    (eq : x=(10+b)%10+(v+h)%10) : x≤10 := by
  have first : (10+b)%10=b := by omega
  have second : (v+h)%10<10 := Nat.mod_lt _ (by decide)
  rw [first] at eq
  omega

private theorem even_thirteen_lower (b v h x : Nat) (hb : b≤1)
    (eq : x=(13+b)%10+(v+h)%10) : 3≤x := by
  have first : (13+b)%10=3+b := by omega
  rw [first] at eq
  omega

private theorem even_fifteen_lower (b v h x : Nat) (hb : b≤1)
    (eq : x=(15+b)%10+(v+h)%10) : 5≤x := by
  have first : (15+b)%10=5+b := by omega
  rw [first] at eq
  omega

def PostZero (A L : Nat → Nat → Nat) : Prop :=
  (A 13 9=4 ∧ L 13 9=1 ∧ A 14 9=9 ∧ L 14 9=1 ∧ A 15 8=9) ∨
  (A 13 9=7 ∧ L 13 9=0 ∧ A 14 9=14 ∧ A 15 8=4)

def PostOne (A L : Nat → Nat → Nat) : Prop :=
  (A 13 9=4 ∧ L 13 9=0 ∧ A 14 9=9 ∧ L 14 9=1 ∧ A 15 8=9) ∨
  (A 13 9=6 ∧ L 13 9=1 ∧ A 14 9=14 ∧ A 15 8=4) ∨
  (A 13 9=9 ∧ L 13 9=0 ∧ A 14 9=9 ∧ L 14 9=1 ∧ A 15 8=9)

structure Common (A L H : Nat → Nat → Nat) : Prop where
  rows : InitialCases (A 11 9) (L 11 9) (A 12 9)
  twelve : TwelveCases (A 12 9) (L 12 8) (A 13 8)
  linear : A 10 10=A 11 9+9*L 10 9
  tenth : A 10 10=2*A 9 10+L 9 10
  high119 : H 11 9=0
  high137 : H 13 7=1
  tail_small : A 13 9+L 13 9≤9
  tail_lower : 10≤A 14 9+L 14 9
  tail_step : A 15 8=(A 14 9)%10
  later : A 15 8=4 ∨ A 15 8=9
  even1010 : A 11 10=(A 10 10+L 10 10)%10+(A 10 11+H 10 10)%10
  low119 : L 11 9=(A 11 10+L 11 10)/10
  odd1110 : A 12 10=(A 11 10+L 11 10)%10+(A 11 10+H 11 9)%10
  low129 : L 12 9=(A 12 10+L 12 10)/10
  high129 : H 12 9=(A 12 9+H 12 8)/10
  even129 : A 13 9=(A 12 9+L 12 9)%10+(A 12 10+H 12 9)%10
  high138 : H 13 8=(A 13 8+H 13 7)/10
  odd139 : A 14 9=(A 13 9+L 13 9)%10+(A 13 9+H 13 8)%10

theorem common {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (c0 : Query22TenthRightCarryZeroBoundary.RightCarryZeroProfile A L H)
    (restriction : Query22RightCarryZeroSeamRestriction.Profile A L H)
    (left : Query22LeftBoundaryRigidity.Profile
      (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d)) :
    Common A L H := by
  rcases c0 with ⟨_B,_b,_e,_a810,_h810,_a99,_a109,_h99,_h109,_h910,
    _small,tenth,_residue,_lifts⟩
  rcases restriction with ⟨_h118,twelve,rows,linear,_pairs⟩
  have small119 : A 11 9≤8 := initial_bound _ _ _ rows
  have high119 : H 11 9=(A 11 9+H 11 8)/10 :=
    r.high 11 (by decide) 9 (by decide) (by decide)
  have h119 : H 11 9=0 := small_high (A 11 9) (H 11 8) (H 11 9)
    small119 (r.bounds 11 (by decide) 8).2.2 high119
  rcases left with
    ⟨_a06,_l06,_h06,_a07,_h07,_a08,_h08,_a16,_l16,_h16,
      _a17,_l17,h137,_a18,l138,_l25,_a26,_l26,_h26,_a27,_l27,_h27,
      a148,l148,h148,later,_l38⟩
  have low138 : L 13 8=(A 13 9+L 13 9)/10 :=
    r.low 13 (by decide) 8 (by decide) (by decide)
  have small : A 13 9+L 13 9≤9 :=
    (decimal_band (A 13 9+L 13 9) 0
      (by simpa only [l138] using low138)).2
  have low148 : L 14 8=(A 14 9+L 14 9)/10 :=
    r.low 14 (by decide) 8 (by decide) (by decide)
  have lower : 10≤A 14 9+L 14 9 :=
    (decimal_band (A 14 9+L 14 9) 1
      (by simpa only [l148] using low148)).1
  have even148 : A 15 8=(A 14 8+L 14 8)%10+(A 14 9+H 14 8)%10 :=
    r.even 14 (by decide) (by decide) 8 (by decide) (by decide)
  have nine_one_mod : (9 + 1 : Nat) % 10 = 0 := by decide
  have last : A 15 8=(A 14 9)%10 := by
    simpa only [a148,l148,h148,nine_one_mod,Nat.add_zero,Nat.zero_add] using even148
  exact {
    rows := rows
    twelve := twelve
    linear := linear
    tenth := tenth
    high119 := h119
    high137 := h137
    tail_small := small
    tail_lower := lower
    tail_step := last
    later := later
    even1010 := r.even 10 (by decide) (by decide) 10 (by decide) (by decide)
    low119 := r.low 11 (by decide) 9 (by decide) (by decide)
    odd1110 := r.odd 11 (by decide) (by decide) 10 (by decide) (by decide)
    low129 := r.low 12 (by decide) 9 (by decide) (by decide)
    high129 := r.high 12 (by decide) 9 (by decide) (by decide)
    even129 := r.even 12 (by decide) (by decide) 9 (by decide) (by decide)
    high138 := r.high 13 (by decide) 8 (by decide) (by decide)
    odd139 := r.odd 13 (by decide) (by decide) 9 (by decide) (by decide) }

theorem array_post_zero {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (d : Common A L H) (h138 : H 13 8=0) : PostZero A L := by
  exact Query22C0HighPairScalar.post_zero
    (A 13 9) (L 13 9) (A 14 9) (L 14 9) (A 15 8)
    (r.bounds 13 (by decide) 9).2.1 (r.bounds 14 (by decide) 9).2.1
    d.tail_small (r.bounds 14 (by decide) 9).1 d.tail_lower
    (by simpa only [h138,Nat.add_zero] using d.odd139) d.tail_step d.later

theorem array_post_one {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (d : Common A L H) (h138 : H 13 8=1) : PostOne A L := by
  exact Query22C0HighPairScalar.post_one
    (A 13 9) (L 13 9) (A 14 9) (L 14 9) (A 15 8)
    (r.bounds 13 (by decide) 9).2.1 (r.bounds 14 (by decide) 9).2.1
    d.tail_small (r.bounds 14 (by decide) 9).1 d.tail_lower
    (by simpa only [h138] using d.odd139) d.tail_step d.later

private theorem post_zero_four {A L : Nat → Nat → Nat}
    (p : PostZero A L) (four : A 13 9=4) :
    L 13 9=1 ∧ A 14 9=9 ∧ L 14 9=1 ∧ A 15 8=9 := by
  rcases p with h | h
  · exact h.2
  · have impossible : (4 : Nat)=7 := four.symm.trans h.1
    cases impossible

private theorem post_zero_seven {A L : Nat → Nat → Nat}
    (p : PostZero A L) (seven : A 13 9=7) :
    L 13 9=0 ∧ A 14 9=14 ∧ A 15 8=4 := by
  rcases p with h | h
  · have impossible : (7 : Nat)=4 := seven.symm.trans h.1
    cases impossible
  · exact h.2

private theorem post_one_nine {A L : Nat → Nat → Nat}
    (p : PostOne A L) (nine : A 13 9=9) :
    L 13 9=0 ∧ A 14 9=9 ∧ L 14 9=1 ∧ A 15 8=9 := by
  rcases p with h | h | h
  · have impossible : (9 : Nat)=4 := nine.symm.trans h.1
    cases impossible
  · have impossible : (9 : Nat)=6 := nine.symm.trans h.1
    cases impossible
  · exact h.2

private theorem summand_le (p b : Nat) (h : p+b≤9) : p≤9 := by
  omega

def FiveProfile (A L H : Nat → Nat → Nat) : Prop :=
  A 11 10=10 ∧ L 11 10=1 ∧ A 12 10=1 ∧ L 12 9=0 ∧ A 13 9=4 ∧
  L 13 9=1 ∧ A 14 9=9 ∧ L 14 9=1 ∧ A 15 8=9 ∧
  Query22C0ZeroPairEleventhProfile.SharedMiddlePorts A L H

def SixProfile (A L : Nat → Nat → Nat) : Prop :=
  A 11 10=5 ∧ L 11 10=0 ∧ A 12 10=10 ∧ L 12 9=1 ∧ A 13 9=9 ∧
  L 13 9=0 ∧ A 14 9=9 ∧ L 14 9=1 ∧ A 15 8=9

def SevenProfile (A L : Nat → Nat → Nat) : Prop :=
  (A 11 10=5 ∧ L 11 10=0 ∧ A 12 10=10 ∧ L 12 9=1 ∧ A 13 9=4 ∧
    L 13 9=1 ∧ A 14 9=9 ∧ L 14 9=1 ∧ A 15 8=9) ∨
  (A 11 10=6 ∧ L 11 10=1 ∧ A 12 10=13 ∧ L 12 9=1 ∧ A 13 9=7 ∧
    L 13 9=0 ∧ A 14 9=14 ∧ A 15 8=4)

def EightProfile (A L : Nat → Nat → Nat) : Prop :=
  (A 11 10=10 ∧ L 11 10=1 ∧ A 12 10=1 ∧ L 12 9=0 ∧ A 13 9=9 ∧
    L 13 9=0 ∧ A 14 9=9 ∧ L 14 9=1 ∧ A 15 8=9) ∨
  (A 11 10=15 ∧ L 11 10=0 ∧ A 12 10=10 ∧ L 12 9=1 ∧ A 13 9=9 ∧
    L 13 9=0 ∧ A 14 9=9 ∧ L 14 9=1 ∧ A 15 8=9)

private theorem case_five {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (d : Common A L H)
    (az : A 9 10=5) (lf : L 9 10=0) : FiveProfile A L H := by
  have w : A 10 10=10 := by simpa only [az,lf] using d.tenth
  obtain ⟨_y,lowbit,v,_b⟩ := initial_five (A 11 9) (L 11 9) (A 12 9) (L 10 9)
    d.rows (by simpa only [w] using d.linear)
  have a138 : A 13 8=4 := output_four _ _ _ d.twelve (Or.inl v)
  have h138 : H 13 8=0 := by simpa only [a138,d.high137] using d.high138
  have post : PostZero A L := array_post_zero r d h138
  have allowed : A 13 9=4 ∨ A 13 9=7 := by
    rcases post with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have h129 : H 12 9=0 := small_high 3 (H 12 8) (H 12 9) (by decide)
    (r.bounds 12 (by decide) 8).2.2 (by simpa only [v] using d.high129)
  have xbound : A 11 10≤10 :=
    even_ten_upper (L 10 10) (A 10 11) (H 10 10) (A 11 10)
      (r.bounds 10 (by decide) 10).2.1 (by simpa only [w] using d.even1010)
  have band : 10≤A 11 10+L 11 10 ∧ A 11 10+L 11 10≤19 :=
    decimal_band (A 11 10+L 11 10) 1 (by simpa only [lowbit] using d.low119)
  obtain ⟨x,l,n,k,p⟩ := Query22C0HighPairScalar.high_five
    (A 11 10) (L 11 10) (A 12 10) (L 12 10) (L 12 9) (A 13 9)
    xbound (r.bounds 11 (by decide) 10).2.1 (r.bounds 12 (by decide) 10).2.1
    (r.bounds 12 (by decide) 9).2.1 band.1 band.2
    (by simpa only [d.high119,Nat.add_zero] using d.odd1110) d.low129
    (by simpa only [v,h129,Nat.add_zero] using d.even129) allowed
  obtain ⟨l139,a149,l149,a158⟩ := post_zero_four post p
  have high1110 : H 11 10=(A 11 10+H 11 9)/10 :=
    r.high 11 (by decide) 10 (by decide) (by decide)
  have h1110 : H 11 10=1 := by simpa only [x,d.high119] using high1110
  have high1210 : H 12 10=(A 12 10+H 12 9)/10 :=
    r.high 12 (by decide) 10 (by decide) (by decide)
  have h1210 : H 12 10=0 := by simpa only [n,h129] using high1210
  have high139 : H 13 9=(A 13 9+H 13 8)/10 :=
    r.high 13 (by decide) 9 (by decide) (by decide)
  have h139 : H 13 9=0 := by simpa only [p,h138] using high139
  have middle : Query22C0ZeroPairEleventhProfile.SharedMiddlePorts A L H :=
    ⟨x,l,h1110,n,h1210,l139,h139,l149⟩
  exact ⟨x,l,n,k,p,l139,a149,l149,a158,middle⟩

private theorem case_six {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (d : Common A L H)
    (az : A 9 10=6) (lf : L 9 10=1) : SixProfile A L := by
  have w : A 10 10=13 := by simpa only [az,lf] using d.tenth
  obtain ⟨_y,lowbit,v,_b⟩ := initial_six (A 11 9) (L 11 9) (A 12 9) (L 10 9)
    d.rows (by simpa only [w] using d.linear)
  have a138 : A 13 8=9 := output_nine _ _ _ d.twelve (Or.inl v)
  have h138 : H 13 8=1 := by simpa only [a138,d.high137] using d.high138
  have post : PostOne A L := array_post_one r d h138
  have h129 : H 12 9=0 := small_high 8 (H 12 8) (H 12 9) (by decide)
    (r.bounds 12 (by decide) 8).2.2 (by simpa only [v] using d.high129)
  have xbound : 3≤A 11 10 :=
    even_thirteen_lower (L 10 10) (A 10 11) (H 10 10) (A 11 10)
      (r.bounds 10 (by decide) 10).2.1 (by simpa only [w] using d.even1010)
  have band : A 11 10+L 11 10≤9 :=
    (decimal_band (A 11 10+L 11 10) 0 (by simpa only [lowbit] using d.low119)).2
  obtain ⟨x,l,n,k,p⟩ := Query22C0HighPairScalar.high_six
    (A 11 10) (L 11 10) (A 12 10) (L 12 10) (L 12 9) (A 13 9)
    xbound (r.bounds 11 (by decide) 10).2.1 (r.bounds 12 (by decide) 10).2.1
    (r.bounds 12 (by decide) 9).2.1 (r.bounds 12 (by decide) 10).1 band
    (by simpa only [d.high119,Nat.add_zero] using d.odd1110) d.low129
    (by simpa only [v,h129,Nat.add_zero] using d.even129)
    (summand_le _ _ d.tail_small)
  obtain ⟨l139,a149,l149,a158⟩ := post_one_nine post p
  exact ⟨x,l,n,k,p,l139,a149,l149,a158⟩

private theorem case_seven {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (d : Common A L H)
    (az : A 9 10=7) (lf : L 9 10=1) : SevenProfile A L := by
  have w : A 10 10=15 := by simpa only [az,lf] using d.tenth
  obtain ⟨_y,lowbit,v,_b⟩ := initial_seven (A 11 9) (L 11 9) (A 12 9) (L 10 9)
    d.rows (by simpa only [w] using d.linear)
  have a138 : A 13 8=4 := output_four _ _ _ d.twelve (Or.inr v)
  have h138 : H 13 8=0 := by simpa only [a138,d.high137] using d.high138
  have post : PostZero A L := array_post_zero r d h138
  have allowed : A 13 9=4 ∨ A 13 9=7 := by
    rcases post with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have h129 : H 12 9=1 := large_high 12 (H 12 8) (H 12 9) (by decide) (by decide)
    (r.bounds 12 (by decide) 8).2.2 (by simpa only [v] using d.high129)
  have xbound : 5≤A 11 10 :=
    even_fifteen_lower (L 10 10) (A 10 11) (H 10 10) (A 11 10)
      (r.bounds 10 (by decide) 10).2.1 (by simpa only [w] using d.even1010)
  have band : A 11 10+L 11 10≤9 :=
    (decimal_band (A 11 10+L 11 10) 0 (by simpa only [lowbit] using d.low119)).2
  have next := Query22C0HighPairScalar.high_seven
    (A 11 10) (L 11 10) (A 12 10) (L 12 10) (L 12 9) (A 13 9)
    xbound (r.bounds 11 (by decide) 10).2.1 (r.bounds 12 (by decide) 10).2.1
    (r.bounds 12 (by decide) 9).2.1 (r.bounds 12 (by decide) 10).1 band
    (by simpa only [d.high119,Nat.add_zero] using d.odd1110) d.low129
    (by simpa only [v,h129] using d.even129) allowed
  rcases next with ⟨x,l,n,k,p⟩ | ⟨x,l,n,k,p⟩
  · obtain ⟨l139,a149,l149,a158⟩ := post_zero_four post p
    exact Or.inl ⟨x,l,n,k,p,l139,a149,l149,a158⟩
  · obtain ⟨l139,a149,a158⟩ := post_zero_seven post p
    exact Or.inr ⟨x,l,n,k,p,l139,a149,a158⟩

private theorem case_eight {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (d : Common A L H)
    (az : A 9 10=8) (lf : L 9 10=1) : EightProfile A L := by
  have w : A 10 10=17 := by simpa only [az,lf] using d.tenth
  obtain ⟨_y,lowbit,v,_b⟩ := initial_eight (A 11 9) (L 11 9) (A 12 9) (L 10 9)
    d.rows (by simpa only [w] using d.linear)
  have a138 : A 13 8=9 := output_nine _ _ _ d.twelve (Or.inr v)
  have h138 : H 13 8=1 := by simpa only [a138,d.high137] using d.high138
  have post : PostOne A L := array_post_one r d h138
  have allowed : A 13 9=4 ∨ A 13 9=6 ∨ A 13 9=9 := by
    rcases post with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1)
  have h129 : H 12 9=1 := large_high 17 (H 12 8) (H 12 9) (by decide) (by decide)
    (r.bounds 12 (by decide) 8).2.2 (by simpa only [v] using d.high129)
  have band : 10≤A 11 10+L 11 10 ∧ A 11 10+L 11 10≤19 :=
    decimal_band (A 11 10+L 11 10) 1 (by simpa only [lowbit] using d.low119)
  have next := Query22C0HighPairScalar.high_eight
    (A 11 10) (L 11 10) (A 12 10) (L 12 10) (L 12 9) (A 13 9)
    (r.bounds 11 (by decide) 10).1
    (r.bounds 11 (by decide) 10).2.1 (r.bounds 12 (by decide) 10).2.1
    (r.bounds 12 (by decide) 9).2.1 (r.bounds 12 (by decide) 10).1 band.1 band.2
    (by simpa only [d.high119,Nat.add_zero] using d.odd1110) d.low129
    (by simpa only [v,h129] using d.even129) allowed
  rcases next with ⟨x,l,n,k,p⟩ | ⟨x,l,n,k,p⟩
  · obtain ⟨l139,a149,l149,a158⟩ := post_one_nine post p
    exact Or.inl ⟨x,l,n,k,p,l139,a149,l149,a158⟩
  · obtain ⟨l139,a149,l149,a158⟩ := post_one_nine post p
    exact Or.inr ⟨x,l,n,k,p,l139,a149,l149,a158⟩

def HighPairCases (A L : Nat → Nat → Nat) : Prop :=
  (A 9 10=5 ∧ L 9 10=0) ∨ (A 9 10=6 ∧ L 9 10=1) ∨
  (A 9 10=7 ∧ L 9 10=1) ∨ (A 9 10=8 ∧ L 9 10=1)

def HighPairProfile (A L H : Nat → Nat → Nat) : Prop :=
  (A 9 10=5 ∧ L 9 10=0 ∧ FiveProfile A L H) ∨
  (A 9 10=6 ∧ L 9 10=1 ∧ SixProfile A L) ∨
  (A 9 10=7 ∧ L 9 10=1 ∧ SevenProfile A L) ∨
  (A 9 10=8 ∧ L 9 10=1 ∧ EightProfile A L)

/-- The four high C0 pairs retain exactly the stated necessary correlated arms.
No extra depth-eleven Boundary is required for this initial continuation. -/
theorem c0_high_pair_continuation_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (c0 : Query22TenthRightCarryZeroBoundary.RightCarryZeroProfile A L H)
    (restriction : Query22RightCarryZeroSeamRestriction.Profile A L H)
    (left : Query22LeftBoundaryRigidity.Profile
      (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d))
    (selected : HighPairCases A L) : HighPairProfile A L H := by
  have d := common r c0 restriction left
  rcases selected with ⟨az,lf⟩ | ⟨az,lf⟩ | ⟨az,lf⟩ | ⟨az,lf⟩
  · exact Or.inl ⟨az,lf,case_five r d az lf⟩
  · exact Or.inr (Or.inl ⟨az,lf,case_six r d az lf⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨az,lf,case_seven r d az lf⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨az,lf,case_eight r d az lf⟩))

/-- Current and shifted observations supply all premises on identical arrays. -/
theorem observed_c0_high_pair_continuation {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (values : Values A) (inlets : Inlets L)
    (zero : L 9 9=0) (selected : HighPairCases A L) : HighPairProfile A L H := by
  have c0 := Query22TenthRightCarryZeroBoundary.observed_right_carry_zero_boundary
    r values inlets zero
  have restriction :=
    Query22RightCarryZeroSeamRestriction.observed_right_carry_zero_seam_restriction
      r values inlets zero
  have left := Query22LeftBoundaryRigidity.left_boundary_profile
    (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d)
    r.base.shifted.base values.2 inlets.2
  exact c0_high_pair_continuation_core r c0 restriction left selected

private theorem five_middle {A L H : Nat → Nat → Nat} (p : FiveProfile A L H) :
    Query22C0ZeroPairEleventhProfile.SharedMiddlePorts A L H := by
  rcases p with ⟨_x,_l,_n,_k,_p,_l139,_a149,_l149,_a158,middle⟩
  exact middle

/-- With the explicit additional Boundary, high-five reuses the already
authored shared-middle continuation without repeating its arithmetic. -/
theorem observed_high_five_eleventh_modes {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (values : Values A) (inlets : Inlets L)
    (zero : L 9 9=0) (az : A 9 10=5) (lf : L 9 10=0)
    (extra : Query22ShiftedTenthBoundary.Boundary A L H) :
    Query22C0ZeroPairEleventhProfile.LaterEleventhProfile A L := by
  have p := observed_c0_high_pair_continuation r values inlets zero (Or.inl ⟨az,lf⟩)
  have five : FiveProfile A L H := by
    rcases p with h | h | h | h
    · exact h.2.2
    · have impossible : (5 : Nat)=6 := az.symm.trans h.1
      cases impossible
    · have impossible : (5 : Nat)=7 := az.symm.trans h.1
      cases impossible
    · have impossible : (5 : Nat)=8 := az.symm.trans h.1
      cases impossible
  exact Query22C0ZeroPairEleventhProfile.shared_eleventh_modes_core r extra (five_middle five)

#print axioms UniformSixRelaxationProbe.Query22C0HighPairContinuation.c0_high_pair_continuation_core
#print axioms UniformSixRelaxationProbe.Query22C0HighPairContinuation.observed_c0_high_pair_continuation
#print axioms UniformSixRelaxationProbe.Query22C0HighPairContinuation.observed_high_five_eleventh_modes
#print axioms UniformSixRelaxationProbe.Query22C0HighPairContinuation.common
#print axioms UniformSixRelaxationProbe.Query22C0HighPairContinuation.array_post_zero
#print axioms UniformSixRelaxationProbe.Query22C0HighPairContinuation.array_post_one
end UniformSixRelaxationProbe.Query22C0HighPairContinuation
