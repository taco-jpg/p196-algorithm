import P196.UniformSixRelaxationProbe.Query22RightCarryZeroSeamRestriction
import P196.UniformSixRelaxationProbe.Query22ShiftedTenthBoundary

/-! Necessary depth-eleven ports for the C0 pair A(9,10)=0, L(9,10)=1.
Every occurrence refers to the SAME arrays. The extra low10/high11/update11
boundary remains explicit. The shifted observed rows eliminate one actual
carry branch, while both subsequent depth-eleven modes remain available.
No low11 law, depth12 update, hidden period, or realizability assertion occurs. -/
namespace UniformSixRelaxationProbe.Query22C0ZeroPairEleventhProfile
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

private theorem second_remainder (n : Nat) (lo : 10≤n) (hi : n≤19) :
    n%10+10=n := by
  have quotient : n/10=1 := by omega
  have split := Nat.mod_add_div n 10
  rw [quotient] at split
  simpa only [Nat.mul_one] using split

private theorem small_high (a p q : Nat) (ha : a≤8) (hp : p≤1)
    (eq : q=(a+p)/10) : q=0 := by
  exact eq.trans (Nat.div_eq_of_lt (by omega))

private theorem one_linear (y b : Nat) (eq : 1=y+9*b) :
    y=1 ∧ b=0 := by
  omega

private theorem row_eleven_one {A L : Nat → Nat → Nat}
    (p : Query22RightCarryZeroSeamRestriction.RowElevenCases A L)
    (one : A 11 9=1) : L 11 9=1 ∧ A 12 9=3 := by
  rcases p with h | h | h | h
  · exact h.2
  · have impossible : (1 : Nat)=4 := one.symm.trans h.1
    cases impossible
  · have impossible : (1 : Nat)=6 := one.symm.trans h.1
    cases impossible
  · have impossible : (1 : Nat)=8 := one.symm.trans h.1
    cases impossible

private theorem row_twelve_three {A L : Nat → Nat → Nat}
    (p : Query22RightCarryZeroSeamRestriction.RowTwelveCases A L)
    (three : A 12 9=3) : L 12 8=0 ∧ A 13 8=4 := by
  rcases p with h | h | h | h
  · exact h.2
  · have impossible : (3 : Nat)=8 := three.symm.trans h.1
    cases impossible
  · have impossible : (3 : Nat)=12 := three.symm.trans h.1
    cases impossible
  · have impossible : (3 : Nat)=17 := three.symm.trans h.1
    cases impossible

private theorem shifted_later_anchors {A L H : Nat → Nat → Nat}
    (p : Query22LeftBoundaryRigidity.Profile
      (fun i d => A (i+12) d)
      (fun i d => L (i+12) d)
      (fun i d => H (i+12) d)) :
    A 14 8=9 ∧ L 14 8=1 ∧ H 14 8=0 ∧ (A 15 8=4 ∨ A 15 8=9) := by
  rcases p with
    ⟨_a06,_l06,_h06,_a07,_h07,_a08,_h08,_a16,_l16,_h16,
      _a17,_l17,_h17,_a18,_l18,_l25,_a26,_l26,_h26,_a27,_l27,_h27,
      a28,l28,h28,a38,_l38⟩
  exact ⟨a28,l28,h28,a38⟩

private theorem nine_low_one (b : Nat) (hb : b≤1)
    (eq : 1=(9+b)/10) : b=1 := by
  obtain ⟨lo,_hi⟩ := decimal_band (9+b) 1 eq
  clear eq
  omega

private theorem nine_low_zero (b : Nat) (_hb : b≤1)
    (eq : 0=(9+b)/10) : b=0 := by
  obtain ⟨_lo,hi⟩ := decimal_band (9+b) 0 eq
  clear eq
  omega

private theorem remainder_bound (a h x : Nat)
    (eq : x=(a+h)%10) : x≤9 := by
  have rem : (a+h)%10<10 := Nat.mod_lt _ (by decide)
  omega

private theorem low_one_below_nine (x p : Nat) (hx : x≤9) (hp : p≤1)
    (eq : 1=(x+p)/10) : x=9 ∧ p=1 := by
  obtain ⟨lo,_hi⟩ := decimal_band (x+p) 1 eq
  clear eq
  omega

private theorem even_one_nine (b y : Nat) (hb : b≤1)
    (step : y=(1+b)%10+9) : y=10+b := by
  have rem : (1+b)%10=1+b := Nat.mod_eq_of_lt (by omega)
  rw [rem] at step
  omega

private theorem odd_ten_bit (b c y z : Nat) (hb : b≤1) (hc : c≤1)
    (value : y=10+b) (step : z=(y+c)%10+y%10) : z=2*b+c := by
  have rem1 : (y+c)%10+10=y+c :=
    second_remainder (y+c) (by omega) (by omega)
  have rem2 : y%10+10=y := second_remainder y (by omega) (by omega)
  omega

private theorem two_bit_bound (b c z : Nat) (hb : b≤1) (hc : c≤1)
    (eq : z=2*b+c) : z≤3 := by
  omega

private theorem even_three_bits (b c z y : Nat) (hb : b≤1) (hc : c≤1)
    (value : z=2*b+c) (step : y=3+z%10) : y=3+2*b+c := by
  have small : z<10 := by omega
  rw [Nat.mod_eq_of_lt small] at step
  omega

private theorem three_bits_bound (b c y : Nat) (hb : b≤1) (hc : c≤1)
    (eq : y=3+2*b+c) : y≤6 := by
  omega

private theorem odd_three_bits (b c d y v : Nat)
    (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (value : y=3+2*b+c) (step : v=(y+d)%10+y%10) :
    v=6+4*b+2*c+d := by
  have rem1 : (y+d)%10=y+d := Nat.mod_eq_of_lt (by omega)
  have rem2 : y%10=y := Nat.mod_eq_of_lt (by omega)
  rw [rem1,rem2] at step
  omega

private theorem shifted_tail_forces (b c d k v out : Nat)
    (hb : b≤1) (hc : c≤1) (hd : d≤1) (hk : k≤1)
    (value : v=6+4*b+2*c+d)
    (low : 1=(v+k)/10) (step : out=v%10)
    (later : out=4 ∨ out=9) :
    b=0 ∧ c=1 ∧ d=1 ∧ v=9 ∧ k=1 ∧ out=9 := by
  obtain ⟨lo,_hi⟩ := decimal_band (v+k) 1 low
  clear low
  have lower : 9≤v := by omega
  have upper : v≤13 := by omega
  have nine : v=9 := by
    by_cases small : v<10
    · omega
    · have rem : v%10+10=v := second_remainder v (by omega) (by omega)
      rcases later with four | nine <;> omega
  have out_nine : out=9 := by simpa only [nine] using step
  exact ⟨by omega,by omega,by omega,nine,by omega,out_nine⟩

private theorem even_one_bound (k v x : Nat) (hk : k≤1)
    (step : x=(1+k)%10+v%10) : x≤11 := by
  have remk : (1+k)%10=1+k := Nat.mod_eq_of_lt (by omega)
  have remv : v%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt v (by decide))
  rw [remk] at step
  omega

theorem two_low_ones_small (x p y q : Nat)
    (hx : x≤11) (hp : p≤1) (hq : q≤1)
    (lowx : 1=(x+p)/10) (lowy : 1=(y+q)/10)
    (step : y=(x+p)%10+x%10) :
    x=9 ∧ p=1 ∧ y=9 ∧ q=1 := by
  obtain ⟨lox,hix⟩ := decimal_band (x+p) 1 lowx
  obtain ⟨loy,_hiy⟩ := decimal_band (y+q) 1 lowy
  clear lowx lowy
  by_cases small : x<10
  · have x9 : x=9 := by omega
    have p1 : p=1 := by omega
    have y9 : y=9 := by simpa only [x9,p1] using step
    exact ⟨x9,p1,y9,by omega⟩
  · have rem1 : (x+p)%10+10=x+p := second_remainder (x+p) lox hix
    have rem2 : x%10+10=x := second_remainder x (by omega) (by omega)
    omega

private theorem twelve_modes (k v t : Nat) (hk : k≤1) (hv : v≤18)
    (ht : t≤1) (low : k=(v+t)/10)
    (step : 9=(1+k)%10+v%10) :
    (k=0 ∧ v=8) ∨ (k=1 ∧ v=17) := by
  obtain ⟨lo,hi⟩ := decimal_band (v+t) k low
  clear low
  have remk : (1+k)%10=1+k := Nat.mod_eq_of_lt (by omega)
  rw [remk] at step
  by_cases zero : k=0
  · have small : v<10 := by omega
    rw [Nat.mod_eq_of_lt small] at step
    exact Or.inl ⟨zero,by omega⟩
  · have one : k=1 := by omega
    have lower : 10≤v := by
      by_cases small : v<10
      · rw [Nat.mod_eq_of_lt small] at step
        omega
      · omega
    have rem : v%10+10=v := second_remainder v lower (by omega)
    exact Or.inr ⟨one,by omega⟩

private theorem preceding_mode (x e v : Nat) (hx : x≤18) (he : e≤1)
    (low : 1=(x+e)/10)
    (step : v=(x+e)%10+(x+1)%10) (mode : v=8 ∨ v=17) :
    (v=8 ∧ x=13 ∧ e=1) ∨ (v=17 ∧ x=18 ∧ e=0) := by
  obtain ⟨lo,hi⟩ := decimal_band (x+e) 1 low
  clear low
  have lower : 10≤x := by
    by_cases small : x<10
    · have x9 : x=9 := by omega
      have e1 : e=1 := by omega
      have v0 : v=0 := by simpa only [x9,e1] using step
      rcases mode with eight | seventeen <;> omega
    · omega
  have rem1 : (x+e)%10+10=x+e := second_remainder (x+e) lo hi
  have rem2 : (x+1)%10+10=x+1 := second_remainder (x+1) (by omega) (by omega)
  rcases mode with eight | seventeen
  · exact Or.inl ⟨eight,by omega,by omega⟩
  · exact Or.inr ⟨seventeen,by omega,by omega⟩

private theorem predecessor_residue_four (a : Nat) (ha : a≤18)
    (eq : 13=9+a%10) : a=4 ∨ a=14 := by
  by_cases small : a<10
  · rw [Nat.mod_eq_of_lt small] at eq
    exact Or.inl (by omega)
  · have rem : a%10+10=a := second_remainder a (by omega) (by omega)
    exact Or.inr (by omega)

private theorem predecessor_residue_nine (a : Nat) (ha : a≤18)
    (eq : 18=9+a%10) : a=9 := by
  by_cases small : a<10
  · rw [Nat.mod_eq_of_lt small] at eq
    omega
  · have rem : a%10+10=a := second_remainder a (by omega) (by omega)
    omega

def SharedMiddlePorts (A L H : Nat → Nat → Nat) : Prop :=
  A 11 10=10 ∧ L 11 10=1 ∧ H 11 10=1 ∧
  A 12 10=1 ∧ H 12 10=0 ∧ L 13 9=1 ∧ H 13 9=0 ∧ L 14 9=1

def CoreEleventhModes (A L : Nat → Nat → Nat) : Prop :=
  (L 12 10=0 ∧ A 11 11=13 ∧ L 11 11=1 ∧ A 12 11=8) ∨
  (L 12 10=1 ∧ A 11 11=18 ∧ L 11 11=0 ∧ A 12 11=17)

structure LaterEleventhProfile (A L : Nat → Nat → Nat) : Prop where
  thirteenth_tenth : A 13 10=9
  thirteenth_tenth_low : L 13 10=1
  fourteenth_tenth : A 14 10=9
  fourteenth_tenth_low : L 14 10=1
  modes : CoreEleventhModes A L

/-- A reusable continuation from explicit same-array middle ports.
The two modes are necessary; neither is claimed realizable. -/
theorem shared_eleventh_modes_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (middle : SharedMiddlePorts A L H) : LaterEleventhProfile A L := by
  rcases middle with ⟨_a1110,l1110,h1110,a1210,h1210,l139,h139,l149⟩
  have even1210 : A 13 10=(A 12 10+L 12 10)%10+(A 12 11+H 12 10)%10 :=
    r.even 12 (by decide) (by decide) 10 (by decide) (by decide)
  have a1310_bound : A 13 10≤11 :=
    even_one_bound (L 12 10) (A 12 11) (A 13 10)
      (r.bounds 12 (by decide) 10).2.1
      (by simpa only [a1210,h1210,Nat.add_zero] using even1210)
  have low139 : L 13 9=(A 13 10+L 13 10)/10 :=
    r.low 13 (by decide) 9 (by decide) (by decide)
  have low149 : L 14 9=(A 14 10+L 14 10)/10 :=
    r.low 14 (by decide) 9 (by decide) (by decide)
  have odd1310 : A 14 10=(A 13 10+L 13 10)%10+(A 13 10+H 13 9)%10 :=
    r.odd 13 (by decide) (by decide) 10 (by decide) (by decide)
  obtain ⟨a1310,l1310,a1410,l1410⟩ :=
    two_low_ones_small (A 13 10) (L 13 10) (A 14 10) (L 14 10)
      a1310_bound (r.bounds 13 (by decide) 10).2.1
      (r.bounds 14 (by decide) 10).2.1
      (by simpa only [l139] using low139)
      (by simpa only [l149] using low149)
      (by simpa only [h139,Nat.add_zero] using odd1310)
  have low1210 : L 12 10=(A 12 11+L 12 11)/10 := extra.low10 12 (by decide)
  have twelve : (L 12 10=0 ∧ A 12 11=8) ∨ (L 12 10=1 ∧ A 12 11=17) :=
    twelve_modes (L 12 10) (A 12 11) (L 12 11)
      (r.bounds 12 (by decide) 10).2.1 (r.bounds 12 (by decide) 11).1
      (r.bounds 12 (by decide) 11).2.1 low1210
      (by simpa only [a1310,a1210,h1210,Nat.add_zero] using even1210)
  have possible : A 12 11=8 ∨ A 12 11=17 := by
    rcases twelve with h | h
    · exact Or.inl h.2
    · exact Or.inr h.2
  have low1110 : L 11 10=(A 11 11+L 11 11)/10 := extra.low10 11 (by decide)
  have odd1111 : A 12 11=(A 11 11+L 11 11)%10+(A 11 11+H 11 10)%10 :=
    extra.odd11 11 (by decide) (by decide)
  have preceding := preceding_mode (A 11 11) (L 11 11) (A 12 11)
    (r.bounds 11 (by decide) 11).1 (r.bounds 11 (by decide) 11).2.1
    (by simpa only [l1110] using low1110)
    (by simpa only [h1110] using odd1111) possible
  have modes : CoreEleventhModes A L := by
    rcases twelve with ⟨k0,v8⟩ | ⟨k1,v17⟩
    · rcases preceding with ⟨_v8,x13,e1⟩ | ⟨v17,_x18,_e0⟩
      · exact Or.inl ⟨k0,x13,e1,v8⟩
      · have impossible : (8 : Nat)=17 := v8.symm.trans v17
        cases impossible
    · rcases preceding with ⟨v8,_x13,_e1⟩ | ⟨_v17,x18,e0⟩
      · have impossible : (17 : Nat)=8 := v17.symm.trans v8
        cases impossible
      · exact Or.inr ⟨k1,x18,e0,v17⟩
  exact ⟨a1310,l1310,a1410,l1410,modes⟩

def EleventhModes (A L : Nat → Nat → Nat) : Prop :=
  (L 12 10=0 ∧ A 11 11=13 ∧ L 11 11=1 ∧ A 12 11=8 ∧
    (A 10 12=4 ∨ A 10 12=14)) ∨
  (L 12 10=1 ∧ A 11 11=18 ∧ L 11 11=0 ∧ A 12 11=17 ∧ A 10 12=9)

structure ZeroPairProfile (A L H : Nat → Nat → Nat) : Prop where
  eighth_eleventh : A 8 11=9
  eighth_eleventh_low : L 8 11=1
  ninth_eleventh : A 9 11=9
  ninth_eleventh_low : L 9 11=1
  tenth_eleventh : A 10 11=9
  tenth_eleventh_low : L 10 11=0
  tenth_tenth_low : L 10 10=0
  eleventh_ninth : A 11 9=1
  eleventh_ninth_low : L 11 9=1
  eleventh_tenth : A 11 10=10
  eleventh_tenth_low : L 11 10=1
  twelfth_ninth : A 12 9=3
  twelfth_ninth_low : L 12 9=0
  twelfth_tenth : A 12 10=1
  thirteenth_eighth : A 13 8=4
  thirteenth_ninth : A 13 9=4
  thirteenth_ninth_low : L 13 9=1
  thirteenth_tenth : A 13 10=9
  thirteenth_tenth_low : L 13 10=1
  fourteenth_ninth : A 14 9=9
  fourteenth_ninth_low : L 14 9=1
  fourteenth_tenth : A 14 10=9
  fourteenth_tenth_low : L 14 10=1
  fifteenth_eighth : A 15 8=9
  eleventh_tenth_high : H 11 10=1
  twelfth_tenth_high : H 12 10=0
  thirteenth_tenth_high : H 13 10=0
  fourteenth_tenth_high : H 14 10=0
  modes : EleventhModes A L

/-- The selected C0 pair forces further actual ports and two later modes.
The full shifted left profile and extra depth-eleven boundary are explicit. -/
theorem c0_zero_pair_eleventh_profile_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (c0 : Query22TenthRightCarryZeroBoundary.RightCarryZeroProfile A L H)
    (restriction : Query22RightCarryZeroSeamRestriction.Profile A L H)
    (left : Query22LeftBoundaryRigidity.Profile
      (fun i d => A (i+12) d)
      (fun i d => L (i+12) d)
      (fun i d => H (i+12) d))
    (azero : A 9 10=0) (fone : L 9 10=1) : ZeroPairProfile A L H := by
  have ten_mod_zero : (9+1)%10=0 := by decide
  have long := Query22TenthRightCarryZeroBoundary.right_carry_zero_with_low_ten
    c0 (r.bounds 8 (by decide) 11).2.1 (extra.low10 8 (by decide))
  have a811 : A 8 11=9 := by simpa only [azero,Nat.zero_add] using long
  rcases c0 with
    ⟨_Bone,_bone,eone,_a810,h810,_a99,_a109,_h99,h109,h910,
      _small,wform,_residue,_lifts⟩
  have a1010 : A 10 10=1 := by
    simpa only [azero,fone,Nat.mul_zero,Nat.zero_add] using wform
  rcases restriction with ⟨h118,twelve,eleven,linear,_pairs⟩
  obtain ⟨a119,_l109⟩ := one_linear (A 11 9) (L 10 9)
    (by simpa only [a1010] using linear)
  obtain ⟨l119,a129⟩ := row_eleven_one eleven a119
  obtain ⟨_l128,a138⟩ := row_twelve_three twelve a129
  obtain ⟨a148,l148,h148,later15⟩ := shifted_later_anchors left

  have low810 : L 8 10=(A 8 11+L 8 11)/10 := extra.low10 8 (by decide)
  have l811 : L 8 11=1 := nine_low_one (L 8 11)
    (r.bounds 8 (by decide) 11).2.1
    (by simpa only [eone,a811] using low810)
  have high811 : H 8 11=(A 8 11+H 8 10)/10 := extra.high11 8 (by decide)
  have h811 : H 8 11=1 := by simpa only [a811,h810] using high811
  have even811 : A 9 11=(A 8 11+L 8 11)%10+(A 8 12+H 8 11)%10 :=
    extra.even11 8 (by decide) (by decide)
  have a911_bound : A 9 11≤9 := remainder_bound (A 8 12) 1 (A 9 11)
    (by simpa only [a811,l811,h811,ten_mod_zero,Nat.zero_add] using even811)
  have low910 : L 9 10=(A 9 11+L 9 11)/10 := extra.low10 9 (by decide)
  obtain ⟨a911,l911⟩ := low_one_below_nine (A 9 11) (L 9 11)
    a911_bound (r.bounds 9 (by decide) 11).2.1
    (by simpa only [fone] using low910)
  have odd911 : A 10 11=(A 9 11+L 9 11)%10+(A 9 11+H 9 10)%10 :=
    extra.odd11 9 (by decide) (by decide)
  have a1011 : A 10 11=9 := by simpa only [a911,l911,h910] using odd911
  have high1010 : H 10 10=(A 10 10+H 10 9)/10 :=
    r.high 10 (by decide) 10 (by decide) (by decide)
  have h1010 : H 10 10=0 := by simpa only [a1010,h109] using high1010
  have even1010 : A 11 10=(A 10 10+L 10 10)%10+(A 10 11+H 10 10)%10 :=
    r.even 10 (by decide) (by decide) 10 (by decide) (by decide)
  have a1110_form : A 11 10=10+L 10 10 :=
    even_one_nine (L 10 10) (A 11 10) (r.bounds 10 (by decide) 10).2.1
      (by simpa only [a1010,a1011,h1010] using even1010)
  have high119 : H 11 9=(A 11 9+H 11 8)/10 :=
    r.high 11 (by decide) 9 (by decide) (by decide)
  have h119 : H 11 9=0 := by simpa only [a119,h118] using high119
  have odd1110 : A 12 10=(A 11 10+L 11 10)%10+(A 11 10+H 11 9)%10 :=
    r.odd 11 (by decide) (by decide) 10 (by decide) (by decide)
  have a1210_form : A 12 10=2*L 10 10+L 11 10 :=
    odd_ten_bit (L 10 10) (L 11 10) (A 11 10) (A 12 10)
      (r.bounds 10 (by decide) 10).2.1 (r.bounds 11 (by decide) 10).2.1
      a1110_form (by simpa only [h119,Nat.add_zero] using odd1110)
  have a1210_bound : A 12 10≤3 :=
    two_bit_bound (L 10 10) (L 11 10) (A 12 10)
      (r.bounds 10 (by decide) 10).2.1 (r.bounds 11 (by decide) 10).2.1
      a1210_form
  have low129 : L 12 9=(A 12 10+L 12 10)/10 :=
    r.low 12 (by decide) 9 (by decide) (by decide)
  have l129 : L 12 9=0 := small_high (A 12 10) (L 12 10) (L 12 9)
    (Nat.le_trans a1210_bound (by decide : 3≤8)) (r.bounds 12 (by decide) 10).2.1 low129
  have high129 : H 12 9=(A 12 9+H 12 8)/10 :=
    r.high 12 (by decide) 9 (by decide) (by decide)
  have h129 : H 12 9=0 := small_high 3 (H 12 8) (H 12 9) (by decide)
    (r.bounds 12 (by decide) 8).2.2 (by simpa only [a129] using high129)
  have even129 : A 13 9=(A 12 9+L 12 9)%10+(A 12 10+H 12 9)%10 :=
    r.even 12 (by decide) (by decide) 9 (by decide) (by decide)
  have a139_form : A 13 9=3+2*L 10 10+L 11 10 :=
    even_three_bits (L 10 10) (L 11 10) (A 12 10) (A 13 9)
      (r.bounds 10 (by decide) 10).2.1 (r.bounds 11 (by decide) 10).2.1
      a1210_form (by simpa only [a129,l129,h129,Nat.add_zero] using even129)
  have a139_bound : A 13 9≤6 :=
    three_bits_bound (L 10 10) (L 11 10) (A 13 9)
      (r.bounds 10 (by decide) 10).2.1 (r.bounds 11 (by decide) 10).2.1 a139_form
  have high138 : H 13 8=(A 13 8+H 13 7)/10 :=
    r.high 13 (by decide) 8 (by decide) (by decide)
  have h138 : H 13 8=0 := small_high 4 (H 13 7) (H 13 8) (by decide)
    (r.bounds 13 (by decide) 7).2.2 (by simpa only [a138] using high138)
  have high139 : H 13 9=(A 13 9+H 13 8)/10 :=
    r.high 13 (by decide) 9 (by decide) (by decide)
  have h139 : H 13 9=0 := small_high (A 13 9) (H 13 8) (H 13 9)
    (Nat.le_trans a139_bound (by decide : 6≤8)) (r.bounds 13 (by decide) 8).2.2 high139
  have odd139 : A 14 9=(A 13 9+L 13 9)%10+(A 13 9+H 13 8)%10 :=
    r.odd 13 (by decide) (by decide) 9 (by decide) (by decide)
  have a149_form : A 14 9=6+4*L 10 10+2*L 11 10+L 13 9 :=
    odd_three_bits (L 10 10) (L 11 10) (L 13 9) (A 13 9) (A 14 9)
      (r.bounds 10 (by decide) 10).2.1 (r.bounds 11 (by decide) 10).2.1
      (r.bounds 13 (by decide) 9).2.1 a139_form
      (by simpa only [h138,Nat.add_zero] using odd139)
  have low148 : L 14 8=(A 14 9+L 14 9)/10 :=
    r.low 14 (by decide) 8 (by decide) (by decide)
  have even148 : A 15 8=(A 14 8+L 14 8)%10+(A 14 9+H 14 8)%10 :=
    r.even 14 (by decide) (by decide) 8 (by decide) (by decide)
  obtain ⟨l1010,l1110,l139,a149,l149,a158⟩ :=
    shifted_tail_forces (L 10 10) (L 11 10) (L 13 9) (L 14 9) (A 14 9) (A 15 8)
      (r.bounds 10 (by decide) 10).2.1 (r.bounds 11 (by decide) 10).2.1
      (r.bounds 13 (by decide) 9).2.1 (r.bounds 14 (by decide) 9).2.1
      a149_form (by simpa only [l148] using low148)
      (by simpa only [a148,l148,h148,ten_mod_zero,Nat.add_zero,Nat.zero_add] using even148)
      later15
  have low1010 : L 10 10=(A 10 11+L 10 11)/10 := extra.low10 10 (by decide)
  have l1011 : L 10 11=0 := nine_low_zero (L 10 11)
    (r.bounds 10 (by decide) 11).2.1
    (by simpa only [l1010,a1011] using low1010)
  have a1110 : A 11 10=10 := by simpa only [l1010,Nat.add_zero] using a1110_form
  have a1210 : A 12 10=1 := by
    simpa only [l1010,l1110,Nat.mul_zero,Nat.zero_add] using a1210_form
  have a139 : A 13 9=4 := by simpa only [l1010,l1110] using a139_form
  have high1110 : H 11 10=(A 11 10+H 11 9)/10 :=
    r.high 11 (by decide) 10 (by decide) (by decide)
  have h1110 : H 11 10=1 := by simpa only [a1110,h119] using high1110
  have high1210 : H 12 10=(A 12 10+H 12 9)/10 :=
    r.high 12 (by decide) 10 (by decide) (by decide)
  have h1210 : H 12 10=0 := by simpa only [a1210,h129] using high1210
  have middle : SharedMiddlePorts A L H :=
    ⟨a1110,l1110,h1110,a1210,h1210,l139,h139,l149⟩
  have later := shared_eleventh_modes_core r extra middle
  have high1310 : H 13 10=(A 13 10+H 13 9)/10 :=
    r.high 13 (by decide) 10 (by decide) (by decide)
  have h1310 : H 13 10=0 := by
    simpa only [later.thirteenth_tenth,h139] using high1310
  have high149 : H 14 9=(A 14 9+H 14 8)/10 :=
    r.high 14 (by decide) 9 (by decide) (by decide)
  have h149 : H 14 9=0 := by simpa only [a149,h148] using high149
  have high1410 : H 14 10=(A 14 10+H 14 9)/10 :=
    r.high 14 (by decide) 10 (by decide) (by decide)
  have h1410 : H 14 10=0 := by
    simpa only [later.fourteenth_tenth,h149] using high1410
  have high1011 : H 10 11=(A 10 11+H 10 10)/10 := extra.high11 10 (by decide)
  have h1011 : H 10 11=0 := by simpa only [a1011,h1010] using high1011
  have even1011 : A 11 11=(A 10 11+L 10 11)%10+(A 10 12+H 10 11)%10 :=
    extra.even11 10 (by decide) (by decide)
  have edge : A 11 11=9+(A 10 12)%10 := by
    simpa only [a1011,l1011,h1011,Nat.add_zero] using even1011
  have modes : EleventhModes A L := by
    rcases later.modes with ⟨k0,x13,e1,v8⟩ | ⟨k1,x18,e0,v17⟩
    · exact Or.inl ⟨k0,x13,e1,v8,
        predecessor_residue_four (A 10 12) (r.bounds 10 (by decide) 12).1
          (by simpa only [x13] using edge)⟩
    · exact Or.inr ⟨k1,x18,e0,v17,
        predecessor_residue_nine (A 10 12) (r.bounds 10 (by decide) 12).1
          (by simpa only [x18] using edge)⟩
  exact ⟨a811,l811,a911,l911,a1011,l1011,l1010,a119,l119,a1110,l1110,
    a129,l129,a1210,a138,a139,l139,later.thirteenth_tenth,later.thirteenth_tenth_low,
    a149,l149,later.fourteenth_tenth,later.fourteenth_tenth_low,a158,
    h1110,h1210,h1310,h1410,modes⟩

/-- The actual overlapping observations provide both profiles on the same arrays.
The selected pair already implies the C0 low carry by the existing low9 law. -/
theorem observed_c0_zero_pair_eleventh_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (values : Values A) (inlets : Inlets L)
    (azero : A 9 10=0) (fone : L 9 10=1)
    (extra : Query22ShiftedTenthBoundary.Boundary A L H) :
    ZeroPairProfile A L H := by
  have low99 : L 9 9=(A 9 10+L 9 10)/10 :=
    r.low 9 (by decide) 9 (by decide) (by decide)
  have zero : L 9 9=0 := by simpa only [azero,fone] using low99
  have c0 := Query22TenthRightCarryZeroBoundary.observed_right_carry_zero_boundary
    r values inlets zero
  have restriction :=
    Query22RightCarryZeroSeamRestriction.observed_right_carry_zero_seam_restriction
      r values inlets zero
  have left := Query22LeftBoundaryRigidity.left_boundary_profile
    (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d)
    r.base.shifted.base values.2 inlets.2
  exact c0_zero_pair_eleventh_profile_core r extra c0 restriction left azero fone

#print axioms UniformSixRelaxationProbe.Query22C0ZeroPairEleventhProfile.shared_eleventh_modes_core
#print axioms UniformSixRelaxationProbe.Query22C0ZeroPairEleventhProfile.c0_zero_pair_eleventh_profile_core
#print axioms UniformSixRelaxationProbe.Query22C0ZeroPairEleventhProfile.observed_c0_zero_pair_eleventh_profile
#print axioms UniformSixRelaxationProbe.Query22C0ZeroPairEleventhProfile.two_low_ones_small
end UniformSixRelaxationProbe.Query22C0ZeroPairEleventhProfile
