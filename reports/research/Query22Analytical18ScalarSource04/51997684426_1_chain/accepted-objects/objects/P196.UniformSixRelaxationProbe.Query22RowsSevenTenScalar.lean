import P196.UniformSixRelaxationProbe.EvenSeventeenTwelveLowOneTurn

set_option autoImplicit false

namespace UniformSixRelaxationProbe.Query22RowsSevenTenScalar

/-!
Source-only necessary consequences. Low equations stop at depth 8.
The surrounding accepted profiles supply the lower-depth coefficients and
H(7,7)=1, H(8,7)=0, H(9,6)=1, A(10,6)=2, H(10,6)=0.
No realization, extension, periodicity, or converse-existence assertion.
-/

private theorem decimal_band (n q : Nat) (eq : q=n/10) :
    10*q≤n ∧ n≤10*q+9 := by
  have split := Nat.mod_add_div n 10
  rw [← eq] at split
  have remainder : n%10<10 := Nat.mod_lt n (by decide)
  constructor <;> omega

private theorem decimal_quotient_one (n : Nat)
    (lower : 10≤n) (upper : n≤19) : n/10=1 := by
  omega

private theorem decimal_remainder_one (n : Nat)
    (lower : 10≤n) (upper : n≤19) : n%10+10=n := by
  have split := Nat.mod_add_div n 10
  rw [decimal_quotient_one n lower upper] at split
  simpa only [Nat.mul_one] using split

private theorem nine_bit_quotient (t : Nat) (bit : t≤1) :
    (9+t)/10=t := by
  omega

private theorem bounded_ninth_carry
    (k f v z r w : Nat)
    (bound : k≤17) (bitf : f≤1) (bitr : r≤1)
    (low : v=(k+f)/10)
    (step : z=v+(k+1)%10)
    (out : w=(z+r)/10) :
    w≤1 ∧ (w=1 ↔ r=1 ∧ (k=8 ∨ k=17)) := by
  by_cases small : k≤8
  · have sumSmall : k+f<10 := by
      clear low step out
      omega
    have nextSmall : k+1<10 := by
      clear low step out
      omega
    have vzero : v=0 := low.trans (Nat.div_eq_of_lt sumSmall)
    have zform : z=k+1 := by
      simpa only [vzero,Nat.zero_add,Nat.mod_eq_of_lt nextSmall] using step
    obtain ⟨lower,upper⟩ := decimal_band (z+r) w out
    clear low step out
    constructor
    · omega
    · constructor
      · intro one
        omega
      · intro selected
        omega
  · by_cases nine : k=9
    · have vform : v=f := by
        simpa only [nine,nine_bit_quotient f bitf] using low
      have zform : z=f := by
        simpa only [vform,nine,Nat.add_zero] using step
      have sumSmall : z+r<10 := by
        clear low step out
        omega
      have wzero : w=0 := out.trans (Nat.div_eq_of_lt sumSmall)
      clear low step out
      constructor
      · omega
      · constructor
        · intro one
          omega
        · intro selected
          omega
    · have large : 10≤k := by
        clear low step out
        omega
      have sumLower : 10≤k+f := by
        clear low step out
        omega
      have sumUpper : k+f≤19 := by
        clear low step out
        omega
      have vone : v=1 := low.trans
        (decimal_quotient_one (k+f) sumLower sumUpper)
      have nextLower : 10≤k+1 := by
        clear low step out
        omega
      have nextUpper : k+1≤19 := by
        clear low step out
        omega
      have rem : (k+1)%10+10=k+1 :=
        decimal_remainder_one (k+1) nextLower nextUpper
      have zform : z+8=k := by
        clear low out
        omega
      obtain ⟨lower,upper⟩ := decimal_band (z+r) w out
      clear low step out rem
      constructor
      · omega
      · constructor
        · intro one
          omega
        · intro selected
          omega

/-- c=A(7,8), u=L(7,8), b=A(8,8), v=L(8,8),
x=A(9,7), r=L(9,7). -/
theorem eighth_split
    (c u b v x r : Nat)
    (hu : u ≤ 1) (hv : v ≤ 1) (hr : r ≤ 1)
    (hcu : c + u ≤ 9)
    (hb : b = (c + u) % 10 + (c + 1) % 10)
    (hvlow : (b + v) / 10 = 1)
    (hx : x = b % 10)
    (hrlow : (x + r) / 10 = 0) :
    ((c = 4 ∨ c = 9) ∧ u = 0 ∧ b = 9 ∧ v = 1 ∧ x = 9 ∧ r = 0) ∨
    (4 ≤ c ∧ c ≤ 8 ∧ 9 ≤ 2 * c + u ∧
      b = 2 * c + u + 1 ∧ x + 9 = 2 * c + u ∧ x ≤ 8) := by
  by_cases hc9 : c = 9
  · left
    omega
  · by_cases hb9 : b = 9
    · left
      omega
    · right
      omega

/-- c=9; h97=H(9,7), a=A(10,7), t=L(10,7),
s=L(10,6), next=A(11,6). -/
theorem c9_carry_chain
    (u b v x r h97 a t s next : Nat)
    (_hu : u ≤ 1) (hv : v ≤ 1) (hr : r ≤ 1) (ht : t ≤ 1)
    (hcu : 9 + u ≤ 9)
    (hb : b = (9 + u) % 10 + (9 + 1) % 10)
    (hvlow : (b + v) / 10 = 1)
    (hx : x = b % 10)
    (hrlow : (x + r) / 10 = 0)
    (hh97 : h97 = (x + 1) / 10)
    (ha : a = (x + r) % 10 + (x + 1) % 10)
    (hs : s = (a + t) / 10)
    (hnext : next = (2 + s) % 10 + a % 10) :
    u = 0 ∧ b = 9 ∧ v = 1 ∧ x = 9 ∧ r = 0 ∧
    h97 = 1 ∧ a = 9 ∧ s = t ∧ next = 11 + t := by
  have uzero : u=0 := by
    clear _hu hv hr ht hb hvlow hx hrlow hh97 ha hs hnext
    omega
  have bnine : b=9 := by
    simpa only [uzero] using hb
  have vone : v=1 := by
    simpa only [bnine,nine_bit_quotient v hv] using hvlow
  have xnine : x=9 := by
    simpa only [bnine] using hx
  have rzero : r=0 := by
    simpa only [xnine,nine_bit_quotient r hr] using hrlow
  have highone : h97=1 := by
    simpa only [xnine] using hh97
  have anine : a=9 := by
    simpa only [xnine,rzero] using ha
  have st : s=t := by
    simpa only [anine,nine_bit_quotient t ht] using hs
  have small : 2+t<10 := by
    clear hcu hb hvlow hx hrlow hh97 ha hs hnext
    omega
  have nextlinear : next=2+t+9 := by
    simpa only [st,anine,Nat.mod_eq_of_lt small] using hnext
  clear hcu hb hvlow hx hrlow hh97 ha hs hnext
  exact ⟨uzero,bnine,vone,xnine,rzero,highone,anine,st,by omega⟩

/-- After b=9: k=A(8,9), f=L(8,9), z=A(9,8), r=L(9,8),
a=A(10,8), h=L(10,8), t=L(10,7). hvlow has depth 8. -/
theorem exceptional_ninth_tail
    (k f z r a h t : Nat)
    (hk : k ≤ 18) (hf : f ≤ 1) (hr : r ≤ 1) (hh : h ≤ 1)
    (hvlow : (k + f) / 10 = 1)
    (hz : z = k % 10)
    (hzlow : (z + r) / 10 = 0)
    (ha : a = (z + r) % 10 + (z + 1) % 10)
    (ht : t = (a + h) / 10) :
    (k = 9 ∧ f = 1 ∧ z = 9 ∧ r = 0 ∧ a = 9 ∧ t = h) ∨
    (10 ≤ k ∧ k ≤ 18 ∧ z + 10 = k ∧ a = 2 * z + r + 1 ∧
      (k ≤ 13 → t = 0) ∧
      (15 ≤ k → t = 1) ∧
      (k = 14 → (t = 0 ↔ r = 0 ∧ h = 0)) ∧
      (k = 14 → (t = 1 ↔ r = 1 ∨ h = 1))) := by
  by_cases hk9 : k = 9
  · left
    omega
  · right
    refine ⟨by omega, hk, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · intro hk13
      omega
    · intro hk15
      omega
    · intro hk14
      constructor
      · intro ht0
        omega
      · intro hrh
        omega
    · intro hk14
      constructor
      · intro ht1
        omega
      · intro hrh
        omega

/-- Ordinary branch: x=A(9,7), r=L(9,7), a=A(10,7),
t=L(10,7), s=L(10,6), next=A(11,6). Actual r/t bits remain. -/
theorem ordinary_terminal_thresholds
    (x r a t s next : Nat)
    (hx : x ≤ 8) (hr : r ≤ 1) (ht : t ≤ 1)
    (ha : a = (x + r) % 10 + (x + 1) % 10)
    (hs : s = (a + t) / 10)
    (hnext : next = (2 + s) % 10 + a % 10) :
    a = 2 * x + r + 1 ∧ s ≤ 1 ∧
    (x ≤ 3 → s = 0 ∧ next = 2 * x + r + 3) ∧
    (x = 4 → r = 0 → a = 9 ∧ s = t ∧ next = 11 + t) ∧
    (x = 4 → r = 1 → a = 10 ∧ s = 1 ∧ next = 3) ∧
    (5 ≤ x → s = 1 ∧ next + 6 = 2 * x + r) := by
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro hx3
    omega
  · intro hx4 hr0
    omega
  · intro hx4 hr1
    omega
  · intro hx5
    omega

/-- q=A(6,9)=9, mu=L(6,9)=0, H(6,9)=1, u=L(7,8)=0.
n=A(6,10), d=A(7,9), e=L(7,9). No constraint on L(6,10). -/
theorem q9_mu0_u0_ninth
    (n d e : Nat)
    (hn : n ≤ 18) (he : e ≤ 1)
    (hd : d = (9 + 0) % 10 + (n + 1) % 10)
    (hu : (d + e) / 10 = 0) :
    n = 9 ∧ d = 9 ∧ e = 0 := by
  omega

/-- q=9, mu=1, H(6,9)=1, u=1. Both n=8 and n=18 remain.
There is no low law at depth 9. -/
theorem q9_mu1_u1_ninth
    (n d e : Nat)
    (hn : n ≤ 18) (he : e ≤ 1)
    (hd : d = (9 + 1) % 10 + (n + 1) % 10)
    (hu : (d + e) / 10 = 1) :
    (n = 8 ∨ n = 18) ∧ d = 9 ∧ e = 1 := by
  omega

/-- q=9, mu=0, c=4, u=0 after q9_mu0_u0_ninth.
r=L(9,8), h=L(10,8), k=A(8,9), z=A(9,8), high=H(9,8),
a=A(10,8), t=L(10,7), s=L(10,6), next=A(11,6), next7=A(11,7). -/
theorem q9_c4_u0_tail
    (r h k z high a t s next next7 : Nat)
    (hr : r ≤ 1) (hh : h ≤ 1)
    (hk : k = (9 + 0) % 10 + (9 + 0) % 10)
    (hz : z = (9 + 1) % 10 + k % 10)
    (hhigh : high = (z + 1) / 10)
    (ha : a = (z + r) % 10 + (z + 1) % 10)
    (ht : t = (a + h) / 10)
    (hs : s = (9 + t) / 10)
    (hnext : next = (2 + s) % 10 + 9 % 10)
    (hnext7 : next7 = (9 + t) % 10 + a % 10) :
    k = 18 ∧ z = 8 ∧ high = 0 ∧ a = 17 + r ∧
    t = 1 ∧ s = 1 ∧ next = 12 ∧ next7 = 7 + r := by
  omega

/-- q=9, mu=1, c=5, u=1 after q9_mu1_u1_ninth.
f=L(8,9), r=L(9,8), h=L(10,8).
k=A(8,9), b=A(8,8), v=L(8,8), h88=H(8,8),
x=A(9,7), z=A(9,8), r7=L(9,7), h97=H(9,7),
a7=A(10,7), a8=A(10,8), t=L(10,7), s=L(10,6), next=A(11,6). -/
theorem q9_c5_u1_tail
    (f r h k b v h88 x z r7 h97 a7 a8 t s next : Nat)
    (hf : f ≤ 1) (hr : r ≤ 1) (hh : h ≤ 1)
    (hk : k = (9 + 1) % 10 + (9 + 0) % 10)
    (hb : b = (5 + 1) % 10 + (5 + 1) % 10)
    (hv : v = (k + f) / 10)
    (hh88 : h88 = b / 10)
    (hx : x = b % 10)
    (hz : z = (b + v) % 10 + (k + h88) % 10)
    (hr7 : r7 = (z + r) / 10)
    (hh97 : h97 = (x + 1) / 10)
    (ha7 : a7 = (x + r7) % 10 + (x + 1) % 10)
    (ha8 : a8 = (z + r) % 10 + (z + h97) % 10)
    (ht : t = (a8 + h) / 10)
    (hs : s = (a7 + t) / 10)
    (hnext : next = (2 + s) % 10 + a7 % 10) :
    k = 9 ∧ b = 12 ∧ v = f ∧ h88 = 1 ∧ x = 2 ∧
    z = 2 + f ∧ r7 = 0 ∧ h97 = 0 ∧ a7 = 5 ∧
    a8 = 4 + 2 * f + r ∧ t = 0 ∧ s = 0 ∧ next = 7 := by
  omega

/-- Complementary q=9, mu=0, c=4, u=1.
d=A(7,9), e=L(7,9), f=L(8,9), k=A(8,9), v=L(8,8),
z=A(9,8), r=L(9,8), w=L(9,7).
ordinary_terminal_thresholds at x=0 gives A(11,6)=3+w. -/
theorem q9_c4_u1_ninth_carry
    (d e f k v z r w : Nat)
    (hdlo : 9 ≤ d) (hdhi : d ≤ 18)
    (he : e ≤ 1) (hf : f ≤ 1) (hr : r ≤ 1)
    (hu : (d + e) / 10 = 1)
    (hk : k = (d + e) % 10 + d % 10)
    (hv : v = (k + f) / 10)
    (hz : z = v + (k + 1) % 10)
    (hw : w = (z + r) / 10) :
    w ≤ 1 ∧
    (w = 1 ↔ r = 1 ∧ ((d = 14 ∧ e = 0) ∨ (d = 18 ∧ e = 1))) := by
  by_cases nine : d=9
  · have eone : e=1 := by
      simpa only [nine,nine_bit_quotient e he] using hu
    have knine : k=9 := by
      simpa only [nine,eone] using hk
    have kbound : k≤17 := by
      simpa only [knine] using (show (9:Nat)≤17 by decide)
    have carry := bounded_ninth_carry k f v z r w kbound hf hr hv hz hw
    clear hu hk hv hz hw
    refine ⟨carry.1,?_⟩
    constructor
    · intro one
      rcases (carry.2.mp one) with ⟨_rone,eight | seventeen⟩ <;> omega
    · intro selected
      rcases selected with ⟨_rone,left | right⟩ <;> omega
  · have large : 10≤d := by
      clear hu hk hv hz hw
      omega
    have sumLower : 10≤d+e := by
      clear hu hk hv hz hw
      omega
    have sumUpper : d+e≤19 := by
      clear hu hk hv hz hw
      omega
    have drem : d%10+10=d :=
      decimal_remainder_one d large (Nat.le_trans hdhi (by decide))
    have sumrem : (d+e)%10+10=d+e :=
      decimal_remainder_one (d+e) sumLower sumUpper
    have linear : k+20=2*d+e := by
      clear hu hv hz hw
      omega
    have kbound : k≤17 := by
      clear hu hk hv hz hw drem sumrem
      omega
    have carry := bounded_ninth_carry k f v z r w kbound hf hr hv hz hw
    clear hu hk hv hz hw drem sumrem
    refine ⟨carry.1,?_⟩
    constructor
    · intro one
      rcases (carry.2.mp one) with ⟨rone,eight | seventeen⟩
      · exact ⟨rone,Or.inl ⟨by omega,by omega⟩⟩
      · exact ⟨rone,Or.inr ⟨by omega,by omega⟩⟩
    · intro selected
      rcases selected with ⟨rone,left | right⟩
      · apply carry.2.mpr
        exact ⟨rone,Or.inl (by omega)⟩
      · apply carry.2.mpr
        exact ⟨rone,Or.inr (by omega)⟩

/-- c=9: d=A(7,9), e=L(7,9), k=A(8,9), f=L(8,9).
The quotient equation is low(8,8). -/
theorem c9_ninth_range
    (d e k f : Nat)
    (he : e ≤ 1) (hf : f ≤ 1)
    (hde : d + e ≤ 9)
    (hk : k = (d + e) % 10 + (d + 1) % 10)
    (hflo : (k + f) / 10 = 1) :
    4 ≤ d ∧ d ≤ 9 ∧
    ((d = 9 ∧ e = 0 ∧ k = 9 ∧ f = 1) ∨
      (d ≤ 8 ∧ k = 2 * d + e + 1 ∧ (d = 4 → 1 ≤ e + f))) := by
  refine ⟨by omega, by omega, ?_⟩
  by_cases hd9 : d = 9
  · left
    omega
  · right
    refine ⟨by omega, by omega, ?_⟩
    intro hd4
    omega

/-- Conditional on a separately supplied cross-lap seam. The unforced
L(8,8) and L(10,7) bits remain free; no low9 law or converse is asserted. -/
theorem seam_four_branches
    (c u b v x r a t s next p : Nat)
    (hu : u ≤ 1) (hv : v ≤ 1) (hr : r ≤ 1) (ht : t ≤ 1) (hp : p ≤ 1)
    (hcu : c + u ≤ 9)
    (hb : b = (c + u) % 10 + (c + 1) % 10)
    (hvlow : (b + v) / 10 = 1)
    (hx : x = b % 10) (hrlow : (x + r) / 10 = 0)
    (ha : a = (x + r) % 10 + (x + 1) % 10)
    (hs : s = (a + t) / 10)
    (hnext : next = (2 + s) % 10 + a % 10)
    (hseam : next = 6 + 2 * p) :
    (c = 5 ∧ u = 0 ∧ x = 1 ∧ r = 1 ∧ p = 0) ∨
    (c = 5 ∧ u = 1 ∧ x = 2 ∧ r = 1 ∧ p = 1) ∨
    (c = 7 ∧ u = 1 ∧ x = 6 ∧ r = 0 ∧ p = 0) ∨
    (c = 8 ∧ u = 0 ∧ x = 7 ∧ r = 0 ∧ p = 1) := by
  have hsplit := eighth_split c u b v x r hu hv hr hcu hb hvlow hx hrlow
  rcases hsplit with hbad | hgood
  · rcases hbad with ⟨_, _, _, _, hx9, hr0⟩
    omega
  · rcases hgood with ⟨hc4, hc8, hcu9, hblinear, hxlinear, hx8⟩
    have htail := ordinary_terminal_thresholds x r a t s next hx8 hr ht ha hs hnext
    rcases htail with ⟨halinear, hs1, hsmall, hfour0, hfour1, hlarge⟩
    by_cases hxsmall : x ≤ 3
    · rcases hsmall hxsmall with ⟨hs0, hn⟩
      by_cases hp0 : p = 0
      · left
        exact ⟨by omega, by omega, by omega, by omega, hp0⟩
      · right
        left
        exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · by_cases hx4 : x = 4
      · by_cases hr0 : r = 0
        · rcases hfour0 hx4 hr0 with ⟨_, _, hn⟩
          omega
        · have hr1 : r = 1 := by omega
          rcases hfour1 hx4 hr1 with ⟨_, _, hn⟩
          omega
      · have hx5 : 5 ≤ x := by omega
        rcases hlarge hx5 with ⟨hsone, hn⟩
        by_cases hp0 : p = 0
        · right
          right
          left
          exact ⟨by omega, by omega, by omega, by omega, hp0⟩
        · right
          right
          right
          exact ⟨by omega, by omega, by omega, by omega, by omega⟩

#print axioms UniformSixRelaxationProbe.Query22RowsSevenTenScalar.eighth_split
#print axioms UniformSixRelaxationProbe.Query22RowsSevenTenScalar.c9_carry_chain
#print axioms UniformSixRelaxationProbe.Query22RowsSevenTenScalar.exceptional_ninth_tail
#print axioms UniformSixRelaxationProbe.Query22RowsSevenTenScalar.ordinary_terminal_thresholds
#print axioms UniformSixRelaxationProbe.Query22RowsSevenTenScalar.q9_mu0_u0_ninth
#print axioms UniformSixRelaxationProbe.Query22RowsSevenTenScalar.q9_mu1_u1_ninth
#print axioms UniformSixRelaxationProbe.Query22RowsSevenTenScalar.q9_c4_u0_tail
#print axioms UniformSixRelaxationProbe.Query22RowsSevenTenScalar.q9_c5_u1_tail
#print axioms UniformSixRelaxationProbe.Query22RowsSevenTenScalar.q9_c4_u1_ninth_carry
#print axioms UniformSixRelaxationProbe.Query22RowsSevenTenScalar.c9_ninth_range

#print axioms UniformSixRelaxationProbe.Query22RowsSevenTenScalar.seam_four_branches

end UniformSixRelaxationProbe.Query22RowsSevenTenScalar
