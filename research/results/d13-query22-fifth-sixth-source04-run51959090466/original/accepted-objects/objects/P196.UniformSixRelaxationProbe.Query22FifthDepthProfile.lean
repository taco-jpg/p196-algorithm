import P196.UniformSixRelaxationProbe.Query22FourthDepthNecessity

/-! Universal fifth-depth necessary profile on the SAME two observed laps.
All remaining actual even L4 bits are retained independently across laps.
No selected hidden witness, periodic seam, realization or exclusion is claimed.
Fifth-depth rows21..23 are outside the conclusion. -/
namespace UniformSixRelaxationProbe.Query22FifthDepthProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
open Query22TwoLapTwentyFourRules

private theorem decimal_band (x q : Nat) (hq : q=x/10) :
    10*q ≤ x ∧ x < 10*(q+1) := by
  have hm : x%10 < 10 := Nat.mod_lt x (by decide)
  have he : x%10 + 10*(x/10)=x := Nat.mod_add_div x 10
  rw [← hq] at he
  clear hq
  omega

private theorem decimal_mod_one (x : Nat) (hlo : 10≤x) (hhi : x<20) :
    x%10=x-10 := by
  have hq : x/10=1 := by omega
  have he : x%10 + 10*(x/10)=x := Nat.mod_add_div x 10
  rw [hq] at he
  clear hq
  omega

private theorem even_anchor (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (i : Nat) (hi : i ≤ 22) (he : i%2=0)
    (ha : a i 4=0) (hn : a (i+1) 4=10) :
    a i 5=9 ∧ l i 4=1 ∧ l i 5=1 := by
  have bl4 := (r.bounds i hi 4).2.1
  obtain ⟨ba5,bl5,_⟩ := r.bounds i hi 5
  have bh3 := (r.bounds i hi 3).2.2
  have hh : h i 4=(a i 4+h i 3)/10 := r.high i hi 4 (by decide) (by decide)
  have hl : l i 4=(a i 5+l i 5)/10 := r.low i hi 4 (by decide) (by decide)
  have ht : a (i+1) 4=(a i 4+l i 4)%10+(a i 5+h i 4)%10 := r.even i hi he 4 (by decide) (by decide)
  have high4 : h i 4=0 := by
    rw [ha] at hh
    omega
  rw [ha, high4, hn] at ht
  simp only [Nat.zero_add, Nat.add_zero] at ht
  obtain ⟨lower,upper⟩ := decimal_band (a i 5+l i 5) (l i 4) hl
  clear hl hh
  have low_mod : l i 4%10=l i 4 :=
    Nat.mod_eq_of_lt (by omega)
  rw [low_mod] at ht
  have small : a i 5<10 := by
    by_cases hs : a i 5<10
    · exact hs
    · have high_mod : a i 5%10=a i 5-10 :=
        decimal_mod_one (a i 5) (by omega) (by omega)
      rw [high_mod] at ht
      omega
  rw [Nat.mod_eq_of_lt small] at ht
  constructor
  · omega
  · constructor <;> omega

private theorem even_linear (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (i p : Nat) (hi : i ≤ 22) (he : i%2=0)
    (hc :
      (a i 4=0 ∧ a (i+1) 4=6 ∧ p=6) ∨
      (a i 4=13 ∧ a (i+1) 4=6 ∧ p=2) ∨
      (a i 4=13 ∧ a (i+1) 4=9 ∧ p=5) ∨
      (a i 4=0 ∧ a (i+1) 4=4 ∧ p=4) ∨
      (a i 4=8 ∧ a (i+1) 4=10 ∧ p=2)) :
    a i 5=p+9*l i 4 := by
  have bl4 := (r.bounds i hi 4).2.1
  obtain ⟨ba5,bl5,_⟩ := r.bounds i hi 5
  have bh3 := (r.bounds i hi 3).2.2
  have hh : h i 4=(a i 4+h i 3)/10 := r.high i hi 4 (by decide) (by decide)
  have hl : l i 4=(a i 5+l i 5)/10 := r.low i hi 4 (by decide) (by decide)
  have ht : a (i+1) 4=(a i 4+l i 4)%10+(a i 5+h i 4)%10 := r.even i hi he 4 (by decide) (by decide)
  rcases hc with hc | hc | hc | hc | hc
  all_goals
    rcases hc with ⟨ha,hn,hp⟩
    omega

private theorem odd_complement (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (i b : Nat) (hi : i ≤ 21) (ho : i%2=1) (hb : b≤1)
    (hc :
      (a i 4=10 ∧ l i 4=0 ∧ a (i+1) 5=6+9*b) ∨
      (a i 4=6 ∧ l i 4=0 ∧ a (i+1) 5=5+9*b)) :
    a i 5=2+5*b ∧ l i 5+b=1 := by
  obtain ⟨ba5,bl5,_⟩ := r.bounds i (by omega) 5
  have bh3 := (r.bounds i (by omega) 3).2.2
  have hh : h i 4=(a i 4+h i 3)/10 := r.high i (by omega) 4 (by decide) (by decide)
  have hl : l i 4=(a i 5+l i 5)/10 := r.low i (by omega) 4 (by decide) (by decide)
  have ht : a (i+1) 5=(a i 5+l i 5)%10+(a i 5+h i 4)%10 := r.odd i hi ho 5 (by decide) (by decide)
  obtain ⟨lower,upper⟩ := decimal_band (a i 5+l i 5) (l i 4) hl
  rcases hc with hc | hc
  · rcases hc with ⟨ha,hlo,hn⟩
    have high4 : h i 4=1 := by
      rw [ha] at hh
      omega
    rw [high4, hn] at ht
    rw [hlo] at lower upper
    clear hl hh
    have small : a i 5+l i 5<10 := by omega
    rw [Nat.mod_eq_of_lt small] at ht
    by_cases ha9 : a i 5=9
    · have bit5 : l i 5=0 := by omega
      rw [ha9, bit5] at ht
      change 6+9*b=9 at ht
      omega
    · have small_next : a i 5+1<10 := by omega
      rw [Nat.mod_eq_of_lt small_next] at ht
      have bit : b=0 ∨ b=1 := by omega
      rcases bit with hb0 | hb1
      all_goals constructor <;> omega
  · rcases hc with ⟨ha,hlo,hn⟩
    have high4 : h i 4=0 := by
      rw [ha] at hh
      omega
    rw [high4, hn] at ht
    simp only [Nat.add_zero] at ht
    rw [hlo] at lower upper
    clear hl hh
    have small : a i 5+l i 5<10 := by omega
    have small_a : a i 5<10 := by omega
    rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt small_a] at ht
    have bit : b=0 ∨ b=1 := by omega
    rcases bit with hb0 | hb1
    all_goals constructor <;> omega

private theorem odd_direct (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (i b p : Nat) (hi : i ≤ 21) (ho : i%2=1) (hb : b≤1)
    (hc :
      (a i 4=6 ∧ l i 4=1 ∧ a (i+1) 5=2+9*b ∧ p=11) ∨
      (a i 4=4 ∧ l i 4=0 ∧ a (i+1) 5=2+9*b ∧ p=1)) :
    a i 5=p+4*b ∧ l i 5=b := by
  obtain ⟨ba5,bl5,_⟩ := r.bounds i (by omega) 5
  have bh3 := (r.bounds i (by omega) 3).2.2
  have hh : h i 4=(a i 4+h i 3)/10 := r.high i (by omega) 4 (by decide) (by decide)
  have hl : l i 4=(a i 5+l i 5)/10 := r.low i (by omega) 4 (by decide) (by decide)
  have ht : a (i+1) 5=(a i 5+l i 5)%10+(a i 5+h i 4)%10 := r.odd i hi ho 5 (by decide) (by decide)
  obtain ⟨lower,upper⟩ := decimal_band (a i 5+l i 5) (l i 4) hl
  rcases hc with hc | hc
  · rcases hc with ⟨ha,hlo,hn,hp⟩
    have high4 : h i 4=0 := by
      rw [ha] at hh
      omega
    rw [high4, hn] at ht
    simp only [Nat.add_zero] at ht
    rw [hlo] at lower upper
    clear hl hh
    by_cases ha9 : a i 5=9
    · have bit5 : l i 5=1 := by omega
      rw [ha9, bit5] at ht
      change 2+9*b=9 at ht
      omega
    · have large : 10≤a i 5 := by omega
      have sum_mod : (a i 5+l i 5)%10=a i 5+l i 5-10 :=
        decimal_mod_one (a i 5+l i 5) lower upper
      have a_mod : a i 5%10=a i 5-10 :=
        decimal_mod_one (a i 5) large (by omega)
      rw [sum_mod, a_mod] at ht
      have bit : b=0 ∨ b=1 := by omega
      rcases bit with hb0 | hb1
      all_goals constructor <;> omega
  · rcases hc with ⟨ha,hlo,hn,hp⟩
    have high4 : h i 4=0 := by
      rw [ha] at hh
      omega
    rw [high4, hn] at ht
    simp only [Nat.add_zero] at ht
    rw [hlo] at lower upper
    clear hl hh
    have small : a i 5+l i 5<10 := by omega
    have small_a : a i 5<10 := by omega
    rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt small_a] at ht
    have bit : b=0 ∨ b=1 := by omega
    rcases bit with hb0 | hb1
    all_goals constructor <;> omega

private theorem high4_nine (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (i : Nat) (hi : i≤22)
    (ha2 : a i 2=10) (ha3 : a i 3=9) (ha4 : a i 4=9) :
    h i 4=1 := by
  have bh1 := (r.bounds i hi 1).2.2
  have h2 : h i 2=(a i 2+h i 1)/10 := r.high i hi 2 (by decide) (by decide)
  have h3 : h i 3=(a i 3+h i 2)/10 := r.high i hi 3 (by decide) (by decide)
  have h4 : h i 4=(a i 4+h i 3)/10 := r.high i hi 4 (by decide) (by decide)
  omega

private theorem odd_nine (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (i b : Nat) (hi : i≤21) (ho : i%2=1) (hb : b≤1)
    (hh : h i 4=1) (hlo : l i 4=1) (hn : a (i+1) 5=4+9*b) :
    a i 5=11+5*b ∧ l i 5+b=1 := by
  obtain ⟨ba5,bl5,_⟩ := r.bounds i (by omega) 5
  have hl : l i 4=(a i 5+l i 5)/10 := r.low i (by omega) 4 (by decide) (by decide)
  have ht : a (i+1) 5=(a i 5+l i 5)%10+(a i 5+h i 4)%10 := r.odd i hi ho 5 (by decide) (by decide)
  obtain ⟨lower,upper⟩ := decimal_band (a i 5+l i 5) (l i 4) hl
  rw [hh, hn] at ht
  rw [hlo] at lower upper
  clear hl hh
  by_cases ha9 : a i 5=9
  · have bit5 : l i 5=1 := by omega
    rw [ha9, bit5] at ht
    change 4+9*b=0 at ht
    omega
  · have large : 10≤a i 5 := by omega
    have sum_mod : (a i 5+l i 5)%10=a i 5+l i 5-10 :=
      decimal_mod_one (a i 5+l i 5) lower upper
    have next_mod : (a i 5+1)%10=a i 5+1-10 :=
      decimal_mod_one (a i 5+1) (by omega) (by omega)
    rw [sum_mod, next_mod] at ht
    have bit : b=0 ∨ b=1 := by omega
    rcases bit with hb0 | hb1
    all_goals constructor <;> omega

private theorem odd_bridge (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (i : Nat) (hi : i≤21) (ho : i%2=1)
    (ha : a i 4=10) (hlo : l i 4=0) (hn : a (i+1) 5=9) :
    (a i 5=4 ∨ a i 5=9) ∧ l i 5=0 := by
  obtain ⟨ba5,bl5,_⟩ := r.bounds i (by omega) 5
  have bh3 := (r.bounds i (by omega) 3).2.2
  have hh : h i 4=(a i 4+h i 3)/10 := r.high i (by omega) 4 (by decide) (by decide)
  have hl : l i 4=(a i 5+l i 5)/10 := r.low i (by omega) 4 (by decide) (by decide)
  have ht : a (i+1) 5=(a i 5+l i 5)%10+(a i 5+h i 4)%10 := r.odd i hi ho 5 (by decide) (by decide)
  constructor <;> omega

def FifthEvenProfile (a l : Nat → Nat → Nat) : Prop :=
  (a 0 5=9 ∧ l 0 4=1 ∧ l 0 5=1) ∧
  a 2 5=6+9*l 2 4 ∧ a 4 5=2+9*l 4 4 ∧
  a 6 5=5+9*l 6 4 ∧ a 8 5=4+9*l 8 4 ∧ a 10 5=2+9*l 10 4 ∧
  (a 12 5=9 ∧ l 12 4=1 ∧ l 12 5=1) ∧
  a 14 5=6+9*l 14 4 ∧ a 16 5=2+9*l 16 4 ∧
  a 18 5=5+9*l 18 4 ∧ a 20 5=4+9*l 20 4

def FifthOddProfile (a l : Nat → Nat → Nat) : Prop :=
  (a 1 5=2+5*l 2 4 ∧ l 1 5+l 2 4=1) ∧
  (a 3 5=11+4*l 4 4 ∧ l 3 5=l 4 4) ∧
  (a 5 5=2+5*l 6 4 ∧ l 5 5+l 6 4=1) ∧
  (a 7 5=11+5*l 8 4 ∧ l 7 5+l 8 4=1) ∧
  (a 9 5=1+4*l 10 4 ∧ l 9 5=l 10 4) ∧
  ((a 11 5=4 ∨ a 11 5=9) ∧ l 11 5=0) ∧
  (a 13 5=2+5*l 14 4 ∧ l 13 5+l 14 4=1) ∧
  (a 15 5=11+4*l 16 4 ∧ l 15 5=l 16 4) ∧
  (a 17 5=2+5*l 18 4 ∧ l 17 5+l 18 4=1) ∧
  (a 19 5=11+5*l 20 4 ∧ l 19 5+l 20 4=1)

theorem fifth_depth_profile (a l h : Nat → Nat → Nat)
    (r : Rules a l h)
    (hv : Query22TwoLapFiniteModel.Values a)
    (hl : Query22TwoLapFiniteModel.Inlets l) :
    FifthEvenProfile a l ∧ FifthOddProfile a l := by
  obtain ⟨fc,fi⟩ := Query22FourthDepthNecessity.fourth_depth_forced a l h r hv hl
  rcases fc with ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,_⟩
  rcases fi with ⟨l1,l3,l5,l7,l9,l11,l13,l15,l17,l19,_⟩
  unfold Query22TwoLapFiniteModel.Values at hv
  rcases hv with ⟨_,_,_, _,_,_, _,_,_, _,_,_, _,_,_, _,_,_, _,_,_, _,z7,v7, _,_,_, _,_,_, _,_,_, _,_,_, _,_,_, _,_,_, _,_,_, _,_,_, _,_,_, _,_,_, _,_,_, _,z19,v19, _,_,_, _,_,_, _,_,_, _,_,_⟩
  have e0 := even_anchor a l h r 0 (by decide) (by decide) a0 a1
  have e12 := even_anchor a l h r 12 (by decide) (by decide) a12 a13
  have e2 := even_linear a l h r 2 6 (by decide) (by decide)
    (Or.inl ⟨a2,a3,rfl⟩)
  have e4 := even_linear a l h r 4 2 (by decide) (by decide)
    (Or.inr (Or.inl ⟨a4,a5,rfl⟩))
  have e6 := even_linear a l h r 6 5 (by decide) (by decide)
    (Or.inr (Or.inr (Or.inl ⟨a6,a7,rfl⟩)))
  have e8 := even_linear a l h r 8 4 (by decide) (by decide)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨a8,a9,rfl⟩))))
  have e10 := even_linear a l h r 10 2 (by decide) (by decide)
    (Or.inr (Or.inr (Or.inr (Or.inr (⟨a10,a11,rfl⟩)))))
  have e14 := even_linear a l h r 14 6 (by decide) (by decide)
    (Or.inl ⟨a14,a15,rfl⟩)
  have e16 := even_linear a l h r 16 2 (by decide) (by decide)
    (Or.inr (Or.inl ⟨a16,a17,rfl⟩))
  have e18 := even_linear a l h r 18 5 (by decide) (by decide)
    (Or.inr (Or.inr (Or.inl ⟨a18,a19,rfl⟩)))
  have e20 := even_linear a l h r 20 4 (by decide) (by decide)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨a20,a21,rfl⟩))))
  have hh7 := high4_nine a l h r 7 (by decide) z7 v7 a7
  have hh19 := high4_nine a l h r 19 (by decide) z19 v19 a19
  have o1 := odd_complement a l h r 1 (l 2 4) (by decide) (by decide)
    (r.bounds 2 (by decide) 4).2.1 (Or.inl ⟨a1,l1,e2⟩)
  have o3 := odd_direct a l h r 3 (l 4 4) 11 (by decide) (by decide)
    (r.bounds 4 (by decide) 4).2.1 (Or.inl ⟨a3,l3,e4,rfl⟩)
  have o5 := odd_complement a l h r 5 (l 6 4) (by decide) (by decide)
    (r.bounds 6 (by decide) 4).2.1 (Or.inr ⟨a5,l5,e6⟩)
  have o7 := odd_nine a l h r 7 (l 8 4) (by decide) (by decide)
    (r.bounds 8 (by decide) 4).2.1 hh7 l7 e8
  have o9 := odd_direct a l h r 9 (l 10 4) 1 (by decide) (by decide)
    (r.bounds 10 (by decide) 4).2.1 (Or.inr ⟨a9,l9,e10,rfl⟩)
  have o13 := odd_complement a l h r 13 (l 14 4) (by decide) (by decide)
    (r.bounds 14 (by decide) 4).2.1 (Or.inl ⟨a13,l13,e14⟩)
  have o15 := odd_direct a l h r 15 (l 16 4) 11 (by decide) (by decide)
    (r.bounds 16 (by decide) 4).2.1 (Or.inl ⟨a15,l15,e16,rfl⟩)
  have o17 := odd_complement a l h r 17 (l 18 4) (by decide) (by decide)
    (r.bounds 18 (by decide) 4).2.1 (Or.inr ⟨a17,l17,e18⟩)
  have o19 := odd_nine a l h r 19 (l 20 4) (by decide) (by decide)
    (r.bounds 20 (by decide) 4).2.1 hh19 l19 e20
  have o11 := odd_bridge a l h r 11 (by decide) (by decide) a11 l11 e12.1
  exact ⟨⟨e0,e2,e4,e6,e8,e10,e12,e14,e16,e18,e20⟩,
    ⟨o1,o3,o5,o7,o9,o11,o13,o15,o17,o19⟩⟩

#print axioms UniformSixRelaxationProbe.Query22FifthDepthProfile.fifth_depth_profile
end UniformSixRelaxationProbe.Query22FifthDepthProfile
