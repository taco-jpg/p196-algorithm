import P196.UniformSixRelaxationProbe.Query22LeftCarryZero

/-! Further necessary left-boundary values on the SAME old24 arrays.
No new low-depth law or hidden time-periodicity assumption is introduced.
The preceding carry-zero theorem and profile suppliers are source-reviewed;
this module remains native-pending until its exact dependency chain passes. -/
namespace UniformSixRelaxationProbe.Query22LeftBoundaryRigidity
open Query22TwoLapTwentyFourRules

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem small_high (a p h : Nat)
    (ha : a ≤ 8) (hp : p ≤ 1)
    (hh : h = (a + p) / 10) : h = 0 := by
  omega

private theorem first_sixth (a l : Nat)
    (ha : a ≤ 18) (hl : l ≤ 1)
    (he : 2 = a % 10) (hq : 1 = (a + l) / 10) :
    a = 12 := by
  omega

private theorem first_successor_bound (l n out : Nat)
    (hl : l ≤ 1)
    (he : out = (12 + l) % 10 + (n + 1) % 10) :
    out ≤ 12 := by
  omega

private theorem second_sixth (e a f : Nat)
    (hebit : e ≤ 1) (ha : a ≤ 18) (hf : f ≤ 1)
    (he : 11 = (6 + e) % 10 + a % 10)
    (hl : e = (a + f) / 10) : a = 5 + 9 * e := by
  have bit : e = 0 ∨ e = 1 := by omega
  rcases bit with bit | bit <;> omega

private theorem high_five (e h : Nat)
    (he : e ≤ 1) (hh : h = (5 + 9 * e) / 10) :
    h = e := by
  have bit : e = 0 ∨ e = 1 := by omega
  rcases bit with bit | bit <;> omega

private theorem second_seventh (e f a g : Nat)
    (hebit : e ≤ 1) (hf : f ≤ 1) (ha : a ≤ 18) (hg : g ≤ 1)
    (he : 6 = (5 + 9 * e + f) % 10 + (a + e) % 10)
    (hl : f = (a + g) / 10) : a = 1 + 9 * f := by
  have eb : e = 0 ∨ e = 1 := by omega
  have fb : f = 0 ∨ f = 1 := by omega
  rcases eb with eb | eb
  all_goals
    rcases fb with fb | fb
    all_goals omega

private theorem high_one (e p h : Nat)
    (he : e ≤ 1) (hp : p ≤ 1)
    (hh : h = (1 + 9 * e + p) / 10) : h = e := by
  have bit : e = 0 ∨ e = 1 := by omega
  rcases bit with bit | bit <;> omega

private theorem second_eighth (f g a l : Nat)
    (hf : f ≤ 1) (hg : g ≤ 1) (ha : a ≤ 18) (hlbit : l ≤ 1)
    (he : 11 = (1 + 9 * f + g) % 10 + (a + f) % 10)
    (hl : g = (a + l) / 10) :
    f = 0 ∧ g = 1 ∧ a = 9 ∧ l = 1 := by
  have fb : f = 0 ∨ f = 1 := by omega
  have f0 : f = 0 := by
    rcases fb with fb | fb <;> omega
  rw [f0] at he
  have g1 : g = 1 := by omega
  rw [g1] at he hl
  refine ⟨f0,g1,?_,?_⟩ <;> omega

private theorem left_odd_sixth (e a l : Nat)
    (hebit : e ≤ 1) (ha : a ≤ 12) (hlbit : l ≤ 1)
    (hl : 1 = (a + l) / 10)
    (he : 5 + 9 * e = (a + l) % 10 + a % 10) :
    e = 0 ∧ a = 12 ∧ l = 1 := by
  have eb : e = 0 ∨ e = 1 := by omega
  rcases eb with eb | eb
  · refine ⟨eb,?_,?_⟩ <;> omega
  · exfalso
    omega

private theorem left_even_seventh (l a m : Nat)
    (hlbit : l ≤ 1) (ha : a ≤ 18) (hm : m ≤ 1)
    (he : 12 = (12 + l) % 10 + (a + 1) % 10)
    (hl : l = (a + m) / 10) : l = 1 ∧ a = 18 := by
  have l1 : l = 1 := by omega
  rw [l1] at he hl
  exact ⟨l1,by omega⟩

private theorem left_odd_seventh (a l : Nat)
    (_ha : a ≤ 18) (hlbit : l ≤ 1)
    (hl : 1 = (a + l) / 10)
    (he : 1 = (a + l) % 10 + (a + 1) % 10) :
    a = 10 ∧ l = 0 := by
  constructor <;> omega

private theorem odd_eighth (a l : Nat)
    (_ha : a ≤ 18) (hlbit : l ≤ 1)
    (hl : 0 = (a + l) / 10)
    (he : 9 = (a + l) % 10 + (a + 1) % 10) :
    (a = 4 ∨ a = 9) ∧ l = 0 := by
  constructor <;> omega

private theorem first_eighth (g a l : Nat)
    (hg : g ≤ 1) (ha : a ≤ 18) (hlbit : l ≤ 1)
    (he : 10 = (18 + g) % 10 + (a + 1) % 10)
    (hl : g = (a + l) / 10) : a = 1 + 9 * g := by
  have gb : g = 0 ∨ g = 1 := by omega
  rcases gb with gb | gb <;> omega

def Profile (A L H : Nat → Nat → Nat) : Prop :=
  A 0 6 = 12 ∧ L 0 6 = 1 ∧ H 0 6 = 1 ∧
  A 0 7 = 18 ∧ H 0 7 = 1 ∧
  A 0 8 = 1 + 9 * L 0 7 ∧ H 0 8 = L 0 7 ∧
  A 1 6 = 12 ∧ L 1 6 = 1 ∧ H 1 6 = 1 ∧
  A 1 7 = 10 ∧ L 1 7 = 0 ∧ H 1 7 = 1 ∧
  (A 1 8 = 4 ∨ A 1 8 = 9) ∧ L 1 8 = 0 ∧
  L 2 5 = 0 ∧ A 2 6 = 5 ∧ L 2 6 = 0 ∧ H 2 6 = 0 ∧
  A 2 7 = 1 ∧ L 2 7 = 1 ∧ H 2 7 = 0 ∧
  A 2 8 = 9 ∧ L 2 8 = 1 ∧ H 2 8 = 0 ∧
  (A 3 8 = 4 ∨ A 3 8 = 9) ∧ L 3 8 = 0

/-- The first rows have forced depth-six/seven values and narrow depth-eight tails.
The unfixed actual bit L(0,7) and both eighth-depth alternatives remain free. -/
theorem left_boundary_profile
    (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (values : Query22TwoLapFiniteModel.Values A)
    (inlets : Query22TwoLapFiniteModel.Inlets L) :
    Profile A L H := by
  obtain ⟨p0,q0⟩ :=
    Query22LeftCarryZero.left_fourth_carries_zero A L H r values inlets
  obtain ⟨fourth,_⟩ :=
    Query22FourthDepthNecessity.fourth_depth_forced A L H r values inlets
  have a04 : A 0 4 = 0 := fourth.1
  obtain ⟨ev,od⟩ :=
    Query22FifthDepthProfile.fifth_depth_profile A L H r values inlets
  have a05 : A 0 5 = 9 := ev.1.1
  have l05 : L 0 5 = 1 := ev.1.2.2
  have a15 : A 1 5 = 2 := by
    simpa only [p0,Nat.mul_zero,Nat.add_zero] using od.1.1
  have l15 : L 1 5 = 1 := by
    simpa only [p0,Nat.add_zero] using od.1.2
  have a25 : A 2 5 = 6 := by
    simpa only [p0,Nat.mul_zero,Nat.add_zero] using ev.2.1
  have a35 : A 3 5 = 11 := by
    simpa only [q0,Nat.mul_zero,Nat.add_zero] using od.2.1.1
  obtain ⟨_,_,a36q,_,h36q,a37q,l37q⟩ :=
    Query22LeftSixthRigidity.left_sixth_rigidity A L H r values inlets
  have a36 : A 3 6 = 6 := by
    simpa only [q0,Nat.mul_zero,Nat.add_zero] using a36q
  have h36 : H 3 6 = 0 := by simpa only [q0] using h36q
  have a37 : A 3 7 = 11 := by simpa only [q0,Nat.sub_zero] using a37q
  have l37 : L 3 7 = 0 := by simpa only [q0] using l37q
  obtain ⟨_,_,eighth⟩ :=
    Query22SeventhEighthProfile.seventh_eighth_profile A L H r values inlets
  have a48 : A 4 8 = 9 := eighth.1

  have high04 : H 0 4 = (A 0 4 + H 0 3) / 10 :=
    r.high 0 (by decide) 4 (by decide) (by decide)
  have h04 : H 0 4 = 0 :=
    small_high 0 (H 0 3) (H 0 4) (by decide) (r.bounds 0 (by decide) 3).2.2
      (by simpa only [a04] using high04)
  have high05 : H 0 5 = (A 0 5 + H 0 4) / 10 :=
    r.high 0 (by decide) 5 (by decide) (by decide)
  have h05 : H 0 5 = 0 := by simpa only [a05,h04] using high05
  have even05 : A 1 5 = (A 0 5 + L 0 5) % 10 + (A 0 6 + H 0 5) % 10 :=
    r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
  have low05 : L 0 5 = (A 0 6 + L 0 6) / 10 :=
    r.low 0 (by decide) 5 (by decide) (by decide)
  have a06 : A 0 6 = 12 :=
    first_sixth (A 0 6) (L 0 6) (r.bounds 0 (by decide) 6).1
      (r.bounds 0 (by decide) 6).2.1
      (by simpa only [a15,a05,l05,h05,
        show ((9 : Nat) + 1) % 10 = 0 from rfl,Nat.add_zero,Nat.zero_add] using even05)
      (by simpa only [l05] using low05)
  have high06 : H 0 6 = (A 0 6 + H 0 5) / 10 :=
    r.high 0 (by decide) 6 (by decide) (by decide)
  have h06 : H 0 6 = 1 := by simpa only [a06,h05] using high06
  have even06 : A 1 6 = (A 0 6 + L 0 6) % 10 + (A 0 7 + H 0 6) % 10 :=
    r.even 0 (by decide) (by decide) 6 (by decide) (by decide)
  have a16bound : A 1 6 ≤ 12 :=
    first_successor_bound (L 0 6) (A 0 7) (A 1 6)
      (r.bounds 0 (by decide) 6).2.1
      (by simpa only [a06,h06] using even06)

  have high25 : H 2 5 = (A 2 5 + H 2 4) / 10 :=
    r.high 2 (by decide) 5 (by decide) (by decide)
  have h25 : H 2 5 = 0 :=
    small_high 6 (H 2 4) (H 2 5) (by decide) (r.bounds 2 (by decide) 4).2.2
      (by simpa only [a25] using high25)
  have even25 : A 3 5 = (A 2 5 + L 2 5) % 10 + (A 2 6 + H 2 5) % 10 :=
    r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
  have low25 : L 2 5 = (A 2 6 + L 2 6) / 10 :=
    r.low 2 (by decide) 5 (by decide) (by decide)
  have a26e : A 2 6 = 5 + 9 * L 2 5 :=
    second_sixth (L 2 5) (A 2 6) (L 2 6)
      (r.bounds 2 (by decide) 5).2.1 (r.bounds 2 (by decide) 6).1
      (r.bounds 2 (by decide) 6).2.1
      (by simpa only [a35,a25,h25,Nat.add_zero] using even25) low25
  have high26 : H 2 6 = (A 2 6 + H 2 5) / 10 :=
    r.high 2 (by decide) 6 (by decide) (by decide)
  have h26e : H 2 6 = L 2 5 :=
    high_five (L 2 5) (H 2 6) (r.bounds 2 (by decide) 5).2.1
      (by simpa only [a26e,h25,Nat.add_zero] using high26)
  have even26 : A 3 6 = (A 2 6 + L 2 6) % 10 + (A 2 7 + H 2 6) % 10 :=
    r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
  have low26 : L 2 6 = (A 2 7 + L 2 7) / 10 :=
    r.low 2 (by decide) 6 (by decide) (by decide)
  have a27f : A 2 7 = 1 + 9 * L 2 6 :=
    second_seventh (L 2 5) (L 2 6) (A 2 7) (L 2 7)
      (r.bounds 2 (by decide) 5).2.1 (r.bounds 2 (by decide) 6).2.1
      (r.bounds 2 (by decide) 7).1 (r.bounds 2 (by decide) 7).2.1
      (by simpa only [a36,a26e,h26e] using even26) low26
  have high27 : H 2 7 = (A 2 7 + H 2 6) / 10 :=
    r.high 2 (by decide) 7 (by decide) (by decide)
  have h27f : H 2 7 = L 2 6 :=
    high_one (L 2 6) (L 2 5) (H 2 7)
      (r.bounds 2 (by decide) 6).2.1 (r.bounds 2 (by decide) 5).2.1
      (by simpa only [a27f,h26e] using high27)
  have even27 : A 3 7 = (A 2 7 + L 2 7) % 10 + (A 2 8 + H 2 7) % 10 :=
    r.even 2 (by decide) (by decide) 7 (by decide) (by decide)
  have low27 : L 2 7 = (A 2 8 + L 2 8) / 10 :=
    r.low 2 (by decide) 7 (by decide) (by decide)
  obtain ⟨l26,l27,a28,l28⟩ :=
    second_eighth (L 2 6) (L 2 7) (A 2 8) (L 2 8)
      (r.bounds 2 (by decide) 6).2.1 (r.bounds 2 (by decide) 7).2.1
      (r.bounds 2 (by decide) 8).1 (r.bounds 2 (by decide) 8).2.1
      (by simpa only [a37,a27f,h27f] using even27) low27
  have a27 : A 2 7 = 1 := by
    simpa only [l26,Nat.mul_zero,Nat.add_zero] using a27f
  have h27 : H 2 7 = 0 := by simpa only [l26] using h27f
  have high28 : H 2 8 = (A 2 8 + H 2 7) / 10 :=
    r.high 2 (by decide) 8 (by decide) (by decide)
  have h28 : H 2 8 = 0 := by simpa only [a28,h27] using high28

  have high15 : H 1 5 = (A 1 5 + H 1 4) / 10 :=
    r.high 1 (by decide) 5 (by decide) (by decide)
  have h15 : H 1 5 = 0 :=
    small_high 2 (H 1 4) (H 1 5) (by decide) (r.bounds 1 (by decide) 4).2.2
      (by simpa only [a15] using high15)
  have low15 : L 1 5 = (A 1 6 + L 1 6) / 10 :=
    r.low 1 (by decide) 5 (by decide) (by decide)
  have odd16 : A 2 6 = (A 1 6 + L 1 6) % 10 + (A 1 6 + H 1 5) % 10 :=
    r.odd 1 (by decide) (by decide) 6 (by decide) (by decide)
  obtain ⟨l25,a16,l16⟩ :=
    left_odd_sixth (L 2 5) (A 1 6) (L 1 6)
      (r.bounds 2 (by decide) 5).2.1 a16bound (r.bounds 1 (by decide) 6).2.1
      (by simpa only [l15] using low15)
      (by simpa only [a26e,h15,Nat.add_zero] using odd16)
  have a26 : A 2 6 = 5 := by
    simpa only [l25,Nat.mul_zero,Nat.add_zero] using a26e
  have h26 : H 2 6 = 0 := by simpa only [l25] using h26e
  have high16 : H 1 6 = (A 1 6 + H 1 5) / 10 :=
    r.high 1 (by decide) 6 (by decide) (by decide)
  have h16 : H 1 6 = 1 := by simpa only [a16,h15] using high16
  have low06 : L 0 6 = (A 0 7 + L 0 7) / 10 :=
    r.low 0 (by decide) 6 (by decide) (by decide)
  obtain ⟨l06,a07⟩ :=
    left_even_seventh (L 0 6) (A 0 7) (L 0 7)
      (r.bounds 0 (by decide) 6).2.1 (r.bounds 0 (by decide) 7).1
      (r.bounds 0 (by decide) 7).2.1
      (by simpa only [a16,a06,h06] using even06) low06
  have high07 : H 0 7 = (A 0 7 + H 0 6) / 10 :=
    r.high 0 (by decide) 7 (by decide) (by decide)
  have h07 : H 0 7 = 1 := by simpa only [a07,h06] using high07

  have low16 : L 1 6 = (A 1 7 + L 1 7) / 10 :=
    r.low 1 (by decide) 6 (by decide) (by decide)
  have odd17 : A 2 7 = (A 1 7 + L 1 7) % 10 + (A 1 7 + H 1 6) % 10 :=
    r.odd 1 (by decide) (by decide) 7 (by decide) (by decide)
  obtain ⟨a17,l17⟩ :=
    left_odd_seventh (A 1 7) (L 1 7) (r.bounds 1 (by decide) 7).1
      (r.bounds 1 (by decide) 7).2.1
      (by simpa only [l16] using low16)
      (by simpa only [a27,h16] using odd17)
  have high17 : H 1 7 = (A 1 7 + H 1 6) / 10 :=
    r.high 1 (by decide) 7 (by decide) (by decide)
  have h17 : H 1 7 = 1 := by simpa only [a17,h16] using high17
  have low17 : L 1 7 = (A 1 8 + L 1 8) / 10 :=
    r.low 1 (by decide) 7 (by decide) (by decide)
  have odd18 : A 2 8 = (A 1 8 + L 1 8) % 10 + (A 1 8 + H 1 7) % 10 :=
    r.odd 1 (by decide) (by decide) 8 (by decide) (by decide)
  obtain ⟨a18,l18⟩ :=
    odd_eighth (A 1 8) (L 1 8) (r.bounds 1 (by decide) 8).1
      (r.bounds 1 (by decide) 8).2.1
      (by simpa only [l17] using low17)
      (by simpa only [a28,h17] using odd18)

  have even07 : A 1 7 = (A 0 7 + L 0 7) % 10 + (A 0 8 + H 0 7) % 10 :=
    r.even 0 (by decide) (by decide) 7 (by decide) (by decide)
  have low07 : L 0 7 = (A 0 8 + L 0 8) / 10 :=
    r.low 0 (by decide) 7 (by decide) (by decide)
  have a08 : A 0 8 = 1 + 9 * L 0 7 :=
    first_eighth (L 0 7) (A 0 8) (L 0 8)
      (r.bounds 0 (by decide) 7).2.1 (r.bounds 0 (by decide) 8).1
      (r.bounds 0 (by decide) 8).2.1
      (by simpa only [a17,a07,h07] using even07) low07
  have high08 : H 0 8 = (A 0 8 + H 0 7) / 10 :=
    r.high 0 (by decide) 8 (by decide) (by decide)
  have h08 : H 0 8 = L 0 7 :=
    high_one (L 0 7) 1 (H 0 8) (r.bounds 0 (by decide) 7).2.1 (by decide)
      (by simpa only [a08,h07] using high08)

  have high37 : H 3 7 = (A 3 7 + H 3 6) / 10 :=
    r.high 3 (by decide) 7 (by decide) (by decide)
  have h37 : H 3 7 = 1 := by simpa only [a37,h36] using high37
  have low37 : L 3 7 = (A 3 8 + L 3 8) / 10 :=
    r.low 3 (by decide) 7 (by decide) (by decide)
  have odd38 : A 4 8 = (A 3 8 + L 3 8) % 10 + (A 3 8 + H 3 7) % 10 :=
    r.odd 3 (by decide) (by decide) 8 (by decide) (by decide)
  obtain ⟨a38,l38⟩ :=
    odd_eighth (A 3 8) (L 3 8) (r.bounds 3 (by decide) 8).1
      (r.bounds 3 (by decide) 8).2.1
      (by simpa only [l37] using low37)
      (by simpa only [a48,h37] using odd38)
  exact ⟨a06,l06,h06,a07,h07,a08,h08,a16,l16,h16,a17,l17,h17,
    a18,l18,l25,a26,l26,h26,a27,l27,h27,a28,l28,h28,a38,l38⟩

end UniformSixRelaxationProbe.Query22LeftBoundaryRigidity
#print axioms UniformSixRelaxationProbe.Query22LeftBoundaryRigidity.left_boundary_profile
