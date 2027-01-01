import Std

/-!
SOURCE ONLY: proposed standalone Lean 4.19 arithmetic proof.
No kernel run performed in this environment. These local relations are
the ordinary decimal two-column equations; an original-orbit adapter
is not part of this file. No existence assertion is made.
-/
namespace ComplementaryStockClock

def F (a a' b : Nat) : Prop :=
  b ≤ 1 ∧ a + b ≤ 9 ∧ a' = 2*a+b

def G (a a' b : Nat) : Prop :=
  b ≤ 1 ∧ a ≤ 18 ∧ 10 ≤ a+b ∧ a' = 1+a%10

def F2 (a x a' x' b c : Nat) : Prop :=
  F a a' b ∧ c ≤ 1 ∧ b = (x+c)/10 ∧
    x' = (x+a/10)%10+(x+c)%10

def G2 (a x a' x' b c : Nat) : Prop :=
  G a a' b ∧ c ≤ 1 ∧ b = (x+c)/10 ∧
    x' = (a+b)%10+(x+a/10)%10

theorem blockStart
    {a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 : Nat}
    (r0 : G a0 a1 b0) (r1 : F a1 a2 b1)
    (r2 : G a2 a3 b2) (r3 : F a3 a4 b3)
    (r4 : F a4 a5 b4) (r5 : F a5 a6 b5) : a0 = 14 := by
  rcases r0 with ⟨b0l,a0l,a0g,e1⟩
  rcases r1 with ⟨b1l,a1f,e2⟩
  rcases r2 with ⟨b2l,a2l,a2g,e3⟩
  rcases r3 with ⟨b3l,a3f,e4⟩
  rcases r4 with ⟨b4l,a4f,e5⟩
  rcases r5 with ⟨b5l,a5f,e6⟩
  have k3 : a3 ≤ 2 := by omega
  have k2 : a2 = 10 ∨ a2 = 11 := by omega
  have k1 : a1 = 5 := by omega
  omega

theorem blockReturn
    {a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 : Nat}
    (r0 : G a0 a1 b0) (r1 : F a1 a2 b1)
    (r2 : G a2 a3 b2) (r3 : F a3 a4 b3)
    (r4 : F a4 a5 b4) (r5 : F a5 a6 b5)
    (k6 : a6 = 14) :
    a2 = 10 ∧ a3 = 1 ∧ a4 = 3 ∧ a5 = 7 ∧
    b3 = 1 ∧ b4 = 1 ∧ b5 = 0 := by
  rcases r0 with ⟨b0l,a0l,a0g,e1⟩
  rcases r1 with ⟨b1l,a1f,e2⟩
  rcases r2 with ⟨b2l,a2l,a2g,e3⟩
  rcases r3 with ⟨b3l,a3f,e4⟩
  rcases r4 with ⟨b4l,a4f,e5⟩
  rcases r5 with ⟨b5l,a5f,e6⟩
  have k3 : a3 = 1 := by omega
  have k2 : a2 = 10 := by omega
  have kb3 : b3 = 1 := by omega
  have kb4 : b4 = 1 := by omega
  have kb5 : b5 = 0 := by omega
  have k4 : a4 = 3 := by omega
  have k5 : a5 = 7 := by omega
  exact ⟨k2,k3,k4,k5,kb3,kb4,kb5⟩

theorem secondForced
    {x2 x3 x4 x5 x6 b2 c2 c3 c4 c5 : Nat}
    (r2 : G2 10 x2 1 x3 b2 c2)
    (r3 : F2 1 x3 3 x4 1 c3)
    (r4 : F2 3 x4 7 x5 1 c4)
    (r5 : F2 7 x5 14 x6 0 c5) : x6 = 18 := by
  rcases r2 with ⟨rg2,c2l,eb2,e3⟩
  rcases rg2 with ⟨b2l,_,_,_⟩
  rcases r3 with ⟨_,c3l,eb3,e4⟩
  rcases r4 with ⟨_,c4l,eb4,e5⟩
  rcases r5 with ⟨_,c5l,eb5,e6⟩
  have k3u : x3 ≤ 10 := by omega
  have k3l : 9 ≤ x3 := by omega
  have k3n : x3 ≠ 10 := by
    intro k
    have k4u : x4 ≤ 1 := by omega
    omega
  have k3 : x3 = 9 := by omega
  have kc3 : c3 = 1 := by omega
  have k4 : x4 = 9 := by omega
  have kc4 : c4 = 1 := by omega
  have k5 : x5 = 9 := by omega
  have kc5 : c5 = 0 := by omega
  omega

theorem nextGrowth
    {a' x' b c : Nat} (r : G2 14 18 a' x' b c) :
    a' = 5 ∧ x' = 14 := by
  rcases r with ⟨rg,cl,eb,ex⟩
  rcases rg with ⟨bl,_,_,ea⟩
  have kb : b = 1 := by omega
  constructor <;> omega

theorem nextFlat
    {a' x' b c : Nat} (r : F2 5 14 a' x' b c) : a' = 11 := by
  rcases r with ⟨rf,cl,eb,_⟩
  rcases rf with ⟨bl,_,ea⟩
  omega

theorem largeHeadTailImpossible
    {a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 : Nat}
    (k : 16 ≤ a0)
    (r0 : G a0 a1 b0) (r1 : F a1 a2 b1)
    (r2 : G a2 a3 b2) (r3 : F a3 a4 b3)
    (r4 : F a4 a5 b4) : False := by
  rcases r0 with ⟨b0l,a0l,a0g,e1⟩
  rcases r1 with ⟨b1l,a1f,e2⟩
  rcases r2 with ⟨b2l,a2l,a2g,e3⟩
  rcases r3 with ⟨b3l,a3f,e4⟩
  rcases r4 with ⟨b4l,a4f,e5⟩
  have k1 : 7 ≤ a1 := by omega
  have k2 : 14 ≤ a2 := by omega
  have k3 : 5 ≤ a3 := by omega
  omega

/-- The full seventeen-clock obstruction on the exact local equations.
The original-orbit caller must supply the physical columns and ports. -/
theorem forbidden17
    (a x b c : Nat → Nat)
    (r0 : G2 (a 0) (x 0) (a 1) (x 1) (b 0) (c 0))
    (r1 : F2 (a 1) (x 1) (a 2) (x 2) (b 1) (c 1))
    (r2 : G2 (a 2) (x 2) (a 3) (x 3) (b 2) (c 2))
    (r3 : F2 (a 3) (x 3) (a 4) (x 4) (b 3) (c 3))
    (r4 : F2 (a 4) (x 4) (a 5) (x 5) (b 4) (c 4))
    (r5 : F2 (a 5) (x 5) (a 6) (x 6) (b 5) (c 5))
    (r6 : G2 (a 6) (x 6) (a 7) (x 7) (b 6) (c 6))
    (r7 : F2 (a 7) (x 7) (a 8) (x 8) (b 7) (c 7))
    (r8 : G2 (a 8) (x 8) (a 9) (x 9) (b 8) (c 8))
    (r9 : F2 (a 9) (x 9) (a 10) (x 10) (b 9) (c 9))
    (r10 : F2 (a 10) (x 10) (a 11) (x 11) (b 10) (c 10))
    (r11 : F2 (a 11) (x 11) (a 12) (x 12) (b 11) (c 11))
    (r12 : G2 (a 12) (x 12) (a 13) (x 13) (b 12) (c 12))
    (r13 : F2 (a 13) (x 13) (a 14) (x 14) (b 13) (c 13))
    (r14 : G2 (a 14) (x 14) (a 15) (x 15) (b 14) (c 14))
    (r15 : F2 (a 15) (x 15) (a 16) (x 16) (b 15) (c 15))
    (r16 : F2 (a 16) (x 16) (a 17) (x 17) (b 16) (c 16)) :
    False := by
  have k6 : a 6 = 14 :=
    blockStart r6.1 r7.1 r8.1 r9.1 r10.1 r11.1
  obtain ⟨k2,k3,k4,k5,kb3,kb4,kb5⟩ :=
    blockReturn r0.1 r1.1 r2.1 r3.1 r4.1 r5.1 k6
  have s2 : G2 10 (x 2) 1 (x 3) (b 2) (c 2) := by
    simpa only [k2,k3] using r2
  have s3 : F2 1 (x 3) 3 (x 4) 1 (c 3) := by
    simpa only [k3,k4,kb3] using r3
  have s4 : F2 3 (x 4) 7 (x 5) 1 (c 4) := by
    simpa only [k4,k5,kb4] using r4
  have s5 : F2 7 (x 5) 14 (x 6) 0 (c 5) := by
    simpa only [k5,k6,kb5] using r5
  have kx6 : x 6 = 18 := secondForced s2 s3 s4 s5
  have s6 : G2 14 18 (a 7) (x 7) (b 6) (c 6) := by
    simpa only [k6,kx6] using r6
  obtain ⟨k7,kx7⟩ := nextGrowth s6
  have s7 : F2 5 14 (a 8) (x 8) (b 7) (c 7) := by
    simpa only [k7,kx7] using r7
  have k8 : a 8 = 11 := nextFlat s7
  have g8 : G (a 8) (a 9) (b 8) := r8.1
  have f9 : F (a 9) (a 10) (b 9) := r9.1
  have f10 : F (a 10) (a 11) (b 10) := r10.1
  have f11 : F (a 11) (a 12) (b 11) := r11.1
  rcases g8 with ⟨_,_,_,e9⟩
  rcases f9 with ⟨_,_,e10⟩
  rcases f10 with ⟨_,_,e11⟩
  rcases f11 with ⟨_,_,e12⟩
  have k9 : a 9 = 2 := by omega
  have k12 : 16 ≤ a 12 := by omega
  exact largeHeadTailImpossible k12 r12.1 r13.1 r14.1 r15.1 r16.1

#print axioms forbidden17
end ComplementaryStockClock
