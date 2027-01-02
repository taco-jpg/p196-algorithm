import Lean

/- Uncompiled draft for the local decoder and three-bit branching bound.
   Physical word assembly and divisibility arguments are in README. -/
namespace FGBinaryTargetLanguage

def edge (u v a b x m : Nat) : Prop :=
  (u=0 ∧ v=0 ∧ a=0 ∧ b=0 ∧ x=0 ∧ m=0) ∨
  (u=0 ∧ v=0 ∧ a=0 ∧ b=1 ∧ x=5 ∧ m=1) ∨
  (u=0 ∧ v=1 ∧ a=1 ∧ b=0 ∧ x=10 ∧ m=0) ∨
  (u=0 ∧ v=1 ∧ a=1 ∧ b=1 ∧ x=15 ∧ m=1) ∨
  (u=1 ∧ v=1 ∧ a=1 ∧ b=1 ∧ x=9 ∧ m=0) ∨
  (u=1 ∧ v=1 ∧ a=1 ∧ b=0 ∧ x=15 ∧ m=1) ∨
  (u=1 ∧ v=0 ∧ a=0 ∧ b=0 ∧ x=5 ∧ m=1)

set_option maxHeartbeats 0 in
theorem decoder_iff (u v a b x m : Nat)
    (hu:u≤1) (hv:v≤1) (ha:a≤1) (hb:b≤1)
    (hx:x≤18) (hm:m≤1) :
    ((x+u)/10=a ∧ (x+b)/10=v ∧
      (x+u)%10+(x+b)%10=11*m) ↔ edge u v a b x m := by
  unfold edge
  omega

theorem center_iff (u v x : Nat) (hu:u≤1) (hv:v≤1)
    (hx:x≤18) (he:x%2=0) :
    ((x+u)/10=v ∧ (x+u)%10=0) ↔
      (u=0 ∧ v=0 ∧ x=0) ∨ (u=0 ∧ v=1 ∧ x=10) := by
  omega

theorem parity_transport (u v a b x m : Nat)
    (h:edge u v a b x m) :
    (a+b)%2=(u+v+m)%2 := by
  unfold edge at h
  omega

structure Counts where
  s00 : Nat
  s01 : Nat
  s11 : Nat
  s10 : Nat

def transfer (x : Counts) : Counts :=
  ⟨x.s00+x.s01,x.s10+x.s11,x.s11+x.s10,x.s00⟩

theorem three_bit_bound (x : Counts) (B : Nat)
    (h0:x.s00≤B) (h1:x.s01≤B) (h2:x.s11≤B) (h3:x.s10≤B) :
    let y := transfer (transfer (transfer x))
    y.s00≤7*B ∧ y.s01≤7*B ∧ y.s11≤7*B ∧ y.s10≤7*B := by
  simp only [transfer]
  omega

theorem direct_prefix_100_impossible
    (a b c d e f x y z : Nat)
    (h1:edge 0 0 a b x 1)
    (h2:edge a b c d y 0)
    (h3:edge c d e f z 0) : False := by
  unfold edge at *
  omega

end FGBinaryTargetLanguage
