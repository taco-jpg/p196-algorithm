import Std

/-! Source-only draft for the all-period saturated scalar-cap obstruction.
These are exact decimal cell equations, not replacement definitions of the
original reverse-add map. The physical-column adapter must supply every
equation. No time period, spatial graph enumeration, or inverse uniqueness
is assumed. Native Lean verification is pending. -/
namespace P196.OriginalMotifSaturatedInverseCells
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem inverse_pair_arithmetic
    (k a0 b0 a1 b1 a2 l0 l1 u h0 h1 D : Nat)
    (hk : k ≤ 1)
    (ha0 : a0 ≤ 9) (hb0 : b0 ≤ 9)
    (ha1 : a1 ≤ 9) (hb1 : b1 ≤ 9) (ha2 : a2 ≤ 9)
    (hl0 : l0 ≤ 1) (hl1 : l1 ≤ 1) (hu : u ≤ 1)
    (he0 : a1 + 10*k = a0+b0+l0)
    (he1 : b1 + 10*h0 = a0+b0+k)
    (ho0 : a2 + 10*u = a1+b1+l1)
    (ho1 : D + 10*h1 = a1+b1+(1-k))
    (hD : D+u = 4+2*k) :
    a0+b0 = 1+11*k+5*u ∧
      a1+b1 = 3+3*k+9*u ∧
      l0+u = 1 ∧ h0 = k ∧ h1 = u ∧
      a2+u = 3+3*k+l1 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

/-- The two families are k=0 and k=1. Only the odd low-carry stream is
free. The stored digit is the high output at the growth phase. -/
def InverseFamily (k : Nat) (l h D : Nat → Nat) : Prop :=
  ∀ r : Nat,
    l (2*r) = k ∧ h (2*r) = k ∧
      h (2*r+1) = 1-k ∧ D r+l (2*r+1) = 4+2*k

/-- Every actual outward spatial preimage of either inner family is
in the same family after discarding one flat/growth pair. This permits
arbitrary temporal strings; it does not assert inverse uniqueness or a
shorter period. Repeated outward extension loses only two clocks per cut. -/
theorem inverse_family_tail
    (k : Nat) (a b lo ho li hi D : Nat → Nat)
    (hk : k ≤ 1)
    (ha : ∀ t, a t ≤ 9) (hb : ∀ t, b t ≤ 9)
    (hlo : ∀ t, lo t ≤ 1) (hli : ∀ t, li t ≤ 1)
    (hf : InverseFamily k li hi D)
    (he0 : ∀ r, a (2*r+1)+10*li (2*r) =
      a (2*r)+b (2*r)+lo (2*r))
    (he1 : ∀ r, b (2*r+1)+10*ho (2*r) =
      a (2*r)+b (2*r)+hi (2*r))
    (ho0 : ∀ r, a (2*r+2)+10*li (2*r+1) =
      a (2*r+1)+b (2*r+1)+lo (2*r+1))
    (ho1 : ∀ r, D r+10*ho (2*r+1) =
      a (2*r+1)+b (2*r+1)+hi (2*r+1)) :
    InverseFamily k (fun t => lo (t+2)) (fun t => ho (t+2))
      (fun r => b (2*r+4)) := by
  have hp : ∀ r : Nat,
      a (2*r)+b (2*r) = 1+11*k+5*li (2*r+1) ∧
      a (2*r+1)+b (2*r+1) = 3+3*k+9*li (2*r+1) ∧
      lo (2*r)+li (2*r+1) = 1 ∧
      ho (2*r) = k ∧ ho (2*r+1) = li (2*r+1) ∧
      a (2*r+2)+li (2*r+1) = 3+3*k+lo (2*r+1) := by
    intro r
    rcases hf r with ⟨hle,hhe,hho,hD⟩
    exact inverse_pair_arithmetic k
      (a (2*r)) (b (2*r)) (a (2*r+1)) (b (2*r+1))
      (a (2*r+2)) (lo (2*r)) (lo (2*r+1)) (li (2*r+1))
      (ho (2*r)) (ho (2*r+1)) (D r)
      hk (ha _) (hb _) (ha _) (hb _) (ha _)
      (hlo _) (hlo _) (hli _)
      (by simpa only [hle] using he0 r)
      (by simpa only [hhe] using he1 r)
      (ho0 r) (by simpa only [hho] using ho1 r) hD
  have forced : ∀ r : Nat, li (2*(r+1)+1)+k = 1 := by
    intro r
    have hc := (hp r).2.2.2.2.2
    have hn := (hp (r+1)).1
    have hidx : a (2*r+2) = a (2*(r+1)) :=
      congrArg a (by omega)
    rw [hidx] at hc
    have hu := hli (2*r+1)
    have hv := hli (2*(r+1)+1)
    have hl := hlo (2*r+1)
    have hab := ha (2*(r+1))
    have hbb := hb (2*(r+1))
    omega
  intro r
  rcases hp (r+1) with ⟨_,_,hl,hhe,hho,haNext⟩
  have hu := forced r
  have hv : li (2*(r+2)+1)+k = 1 := by
    simpa only [show r+1+1 = r+2 by omega] using forced (r+1)
  have hq := (hp (r+2)).1
  have hai : a (2*(r+2)) = a (2*(r+1)+2) :=
    congrArg a (by omega)
  have hbi : b (2*(r+2)) = b (2*(r+1)+2) :=
    congrArg b (by omega)
  rw [hai,hbi] at hq
  have result :
      lo (2*(r+1)) = k ∧ ho (2*(r+1)) = k ∧
      ho (2*(r+1)+1) = 1-k ∧
      b (2*(r+1)+2)+lo (2*(r+1)+1) = 4+2*k := by
    refine ⟨by omega,hhe,by omega,by omega⟩
  simpa only [Nat.mul_add,Nat.mul_one,Nat.add_assoc] using result

/-- The actual outer endpoint has zero incoming low carry and leading
digit one after growth. Neither inverse family can reach that endpoint. -/
theorem inverse_family_outer_contradiction
    (k : Nat) (l h D : Nat → Nat)
    (hf : InverseFamily k l h D)
    (hl : ∀ t, l t = 0) (hD : ∀ r, D r = 1) :
    False := by
  have h := hf 0
  have h0 := hl 0
  have h1 := hl 1
  have hd := hD 0
  dsimp only at h
  omega

#print axioms InverseFamily
#print axioms inverse_family_tail
#print axioms inverse_family_outer_contradiction
end P196.OriginalMotifSaturatedInverseCells
