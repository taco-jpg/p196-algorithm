import P196.UniformCapLeftTailDynamics.Basic
import P196.UniformCapLeftTailDynamics.Arithmetic

/-! Retained optional adapter from three recursive normalization windows,
with shared intermediate coefficient words, to the existing arithmetic pin.
RefinedPins proves the physical 38-phase application directly from Adapter
and Arithmetic; it does not depend on this module. The statement here has
raw-window hypotheses and also exposes the original source residue, so it
is not literally the same theorem as that returning-cap specialization. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing.LeftTail

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem six_reset (u : Nat) (hu : Six u) :
    u/10≤1 ∧ ∀ b, b≤1 → (u+b)/10=u/10 := by
  have hc : u/10≤1 := by
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine ⟨hc,?_⟩
  intro b hb
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem three_bulk_phases (u : Nat) (hu : u=4 ∨ u=14) :
    Six u ∧ Six (nextBulk u) ∧ Six (nextBulk (nextBulk u)) := by
  rcases hu with rfl|rfl <;> unfold Six nextBulk <;> decide

/-- Complete adjacent normalization windows force two exact bulk tails.
The same intermediate prefix Q supplies the low carry used in the second
edge; it is not an independent free boundary bit. The third window supplies
the existing shifted-collar residue theorem. -/
theorem shifted_three_window_pin
    (P Q R T : List Nat) (u x x' x'' l0 l1 l2 p q r : Nat)
    (hu : u=4 ∨ u=14) (hx : x≤18) (hx' : x'≤18) (hx'' : x''≤18)
    (hl0 : l0≤1) (hl1 : l1≤1) (hl2 : l2≤1)
    (hP : ∀ y∈P, y≤18) (hQ : ∀ y∈Q, y≤18) (hR : ∀ y∈R, y≤18)
    (h0 : window (P++[x,u,u]) l0 (u/10) [(u+u/10)%10] [p] [] =
      q::(Q++[x',nextBulk u,nextBulk u]))
    (h1 : window (Q++[x',nextBulk u,nextBulk u]) l1 (nextBulk u/10)
      [(nextBulk u+nextBulk u/10)%10] [] [(nextBulk u+nextBulk u/10)%10] =
      R++[x'',nextBulk (nextBulk u),nextBulk (nextBulk u),nextBulk (nextBulk u)])
    (h2 : window (R++[x'',nextBulk (nextBulk u),nextBulk (nextBulk u)])
      l2 (nextBulk (nextBulk u)/10)
      [(nextBulk (nextBulk u)+nextBulk (nextBulk u)/10)%10] [r] [] =
      T++List.replicate 3 (nextBulk (nextBulk (nextBulk u)))) :
    x'=nextBulk u ∧ x''=nextBulk (nextBulk u) ∧
    exitCarry Q l1=nextBulk u/10 ∧ x%9=u%9 ∧ x≠9 := by
  obtain ⟨hu0,hu1,hu2⟩ := three_bulk_phases u hu
  obtain ⟨hc0,hr0⟩ := six_reset u hu0
  obtain ⟨hc1,hr1⟩ := six_reset (nextBulk u) hu1
  have e0 := shifted_moving_tail P Q u x l0 (u/10) ((u+u/10)%10)
    p q x' hx hl0 hc0 hP hr0 rfl
    (by simpa only [nextBulk,Nat.two_mul] using h0)
  have e1 := unshifted_stationary_tail Q R (nextBulk u) x' l1
    (nextBulk u/10) ((nextBulk u+nextBulk u/10)%10) x''
    hx' hl1 hc1 hQ hr1 rfl
    (by simpa only [nextBulk,Nat.two_mul] using h1)
  have hc := unshifted_left_tail Q (R++[x'']) (nextBulk u) x' l1 hu1 hx' hl1 hQ
    (by simpa only [nextBulk,List.replicate_succ,List.replicate_zero,
      List.append_nil,List.cons_append,List.nil_append,List.append_assoc] using h1)
  have hm := shifted_left_tail R T (nextBulk (nextBulk u)) x'' l2 r hu2 hx'' hl2 hR
    (by simpa only [nextBulk] using h2)
  exact shifted_three_edge_pin u x (exitCarry P l0) (exitCarry Q l1) x' x''
    hu hx (exit_bound P l0 hl0 hP) (exit_bound Q l1 hl1 hQ) e0 e1 hc hm.1

#print axioms shifted_three_window_pin
end UniformCapLeftTailDynamics
