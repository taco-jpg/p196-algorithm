import P196.Boundaries.PeriodicCaps.PeriodicCapReturn.LeftFiveHead
import P196.Boundaries.Seam228.SpatialThreeBulk.RootPin

/-! Root domains for the complete 684-edge cap constructor. The existing
closing-seam pin and checked four-edge head argument are reused unchanged.
The intermediate cap rows are independent; only their prescribed bulk clock
reduces modulo 228. No finite search result is a proof premise. -/
namespace PeriodicCapReturn.RootDomain
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N228SpatialThreeBulk PeriodicCapGluing
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem root_tail684 (s : Nat) (hs : s<3) (P : Nat → List Nat)
    (Z : List Nat) (x : Nat) (hz : P 0=Z++[x])
    (h : LeftCaps 684 (fun t=>tile t s) P) :
    x=cell 0 (s+2) := by
  have hp := h 683 (by decide)
  have hr := h 0 (by decide)
  change Accept (leftFrameAt 227 s) (P 683++word 227 s)
    (P 0++word 0 s) at hp
  change Accept (leftFrameAt 0 s) (P 0++word 0 s)
    (P 1++word 1 s) at hr
  rw [hz] at hp hr
  exact (RootPin.accepted_root_pin s hs (P 683) Z (P 1) x hp hr).1

theorem root_head684 (s a : Nat) (P : Nat → List Nat)
    (A : List Nat) (hz : P 0=a::A)
    (h : LeftCaps 684 (fun t=>tile t s) P) :
    a=8 ∨ a=17 ∨ a=18 := by
  have nonempty (t : Nat) : P t++word t s≠[] := by
    intro he
    have hl := congrArg List.length he
    have hlen : (word t s).length=3 := rfl
    simp only [List.length_append,hlen,List.length_nil] at hl
    omega
  obtain ⟨a1,A1,hform1⟩ := List.exists_cons_of_ne_nil (nonempty 1)
  obtain ⟨a2,A2,hform2⟩ := List.exists_cons_of_ne_nil (nonempty 2)
  obtain ⟨a3,A3,hform3⟩ := List.exists_cons_of_ne_nil (nonempty 3)
  have e0 := h 0 (by decide)
  have e1 := h 1 (by decide)
  have e2 := h 2 (by decide)
  have e3 := h 3 (by decide)
  change Accept (leftFrameAt 0 s) (P 0++word 0 s)
    (P 1++word 1 s) at e0
  change Accept (leftFrameAt 1 s) (P 1++word 1 s)
    (P 2++word 2 s) at e1
  change Accept (leftFrameAt 2 s) (P 2++word 2 s)
    (P 3++word 3 s) at e2
  change Accept (leftFrameAt 3 s) (P 3++word 3 s)
    (P 4++word 4 s) at e3
  rw [hz,hform1] at e0
  rw [hform1,hform2] at e1
  rw [hform2,hform3] at e2
  rw [hform3] at e3
  exact LeftFiveHead.left_first_four_head_cases (fun t=>tile t s)
    a a1 a2 a3 (A++word 0 s) A1 A2 A3 (P 4++word 4 s) e0 e1 e2 e3

/-- Every root of width at least two has one of three heads, the pinned
tail, and bounded middle coefficients. There is no upper width bound. -/
theorem root_domain684 (s a x : Nat) (hs : s<3) (P : Nat → List Nat)
    (M : List Nat) (hz : P 0=a::(M++[x]))
    (h : LeftCaps 684 (fun t=>tile t s) P) :
    (a=8 ∨ a=17 ∨ a=18) ∧ x=cell 0 (s+2) ∧ (∀ c∈M, c≤18) := by
  refine ⟨root_head684 s a P (M++[x]) hz h,?_,?_⟩
  · apply root_tail684 s hs P (a::M) x
      (by simpa only [List.cons_append] using hz) h
  · intro c hc
    have hb := (h 0 (by decide)).1
    apply hb c
    rw [hz]
    exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ hc))

#print axioms root_tail684
#print axioms root_head684
#print axioms root_domain684
end PeriodicCapReturn.RootDomain
