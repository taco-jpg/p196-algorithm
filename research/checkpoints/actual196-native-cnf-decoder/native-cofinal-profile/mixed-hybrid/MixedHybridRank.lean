import MixedPhysicalPrune
import MixedProfileTrace
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
open Agent107.FoldedDFA NativeVendor Fusion196.Forward FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
variable {N K : Nat}

/-- A common well-founded rank combines individual refined cells with
    old groups. A group is bad iff every physical cofinal source fiber is
    already bad; a refined cell can use a mixed exit into a bad group OR
    an ordinary full exit into another bad refined cell. All dependencies
    must strictly decrease the SAME natural rank. This permits honest
    individual fallback for cycles in the pure quotient group graph. -/
theorem hybrid_cofinal_rank (R : DFA K) (S : DFA N) (f : Fin K → Fin N)
    (hproj : RunProjects R S f) (ir : FinalCell K → Nat) (gr : FinalCell N → Nat) (limit : Nat)
    (hdeny : ∀ x, allowed S (cellProject f x)=false → allowed R x=false)
    (hind : ∀ x, CofinalPhysical R x → ir x<limit →
      allowed R x=false ∨ (∃ y, CofinalLink R x y ∧ ir y<ir x) ∨
      ∃ b, CofinalBetween R S x b ∧ gr b<ir x)
    (hgrp : ∀ b, gr b<limit → allowed S b=false ∨
      ∀ x, CofinalPhysical R x → cellProject f x=b → ir x<gr b) :
    (∀ x, CofinalPhysical R x → ir x<limit → CofinalBad R x) ∧
    (∀ b, gr b<limit → ∀ x, CofinalPhysical R x → cellProject f x=b → CofinalBad R x) := by
  have H : ∀ n : Nat,
      (∀ x, CofinalPhysical R x → ir x=n → n<limit → CofinalBad R x) ∧
      (∀ b, gr b=n → n<limit → ∀ x, CofinalPhysical R x → cellProject f x=b → CofinalBad R x) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      constructor
      · intro x hp hx hn
        rcases hind x hp (by omega) with hd|⟨y,hxy,hlt⟩|⟨b,hxb,hlt⟩
        · exact CofinalBad.denied hd
        · have hy := (cofinal_physical_endpoints R x y hxy).2
          have hlt' : ir y<n := by omega
          exact CofinalBad.prior hxy ((ih _ hlt').1 y hy rfl (by omega))
        · obtain ⟨y,hy,hxy⟩ := cofinal_between_lift R S f hproj x b hxb
          have hy' := (cofinal_physical_endpoints R x y hxy).2
          have hb : gr b<n := by omega
          exact CofinalBad.prior hxy ((ih _ hb).2 b rfl (by omega) y hy' hy)
      · intro b hb hn x hp hx
        rcases hgrp b (by omega) with hd|hl
        · exact CofinalBad.denied (hdeny x (by rw [hx]; exact hd))
        · have hlt := hl x hp hx
          have hlt' : ir x<n := by omega
          exact (ih _ hlt').1 x hp rfl (by omega)
  exact ⟨fun x hx h => (H (ir x)).1 x hx rfl h,
    fun b hb x hx he => (H (gr b)).2 b rfl hb x hx he⟩

#print axioms hybrid_cofinal_rank
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
