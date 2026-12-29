import MixedHybridRank
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
open Agent107.FoldedDFA NativeVendor Fusion196.Forward FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
variable {N K : Nat}

theorem cofinal_forget_target (R : DFA K) (S : DFA N) (f : Fin K → Fin N)
    (h : RunProjects R S f) (x y : FinalCell K) (he : CofinalLink R x y) :
    CofinalBetween R S x (cellProject f y) := by
  intro B
  obtain ⟨u,v,hl,hu,hv,hx,hcx,hy,hcy⟩ := he B
  refine ⟨u,v,hl,hu,hv,hx,hcx,?_,hcy⟩
  rw [←h v.pairs,hy]
  rfl

/-- Reuse an already checked old cofinal witness without computing new
    joint nodes, if the source old cell has exactly one physically cofinal
    refined fiber after (for example) center/length pruning. Prefix-state
    uniqueness is NOT required; only physically cofinal terminal fibers. -/
theorem cofinal_unique_physical_source (R : DFA K) (S : DFA N) (f : Fin K → Fin N)
    (hp : RunProjects R S f) (x : FinalCell K) (b : FinalCell N)
    (hunique : ∀ y, CofinalPhysical R y → cellProject f y=cellProject f x → y=x)
    (he : CofinalLink S (cellProject f x) b) : CofinalBetween R S x b := by
  obtain ⟨u,v,hu,hv,huv⟩ := cofinal_refinement_lift R S f hp _ _ he
  have hux := hunique u (cofinal_physical_endpoints R u v huv).1 hu
  subst u
  have h := cofinal_forget_target R S f hp x v huv
  rwa [hv] at h

#print axioms cofinal_forget_target
#print axioms cofinal_unique_physical_source
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
