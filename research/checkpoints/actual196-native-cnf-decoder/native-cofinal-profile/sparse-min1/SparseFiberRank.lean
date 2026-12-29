import ProfileActual
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
open Agent107.FoldedDFA Agent107.FoldedTransducer Agent107.FoldedDFA.Encoding
open NativeVendor Fusion196.Forward FinitePrefixCertificate Preimage
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
variable {N K J : Nat}

def RealizedCell (R : DFA K) (x : FinalCell K) : Prop :=
  ∃ xs : List Nat, R.run R.start xs=x.1

theorem cofinal_realized (R : DFA K) (x y : FinalCell K) (h : CofinalLink R x y) :
    RealizedCell R x ∧ RealizedCell R y := by
  obtain ⟨u,v,_,_,_,hu,_,hv,_⟩ := h 0
  exact ⟨⟨u.pairs,hu⟩,⟨v.pairs,hv⟩⟩

/-- Reuse an arbitrary old rank proof after a finite-profile refinement:
    only genuinely split reachable fibers need NEW complete bad chains.
    Every other edge lifts by finite cofinal partition and source uniqueness.
    The special bad paths can rise in the old rank, so this is strictly more
    flexible than assuming every new edge descends the same old rank. -/
theorem sparse_fiber_rank_lift (R : DFA K) (S : DFA N) (f : Fin K → Fin N)
    (hproj : RunProjects R S f) (r : FinalCell N → Nat) (limit : Nat)
    (hr : ∀ a, r a<limit → allowed S a=false ∨ ∃ b, CofinalLink S a b ∧ r b<r a)
    (hdeny : ∀ x, allowed S (cellProject f x)=false → allowed R x=false)
    (Special : FinalCell K → Prop)
    (hspecial : ∀ x, RealizedCell R x → Special x → CofinalBad R x)
    (hunique : ∀ x y, RealizedCell R x → RealizedCell R y → ¬ Special x →
      cellProject f x=cellProject f y → x=y) :
    ∀ x, RealizedCell R x → r (cellProject f x)<limit → CofinalBad R x := by
  classical
  have H : ∀ n : Nat, ∀ x, r (cellProject f x)=n → n<limit → RealizedCell R x → CofinalBad R x := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hx hn hreal
      by_cases hs : Special x
      · exact hspecial x hreal hs
      · rcases hr (cellProject f x) (by omega) with hd|⟨b,he,hlt⟩
        · exact CofinalBad.denied (hdeny x hd)
        · obtain ⟨u,v,hu,hv,huv⟩ := cofinal_refinement_lift R S f hproj _ _ he
          have hreal' := cofinal_realized R u v huv
          have hxu := hunique x u hreal hreal'.1 hs hu.symm
          subst u
          have hn' : r (cellProject f v)<n := by rw [hv,←hx]; exact hlt
          exact CofinalBad.prior huv (ih _ hn' v rfl (by omega) hreal'.2)
  intro x hx hrx
  exact H _ x rfl hrx hx

theorem join_projects (S : DFA N) (P : DFA K) :
    RunProjects (join S P) S (fun a => (unpack P.positive a).1) := by
  intro xs
  rw [join_start,join_run]
  exact congrArg Prod.fst (unpack_pack P.positive (S.run S.start xs) (P.run P.start xs))

theorem join_denial (S : DFA N) (P : DFA K) (x : FinalCell (N*K))
    (h : allowed S (cellProject (fun a => (unpack P.positive a).1) x)=false) :
    allowed (join S P) x=false := h

#print axioms cofinal_realized
#print axioms sparse_fiber_rank_lift
#print axioms join_projects
#print axioms join_denial
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
