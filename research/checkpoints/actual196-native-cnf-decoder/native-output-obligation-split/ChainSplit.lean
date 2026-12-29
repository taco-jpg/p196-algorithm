import RawAlias
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
open Agent107.FoldedTransducer Agent107.FoldedDFA FinitePrefixCertificate Fusion196.Forward
open Preimage
set_option autoImplicit false
set_option Elab.async false
variable {N K : Nat}
def sameCell (S : DFA N) (u v : Word) : Prop :=
  u.center = v.center ∧ S.run S.start u.pairs = S.run S.start v.pairs
/-- A finite terminal implication witness, allowing explicit aliases of the
same transition/center cell between two physical edges. The alias list is
retained so that a refinement can be told exactly which equalities must split. -/
inductive Chain (S : DFA N) : Word → Word → List (Word × Word) → Prop
  | stop (w : Word) : Chain S w w []
  | more {u x y v : Word} {gaps : List (Word × Word)} :
    sameCell S u x → Link x y → Chain S y v gaps → Chain S u v ((u,x)::gaps)
theorem chain_transport (S : DFA N) (M : DFA K) (hc : Closed M)
    {u v : Word} {gaps : List (Word × Word)} (h : Chain S u v gaps) (hu : M.accepts u)
    (hmerge : ∀ g ∈ gaps, M.run M.start g.1.pairs = M.run M.start g.2.pairs) : M.accepts v := by
  induction h with
  | stop => exact hu
  | @more u x y v gaps he hl _ ih =>
    have hh := hmerge _ List.mem_cons_self
    have hx : M.accepts x := by
      unfold DFA.accepts at hu ⊢
      rw [he.1,hh] at hu
      exact hu
    obtain ⟨L,q,ha,hx',hy'⟩ := hl
    have hy : M.accepts y := by
      rw [←hy']
      apply hc L q ha
      rwa [hx']
    exact ih hy (fun g hg => hmerge g (List.mem_cons_of_mem _ hg))
theorem chain_split_necessary (S : DFA N) (M : DFA K) (hc : Closed M)
    {u v : Word} {gaps : List (Word × Word)} (h : Chain S u v gaps)
    (hu : M.accepts u) (hv : ¬ M.accepts v) :
    ∃ g ∈ gaps, M.run M.start g.1.pairs ≠ M.run M.start g.2.pairs := by
  classical
  apply Classical.byContradiction
  intro hn
  apply hv
  exact chain_transport S M hc h hu (fun g hg => Classical.byContradiction (fun he => hn ⟨g,hg,he⟩))
theorem repair_chain_split (S : DFA N) (M : DFA K) (hc : Closed M) (hs : Safe (image M))
    {u v : Word} {gaps : List (Word × Word)} (h : Chain S u v gaps)
    (hu : M.accepts u) (hv : ¬ learner54.accepts v) :
    ∃ g ∈ gaps, M.run M.start g.1.pairs ≠ M.run M.start g.2.pairs :=
  chain_split_necessary S M hc h hu (fun ht => hv ((learner_maximal M).1 hs _ ht))
theorem actual_first_chain :
    Chain learner54 ⟨[7],some 18⟩ ⟨[10,1],some 16⟩ [(⟨[7],some 18⟩,⟨[5,0],some 18⟩)] :=
  Chain.more ⟨rfl,clash_same_state.symm⟩ clash_link (Chain.stop _)
theorem actual_raw_chain :
    Chain learner54 ⟨[7],some 18⟩ ⟨[3,9,13],none⟩
      [(⟨[7],some 18⟩,⟨[6,7],some 18⟩),(⟨[12,15],some 16⟩,⟨[12,15],some 16⟩)] :=
  Chain.more ⟨rfl,seed_base_alias.symm⟩ raw_first_link
    (Chain.more ⟨rfl,rfl⟩ raw_second_link (Chain.stop _))
#print axioms chain_transport
#print axioms chain_split_necessary
#print axioms repair_chain_split
#print axioms actual_first_chain
#print axioms actual_raw_chain
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
