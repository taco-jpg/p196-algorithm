import Head1FullData
import MixedPhysicalPrune
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem full_head_step_nonzero : ∀ (a : Fin 29) (q : Fin 19), fullHead29.step a q.val≠0 := by decide +kernel

theorem full_head_special_predecessor : ∀ (a : Fin 29) (q : Fin 19), a≠0 →
    (fullHead29.step a q.val=3 ∨ fullHead29.step a q.val=5 ∨ fullHead29.step a q.val=6) → q.val=9 := by decide +kernel

theorem compact_nine_not_missing : ∀ a : Fin 223, compact.step a 9≠3 ∧ compact.step a 9≠5 := by decide +kernel

theorem full_head_run_nonzero_from (a : Fin 29) (xs : List Nat) (ha : a≠0)
    (hxs : ∀ q∈xs, q<19) : fullHead29.run a xs≠0 := by
  induction xs generalizing a with
  | nil => exact ha
  | cons q qs ih =>
    rw [DFA.run_cons]
    exact ih _ (full_head_step_nonzero a ⟨q,hxs q (by simp)⟩) (fun r hr => hxs r (by simp [hr]))

theorem full_head_nonempty_run (xs : List Nat) (hl : 0<xs.length) (hxs : ∀ q∈xs, q<19) :
    fullHead29.run fullHead29.start xs≠0 := by
  cases xs with
  | nil => simp at hl
  | cons q qs =>
    rw [DFA.run_cons]
    exact full_head_run_nonzero_from _ _ (full_head_step_nonzero _ ⟨q,hxs q (by simp)⟩) (fun r hr => hxs r (by simp [hr]))

theorem exists_append_last {A : Type} (xs : List A) (hx : xs≠[]) : ∃ pre q, xs=pre++[q] := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases h : xs with
    | nil => exact ⟨[],x,rfl⟩
    | cons y ys =>
      obtain ⟨pre,q,hr⟩ := ih (by rw [h]; simp)
      rw [h] at hr
      exact ⟨x::pre,q,by simp [hr]⟩

/-- Three missing physical profile fibers are transient at length≤1.
    This directly excludes all 33 terminal cells, including the 18
    formerly unclassified in the scalar rank diagnostic. -/
theorem full_head_not_missing_long (xs : List Nat) (hL : 2≤xs.length) (hxs : ∀ q∈xs, q<19) :
    ¬ ((compact.run compact.start xs=3 ∧ (fullHead29.run fullHead29.start xs=3 ∨ fullHead29.run fullHead29.start xs=5)) ∨
      (compact.run compact.start xs=5 ∧ fullHead29.run fullHead29.start xs=6)) := by
  obtain ⟨pre,q,rfl⟩ := exists_append_last xs (by intro h; rw [h] at hL; simp at hL)
  have hp : 0<pre.length := by simp at hL; omega
  have hq : q<19 := hxs q (by simp)
  have hpre : ∀ r∈pre, r<19 := fun r hr => hxs r (by simp [hr])
  have h0 := full_head_nonempty_run pre hp hpre
  rw [DFA.run_append,DFA.run_append]
  change ¬ ((compact.step (compact.run compact.start pre) q=3 ∧
      (fullHead29.step (fullHead29.run fullHead29.start pre) q=3 ∨ fullHead29.step (fullHead29.run fullHead29.start pre) q=5)) ∨
      compact.step (compact.run compact.start pre) q=5 ∧ fullHead29.step (fullHead29.run fullHead29.start pre) q=6)
  intro h
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · have h9 := full_head_special_predecessor _ ⟨q,hq⟩ h0 (hb.elim Or.inl (fun h => Or.inr (Or.inl h)))
    change q=9 at h9
    rw [h9] at ha
    exact (compact_nine_not_missing _).1 ha
  · have h9 := full_head_special_predecessor _ ⟨q,hq⟩ h0 (Or.inr (Or.inr hb))
    change q=9 at h9
    rw [h9] at ha
    exact (compact_nine_not_missing _).2 ha

theorem full_head_missing_cells_not_cofinal (a : Fin 223) (b : Fin 29) (z : Fin 11)
    (h : (a=3 ∧ (b=3 ∨ b=5)) ∨ (a=5 ∧ b=6)) :
    ¬ CofinalPhysical (join compact fullHead29) (pack a b,z) := by
  intro hc
  obtain ⟨u,v,hl,hu,hstate,_⟩ := hc 2
  have he := congrArg (unpack fullHead29.positive) hstate
  rw [join_start,join_run,unpack_pack,unpack_pack] at he
  have ha : compact.run compact.start u.pairs=a := congrArg Prod.fst he
  have hb : fullHead29.run fullHead29.start u.pairs=b := congrArg Prod.snd he
  exact full_head_not_missing_long u.pairs hu (link_source_alphabet hl) (by rw [ha,hb]; exact h)

#print axioms full_head_step_nonzero
#print axioms full_head_special_predecessor
#print axioms compact_nine_not_missing
#print axioms full_head_run_nonzero_from
#print axioms full_head_nonempty_run
#print axioms exists_append_last
#print axioms full_head_not_missing_long
#print axioms full_head_missing_cells_not_cofinal
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
