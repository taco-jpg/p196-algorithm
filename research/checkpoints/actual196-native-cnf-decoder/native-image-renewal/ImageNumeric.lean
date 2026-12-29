import ImageActual
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal
open Agent107.FoldedTransducer Agent107.FoldedDFA FinitePrefixCertificate Fusion196.Forward
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
def seedDigits (i : Nat) : Nat := if i=0 then 6 else if i=1 then 9 else 1
theorem seed_can : Canonical 196 seedDigits 3 := by
  refine ⟨by decide,?_,by decide,by decide +kernel⟩
  intro i hi
  have h : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases h with rfl|rfl|rfl <;> decide
theorem seed_rep (i : Nat) (hi : i<3) : columnSum seedDigits 3 i = seedCols i := by
  have h : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases h with rfl|rfl|rfl <;> decide
theorem orbit_represented (t : Nat) : ∃ d, Canonical (orbit 196 t) d (actualState t).1 ∧
    ∀ i, i < (actualState t).1 → columnSum d (actualState t).1 i = (actualState t).2 i := by
  induction t with
  | zero => exact ⟨seedDigits,seed_can,seed_rep⟩
  | succ t ih =>
    obtain ⟨d,hc,hr⟩ := ih
    exact representation_next _ d _ _ hc hr
theorem actual_rank (t : Nat) : rank (actualWord t) = orbit 196 (t+1) := by
  obtain ⟨d,hc,hr⟩ := orbit_represented t
  unfold actualWord
  rw [rank_fold _ _ (actual_admissible t).2.2.2.1]
  exact (step_eq_word_value _ d _ _ hc hr).symm
theorem exact_iterate_membership {N : Nat} (M : DFA N)
    (h : Closed M) (hs : M.accepts ⟨[7],some 18⟩) (w : Word) :
    (iterImage M (rank w+1)).accepts w ↔ ∃ t, actualWord t = w := by
  exact (rank_stabilizes M (fun _ => reach_preserved ((image_inclusion M).2 ⟨h,hs⟩))
    (rank w+1) w (by omega)).trans (reach_actual w)
#print axioms seed_can
#print axioms seed_rep
#print axioms orbit_represented
#print axioms actual_rank
#print axioms exact_iterate_membership
end Agent104.DFASafety.NativeCNF.Reverse.Renewal
