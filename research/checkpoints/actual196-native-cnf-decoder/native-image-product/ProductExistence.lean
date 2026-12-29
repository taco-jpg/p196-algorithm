import ProductCounter
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.ProductTest
open Agent107.FoldedDFA FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
variable {N : Nat}
theorem closed_safe_passes_sparseRepair (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7],some 18⟩) : checkSparseRepair M = true := by
  rw [checkSparseRepair_eq,checkRepair_iff]
  exact ⟨hc,hseed,image_safe M ((image_inclusion M).2 ⟨hc,hseed⟩) hs⟩
theorem sparseRepair_exists_iff :
    (∃ N, ∃ M : DFA N, checkSparseRepair M = true) ↔
      ∃ N, ∃ M : DFA N, Closed M ∧ Safe M ∧ M.accepts ⟨[7],some 18⟩ := by
  constructor
  · rintro ⟨N,M,h⟩
    rw [checkSparseRepair_eq,checkRepair_iff] at h
    have hi := (image_inclusion M).2 ⟨h.1,h.2.1⟩
    exact ⟨count N,image M,(image_closed M).2 (image_mono hi),h.2.2,seed_image M⟩
  · rintro ⟨N,M,hc,hs,hseed⟩
    exact ⟨N,M,closed_safe_passes_sparseRepair M hc hs hseed⟩
theorem sparseRepair_pair_cert (M : DFA N) (xs : List (Cell N N)) (ys : List (Cell N 4))
    (hx : checkCert M M xs = true) (hy : checkCert M safeMonitor ys = true) :
    Lychrel196.Decimal196Conjecture := by
  apply checkSparseRepair_decimal M
  exact Bool.and_eq_true_iff.mpr ⟨(checkSparse_iff M M).2 (checkCert_sound M M xs hx),
    (checkSparse_iff M safeMonitor).2 (checkCert_sound M safeMonitor ys hy)⟩
#print axioms closed_safe_passes_sparseRepair
#print axioms sparseRepair_exists_iff
#print axioms sparseRepair_pair_cert
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.ProductTest
