import HCFreeBlockActual33
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

/-- ACTUAL 196 orbit at t2 is 1675. Its two literal symmetric
    coefficients are [6,13], and the center is absent. -/
theorem gcActual2_word : actualWord 2=⟨[6,13],none⟩ := by decide +kernel

/-- The swapped literal coefficients are admissible and have the
    same multiset as the actual t2 word, but a true two-link path
    reaches an original finite BadWord. -/
def gcSwap2U : Word := ⟨[13,6],none⟩
def gcSwap2V : Word := ⟨[4,10],some 12⟩
def gcSwap2W : Word := ⟨[9,1],some 6⟩

theorem gcSwap2ReadyU : Ready gcSwap2U := by decide +kernel
theorem gcSwap2ReadyV : Ready gcSwap2V := by decide +kernel
theorem gcSwap2ReadyW : Ready gcSwap2W := by decide +kernel
theorem gcSwap2BadW : FiniteBad gcSwap2W := by decide +kernel

theorem gcSwap2Link1 : Link gcSwap2U gcSwap2V :=
  ⟨width gcSwap2U,columns gcSwap2U,ready_admissible gcSwap2ReadyU,
    ready_fold gcSwap2ReadyU,by decide +kernel⟩

theorem gcSwap2Link2 : Link gcSwap2V gcSwap2W :=
  ⟨width gcSwap2V,columns gcSwap2V,ready_admissible gcSwap2ReadyV,
    ready_fold gcSwap2ReadyV,by decide +kernel⟩

/-- The virtual swapped word is rejected by EVERY original
    hypothetical Closed/Safe/seed DFA, no external observer
    factorization. True Link intermediates match literally. -/
theorem gcSwap2_rejected (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    ¬M.accepts gcSwap2U := by
  intro ha
  have hi := (image_inclusion M).2 ⟨hc,hs⟩
  have hb := hi _ ((exact_image M _).2 (Or.inr ⟨_,ha,gcSwap2Link1⟩))
  have hd := hi _ ((exact_image M _).2 (Or.inr ⟨_,hb,gcSwap2Link2⟩))
  exact ready_bad_rejected M hsafe gcSwap2ReadyW gcSwap2BadW hd

/-- Exact Parikh equivalence, as literal permutation, not merely
    equality of total weight. -/
theorem gcSwap2_perm : List.Perm (actualWord 2).pairs gcSwap2U.pairs := by
  rw [gcActual2_word]
  exact List.Perm.swap 13 6 []

/-- Uniform necessary noncommutativity of two SPECIFIC transitions
    at the original DFA start state. Any hypothetical original
    Closed/Safe/seed DFA must distinguish the ACTUAL [6,13] from
    the same-multiset true rejected [13,6] at the identical center. -/
theorem original_6_13_noncommute_at_start (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    M.step (M.step M.start 6) 13≠M.step (M.step M.start 13) 6 := by
  intro he
  have ha := actual_accepts_every M hc hs 2
  rw [gcActual2_word] at ha
  change M.final (M.step (M.step M.start 6) 13) none=true at ha
  rw [he] at ha
  exact gcSwap2_rejected M hc hsafe hs ha

/-- Excludes every commutative original transition action over the
    actual coefficient alphabet, with arbitrary state count and
    no invertibility, group, modulus, or HC-factorization premise.
    This does NOT exclude arbitrary NONcommuting DFAs. -/
theorem no_original_commutative_action (M : DFA J)
    (hcomm : ∀ (s : Fin J) (q r : Nat), q<19 → r<19 →
      M.step (M.step s q) r=M.step (M.step s r) q) :
    Closed M → Safe M → ¬M.accepts ⟨[7],some 18⟩ := by
  intro hc hsafe hs
  exact original_6_13_noncommute_at_start M hc hsafe hs (hcomm M.start 6 13 (by decide) (by decide))

#print axioms gcActual2_word
#print axioms gcSwap2U
#print axioms gcSwap2V
#print axioms gcSwap2W
#print axioms gcSwap2ReadyU
#print axioms gcSwap2ReadyV
#print axioms gcSwap2ReadyW
#print axioms gcSwap2BadW
#print axioms gcSwap2Link1
#print axioms gcSwap2Link2
#print axioms gcSwap2_rejected
#print axioms gcSwap2_perm
#print axioms original_6_13_noncommute_at_start
#print axioms no_original_commutative_action
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
