import P196.FoldedDFAMonitor.NativeRefinements.GenericLengthModuloMemory0001

/-! A new specialization of the existing generic length register for the six
saved aliases of current398 batch9. The new coordinate is (old state, length
modulo five), preserving every old distinction, including length modulo three.
No new generic clock induction is introduced. Copying finals preserves the
old language; a successful new invariant still requires a new final labeling.

The final six physical links provide a separate finite negative certificate.
The accepted-side premise below is explicit: intermediate abstract Horn words
are not asserted to lie on the original 196 trajectory. Source UNCOMPILED. -/
namespace Agent104.DFASafety.NativeRefinements.LengthFive398Refinement0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open Agent104.DFASafety.NativeRefinements.GenericLengthModuloMemory0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
variable {N : Nat}

def withExtraLengthFive (M : DFA N) : DFA (N * 5) :=
  withLengthMod 5 (by decide) M

theorem capacity_exact_and_Number_safe :
    1198062178275840 * 5 = 5990310891379200 ∧
    5990310891379200 < 9007199254740992 ∧
    9007199254740992 ≤ 5990310891379200 * 11 := by
  decide +kernel

def savedAliasPairs : List (List Nat × List Nat) :=
  [([8, 8, 13, 9, 14, 14, 14, 3, 11, 6, 8, 8, 17, 0, 10, 2, 11, 11, 2, 14, 4, 18, 9], [8, 8, 3, 5, 10, 11, 4, 2, 6, 11, 16, 4, 6, 9, 12, 18, 9]),
   ([13, 1, 14, 17, 17, 16, 17, 10, 9, 7, 4, 4, 15, 10, 8, 1, 4, 16, 4], [13, 1, 14, 17, 17, 16, 17, 10, 9, 7, 4, 4, 4]),
   ([8, 9, 4, 6, 6, 5, 7, 11, 9, 10, 10, 8, 6, 2, 5, 7], [8, 9, 3, 4, 8, 8, 14, 2, 5, 7]),
   ([7, 16, 15, 13, 17, 7, 12, 6, 5, 5, 8, 12, 10, 5, 6, 14], [7, 16, 17, 16, 13, 9, 4, 6, 8, 9, 17, 7, 12, 6, 5, 5, 8, 12, 10, 5, 6, 14]),
   ([4, 5, 5, 10, 12, 12, 5, 16, 8, 10, 10, 7, 8, 11, 9, 6, 14, 15, 10, 10, 9, 11, 8], [4, 5, 5, 10, 12, 12, 5, 16, 7, 6, 6, 7, 10, 10, 9, 11, 8]),
   ([8, 9, 3, 4, 8, 8, 7, 14, 15, 11, 11, 8, 9, 16, 11, 7, 5, 0, 8], [8, 9, 0, 15, 5, 0, 8])]

theorem saved_alias_lengths_checked :
    savedAliasPairs.all (fun p => decide (p.1.length % 5 ≠ p.2.length % 5)) =
      true := by
  decide +kernel

theorem current_aliases_separated (M : DFA N) (xs ys : List Nat)
    (hmem : (xs, ys) ∈ savedAliasPairs) :
    (withExtraLengthFive M).run (withExtraLengthFive M).start xs ≠
      (withExtraLengthFive M).run (withExtraLengthFive M).start ys := by
  apply lengths_distinguish (m := 5) (by decide) M
  exact of_decide_eq_true (List.all_eq_true.mp saved_alias_lengths_checked
    (xs, ys) hmem)

def acceptedSide : Word := ⟨[8, 9, 3, 4, 8, 8, 7, 14, 15, 11, 11, 8, 9, 16, 11, 7, 5, 0, 8], some 16⟩
def negativeInput : Word := ⟨[8, 9, 0, 15, 5, 0, 8], some 16⟩
def negativeTail : List Word :=
  [⟨[16, 18, 1, 10, 11, 0, 17], some 12⟩,
   ⟨[7, 16, 10, 2, 3, 2, 8, 11], none⟩,
   ⟨[15, 13, 1, 5, 6, 4, 17, 3], none⟩,
   ⟨[6, 10, 5, 6, 11, 10, 12, 11], some 6⟩,
   ⟨[13, 0, 11, 13, 3, 2, 6, 3], some 14⟩,
   ⟨[4, 4, 2, 6, 7, 5, 8, 9, 8], none⟩]

theorem negative_chain_checked :
    checkBadChain negativeInput negativeTail = true := by
  decide +kernel

theorem negative_rejected {K : Nat} (M : DFA K)
    (hc : Closed M) (hs : Safe M) : ¬ M.accepts negativeInput :=
  badChain_rejected M hc hs negativeInput negativeTail negative_chain_checked

theorem necessary_separation {K : Nat} (M : DFA K)
    (hc : Closed M) (hs : Safe M) (hp : M.accepts acceptedSide) :
    M.run M.start acceptedSide.pairs ≠ M.run M.start negativeInput.pairs := by
  exact common_suffix_distinguishes M acceptedSide.pairs negativeInput.pairs []
    (some 16) (by simpa [acceptedSide] using hp)
    (by simpa [negativeInput] using negative_rejected M hc hs)

#print axioms capacity_exact_and_Number_safe
#print axioms saved_alias_lengths_checked
#print axioms current_aliases_separated
#print axioms negative_chain_checked
#print axioms negative_rejected
#print axioms necessary_separation
end Agent104.DFASafety.NativeRefinements.LengthFive398Refinement0001
