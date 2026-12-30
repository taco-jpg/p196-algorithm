import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Incremental full-word positive evidence for actual times 11 through 19.
The original times 0 through 10 are reused through their checked certificate.
Only the next nine column-update edges are checked here. Ordinary decimal
values are provenance; this module supplies no invariant or P196 solution. -/
namespace Agent104.DFASafety.ActualPositiveSamples.ShortExtension19
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate TwentyStateLowerBound
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def time10Word : Word := ⟨[2, 15, 3, 2], none⟩

def newWords : List Word :=
  [⟨[5, 10, 7, 4], none⟩,
   ⟨[11, 0, 15, 8], none⟩,
   ⟨[2, 2, 6, 14], some 16⟩,
   ⟨[4, 4, 13, 9], some 14⟩,
   ⟨[8, 9, 7, 0], some 10⟩,
   ⟨[16, 18, 14, 1], some 0⟩,
   ⟨[7, 16, 14, 6, 1], none⟩,
   ⟨[15, 13, 9, 13, 2], none⟩,
   ⟨[6, 10, 4, 4, 6], some 4⟩]

def newIntegers : List Nat :=
  [35322452, 60744805, 111589511, 227574622, 454050344, 897100798, 1794102596, 8746117567, 16403234045]

theorem time10_mem_positive :
    time10Word ∈ positiveWords certificate := by
  decide +kernel

theorem new_transitions_checked :
    checkForwardChain time10Word newWords = true := by
  decide +kernel

theorem new_arithmetic_checked :
    checkArithmeticChain 18211171 newIntegers = true := by
  decide +kernel

theorem new_words_accepted {N : Nat} (M : DFA N) (hc : Closed M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ w ∈ newWords, M.accepts w := by
  have h10 : M.accepts time10Word :=
    checked_positive_words certificate certificate_checked M hc hseed
      time10Word time10_mem_positive
  have hall := forwardChain_accepted M hc time10Word newWords
    new_transitions_checked h10
  intro w hw
  exact hall w (List.mem_cons_of_mem time10Word hw)

theorem time11_accepted {N : Nat} (M : DFA N) (hc : Closed M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    M.accepts ⟨[5, 10, 7, 4], none⟩ := by
  exact new_words_accepted M hc hseed _ (by decide +kernel)

#print axioms time10_mem_positive
#print axioms new_transitions_checked
#print axioms new_arithmetic_checked
#print axioms new_words_accepted
#print axioms time11_accepted
end Agent104.DFASafety.ActualPositiveSamples.ShortExtension19
