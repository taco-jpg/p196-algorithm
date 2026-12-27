import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-! Saved Rolling16 one-alias diagnosis and a proposed first finite Lean
certificate for its six-row negative tail. Existing positive-prefix checks
remain explicit premises and are not repeated. The bounded source lookup
found no compiled supplier for this negative tail; that is not an exhaustive
novelty claim. This source is UNCOMPILED and does not resolve P196. -/
namespace Agent104.DFASafety.NativeRefinements.RollingPairResidueCollision0001
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def acceptedSide : Word := ⟨[13, 0, 9, 8, 12], some 8⟩
def negativeInput : Word := ⟨[13, 0, 13, 8, 8], some 8⟩

theorem same_length_and_center :
    acceptedSide.pairs.length = negativeInput.pairs.length ∧
    acceptedSide.center = negativeInput.center := by
  decide +kernel

theorem same_complete_mod4_word :
    acceptedSide.pairs.map (fun n => n % 4) =
      negativeInput.pairs.map (fun n => n % 4) := by
  decide +kernel

theorem every_mod4_only_summary_agrees {α : Type} (f : List Nat → α) :
    f (acceptedSide.pairs.map (fun n => n % 4)) =
      f (negativeInput.pairs.map (fun n => n % 4)) :=
  congrArg f same_complete_mod4_word

theorem located_differences :
    acceptedSide.pairs.getD 2 0 = 9 ∧
    negativeInput.pairs.getD 2 0 = 13 ∧
    acceptedSide.pairs.getD 4 0 = 12 ∧
    negativeInput.pairs.getD 4 0 = 8 := by
  decide +kernel

theorem rightmost_mod8_distinguishes :
    acceptedSide.pairs.getD 4 0 % 8 ≠
      negativeInput.pairs.getD 4 0 % 8 := by
  decide +kernel

#print axioms same_complete_mod4_word
#print axioms every_mod4_only_summary_agrees
#print axioms rightmost_mod8_distinguishes

/-- Exact saved positive-prefix rows, retained as an explicit obligation.
No old physical reduction or accepted proof is repeated here. -/
def positiveAnchor : Word := ⟨[2, 15, 3, 2], none⟩

def savedPositiveTail : List Word :=
  [⟨[5, 10, 7, 4], none⟩,
   ⟨[11, 0, 15, 8], none⟩,
   ⟨[2, 2, 6, 14], some 16⟩,
   ⟨[4, 4, 13, 9], some 14⟩,
   ⟨[8, 9, 7, 0], some 10⟩,
   ⟨[16, 18, 14, 1], some 0⟩,
   ⟨[7, 16, 14, 6, 1], none⟩,
   ⟨[15, 13, 9, 13, 2], none⟩,
   ⟨[6, 10, 4, 4, 6], some 4⟩,
   ⟨[13, 0, 9, 8, 12], some 8⟩]

/-- The newly reported six-row tail. Its exact literals were absent from
the bounded searched source sets; no exhaustive novelty claim is made. -/
def negativeTail : List Word :=
  [⟨[4, 4, 4, 12, 16, 16], none⟩,
   ⟨[8, 8, 9, 5, 14, 14], none⟩,
   ⟨[16, 16, 18, 11, 9, 10], none⟩,
   ⟨[7, 14, 16, 11, 2, 1], some 2⟩,
   ⟨[15, 9, 14, 3, 5, 2], some 4⟩,
   ⟨[6, 6, 5, 8, 8, 7, 6], none⟩]

theorem negative_chain_checked :
    checkBadChain negativeInput negativeTail = true := by
  decide +kernel

theorem negative_rejected {N : Nat} (M : Agent107.FoldedDFA.DFA N)
    (hc : Closed M) (hs : Safe M) : ¬ M.accepts negativeInput :=
  badChain_rejected M hc hs negativeInput negativeTail negative_chain_checked

theorem necessary_separation {N : Nat} (M : Agent107.FoldedDFA.DFA N)
    (hc : Closed M) (hs : Safe M) (hp : M.accepts acceptedSide) :
    M.run M.start acceptedSide.pairs ≠ M.run M.start negativeInput.pairs := by
  exact common_suffix_distinguishes M acceptedSide.pairs negativeInput.pairs []
    (some 8) (by simpa [acceptedSide] using hp)
    (by simpa [negativeInput] using negative_rejected M hc hs)

theorem necessary_separation_from_saved_prefix {N : Nat}
    (M : Agent107.FoldedDFA.DFA N) (hc : Closed M) (hs : Safe M)
    (hanchor : M.accepts positiveAnchor)
    (hprefix : checkForwardChain positiveAnchor savedPositiveTail = true) :
    M.run M.start acceptedSide.pairs ≠ M.run M.start negativeInput.pairs := by
  apply necessary_separation M hc hs
  exact forwardChain_accepted M hc positiveAnchor savedPositiveTail hprefix hanchor
    acceptedSide (by decide +kernel)

#print axioms negative_chain_checked
#print axioms negative_rejected
#print axioms necessary_separation
#print axioms necessary_separation_from_saved_prefix
end Agent104.DFASafety.NativeRefinements.RollingPairResidueCollision0001
