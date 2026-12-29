import HCPhysicalGrowthFamilies
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

/-- These concrete witness families cannot be glued across the first
    intermediate cell: the first output has second letter 9, while
    the next input has second letter 15, for every pump exponent. -/
theorem growth_family_splice_impossible (n m : Nat) :
    (gc0V n).pairs≠(gc1U m).pairs := by
  intro h
  have hh := congrArg (fun L : List Nat => L[1]?) h
  simp [gc0V,gc0Row,gc1U] at hh

/-- A four-state original DFA storing whether the literal second
    letter is nine. This separates the displayed witness families,
    not all possible physical realizations of the projected edges. -/
def secondNineObserver : DFA 4 where
  positive := by decide
  step i q := if i.val=0 then 1 else if i.val=1 then if q=9 then 2 else 3 else i
  final _ _ := true

theorem secondNine_absorb (i : Fin 4) (hi : 2≤i.val) (xs : List Nat) :
    secondNineObserver.run i xs=i := by
  induction xs generalizing i with
  | nil => rfl
  | cons q qs ih =>
    change secondNineObserver.run (secondNineObserver.step i q) qs=i
    have he : secondNineObserver.step i q=i := by
      unfold secondNineObserver
      simp [show i.val≠0 by omega,show i.val≠1 by omega]
    rw [he,ih i hi]

theorem growth_family_secondNine_output (n : Nat) :
    secondNineObserver.run secondNineObserver.start (gc0V n).pairs=2 := by
  change secondNineObserver.run 2 (List.replicate n 9++[]++[0])=2
  exact secondNine_absorb 2 (by decide) _

theorem growth_family_secondNine_input (n : Nat) :
    secondNineObserver.run secondNineObserver.start (gc1U n).pairs=3 := by
  change secondNineObserver.run 3 ([9]++List.replicate n 9++[0])=3
  exact secondNine_absorb 3 (by decide) _

theorem growth_family_refined_splice_impossible (n m : Nat) :
    secondNineObserver.run secondNineObserver.start (gc0V n).pairs≠
    secondNineObserver.run secondNineObserver.start (gc1U m).pairs := by
  rw [growth_family_secondNine_output,growth_family_secondNine_input]
  decide

#print axioms growth_family_splice_impossible
#print axioms secondNineObserver
#print axioms secondNine_absorb
#print axioms growth_family_secondNine_output
#print axioms growth_family_secondNine_input
#print axioms growth_family_refined_splice_impossible
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
