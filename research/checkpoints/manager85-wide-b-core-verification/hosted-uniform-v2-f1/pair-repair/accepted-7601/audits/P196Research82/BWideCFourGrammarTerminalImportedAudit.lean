import P196Research82.BWideCFourGrammarTerminal

open Direct196Overflow.ZeroGapBSecond
open P196Research82.BWideCFourGrammarTerminal
set_option autoImplicit false
set_option Elab.async false
set_option pp.all true
set_option pp.fullNames true

example (m : Nat) (s : State) (w : List Nat)
    (hw : w ∈ language m s) :
    ∃ (z : State) (p : List Nat) (k : Nat),
      w = p ++ suffix z ∧ p.length = m ∧
      p.sum + statePotential s = statePotential z + 9*k ∧
      scanCarry w (low s) = terminalCarry z :=
  P196Research82.BWideCFourGrammarTerminal.language_terminal_certificate m s w hw

#print axioms P196Research82.BWideCFourGrammarTerminal.language_terminal_certificate

example (m : Nat) (w : List Nat)
    (hw : w ∈ language m State.s11) (hmod : w.sum % 9 = 1) :
    ∃ (z : State) (p : List Nat) (k : Nat),
      w = p ++ suffix z ∧ p.length = m ∧
      p.sum = statePotential z + 9*k ∧
      scanCarry w 1 = terminalCarry z ∧
      (z = State.s00 ∨ z = State.s11) :=
  P196Research82.BWideCFourGrammarTerminal.language_residue_one_terminals m w hw hmod

#print axioms P196Research82.BWideCFourGrammarTerminal.language_residue_one_terminals

example (m : Nat) (w : List Nat)
    (hw : w ∈ language m State.s11) (hmod : w.sum % 9 = 1) :
    ∃ p : List Nat, p.length = m ∧
      ((w = p ++ [17,2] ∧ scanCarry w 1 = 0) ∨
       (w = p ++ [7,12] ∧ scanCarry w 1 = 1)) :=
  P196Research82.BWideCFourGrammarTerminal.language_residue_one_suffixes m w hw hmod

#print axioms P196Research82.BWideCFourGrammarTerminal.language_residue_one_suffixes

