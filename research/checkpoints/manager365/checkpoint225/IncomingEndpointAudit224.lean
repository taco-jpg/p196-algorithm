import P196.Direct196Nongrowth.KFourUnitFourIncomingEndpointCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore

open Direct196Nongrowth.KFourUnitFourIncomingEndpointCore

set_option autoImplicit false
set_option Elab.async false

example (A Y Z : Nat → Nat) (V c : Nat)
    (hV : V = 2 * c + 1)
    (hBalance :
      A c + 10 * (carry Y (c + 1) + backCarry Y V c) +
        20 * (carry Z (c + 1) + backCarry Z V c) =
        4 * Z c + carry Y c + backCarry Y V (c + 1) +
          2 * carry Z c + 2 * backCarry Z V (c + 1)) :
    A c + 20 * carry Y (c + 1) + 40 * carry Z (c + 1) =
      4 * Z c + 2 * carry Y c + 4 * carry Z c := by
  exact @Direct196Nongrowth.KFourUnitFourIncomingEndpointCore.odd_central_incoming_balance A Y Z V c hV hBalance

#print axioms Direct196Nongrowth.KFourUnitFourIncomingEndpointCore.odd_central_incoming_balance

example
    (A B G E Y Z : Nat → Nat) (V U c : Nat)
    (hC : CoupledRows A B G E V U) (hZ : Admissible V Z)
    (hBalance : ∀ i, i < V →
      A i + 10 * (carry Y (i + 1) + backCarry Y V i) +
        20 * (carry Z (i + 1) + backCarry Z V i) =
        4 * Z i + carry Y i + backCarry Y V (i + 1) +
          2 * carry Z i + 2 * backCarry Z V (i + 1))
    (hV : V = 2 * c + 1)
    (hCut : AncestralClosingCut A B Y Z V U c) :
    Z c = 16 ∧ A c = 6 ∧ B c = 6 ∧ G c = 12 ∧
      backCarry G U c = 1 := by
  exact @Direct196Nongrowth.KFourUnitFourIncomingEndpointCore.odd_closing_cut_forces_twelve A B G E Y Z V U c hC hZ hBalance hV hCut

#print axioms Direct196Nongrowth.KFourUnitFourIncomingEndpointCore.odd_closing_cut_forces_twelve

example
    (A B G E Y Z : Nat → Nat) (V U : Nat)
    (hC : CoupledRows A B G E V U) (hZ : Admissible V Z)
    (hBalance : ∀ i, i < V →
      A i + 10 * (carry Y (i + 1) + backCarry Y V i) +
        20 * (carry Z (i + 1) + backCarry Z V i) =
        4 * Z i + carry Y i + backCarry Y V (i + 1) +
          2 * carry Z i + 2 * backCarry Z V (i + 1)) :
    ∀ c, AncestralClosingCut A B Y Z V U c →
      backCarry G U c = 0 → 2 * c ≤ V → 2 * c + 2 ≤ V := by
  exact @Direct196Nongrowth.KFourUnitFourIncomingEndpointCore.closing_cut_stays_before_centre A B G E Y Z V U hC hZ hBalance

#print axioms Direct196Nongrowth.KFourUnitFourIncomingEndpointCore.closing_cut_stays_before_centre

example (E : Nat → Nat) (L i : Nat)
    (hC : LowWordContext E L) (hi : i < L)
    (hCut : TerminalOneOneZeroCut E L i) :
    E i = 0 ∧ row1 E L i = 1 ∧
      (row2 E L i = 3 ∨ row2 E L i = 4) := by
  exact @Direct196Nongrowth.KFourUnitFourIncomingEndpointCore.terminal_one_one_zero_forces_zero E L i hC hi hCut

#print axioms Direct196Nongrowth.KFourUnitFourIncomingEndpointCore.terminal_one_one_zero_forces_zero

example (A B G E : Nat → Nat) (V U k : Nat)
    (hC : CoupledRows A B G E V U)
    (hk : 2 ≤ k) (hHalf : 2 * k < U + 1) :
    ¬ (G k = 5 ∧ carry G (k + 1) = 0 ∧
      backCarry G U (k + 1) = 0 ∧
      TerminalOneOneZeroCut E (U + 1) (k + 1)) := by
  exact @Direct196Nongrowth.KFourUnitFourIncomingEndpointCore.no_five_tail_after_left_high A B G E V U k hC hk hHalf

#print axioms Direct196Nongrowth.KFourUnitFourIncomingEndpointCore.no_five_tail_after_left_high



open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore

open Direct196Nongrowth.KFourUnitFourIncomingEndpointCore

set_option autoImplicit false
set_option Elab.async false

example (A B Y Z : Nat → Nat) (V U c : Nat)
    (h : AncestralClosingCut A B Y Z V U c) :
    carry Y c = 1 ∧ backCarry Y V c = 1 ∧
    carry Z c = 0 ∧ backCarry Z V c = 1 ∧
    carry A c = 0 ∧ backCarry A V c = 0 ∧
    A (c - 1) = 0 ∧ carry B c = 0 ∧ backCarry B U c = 0 := by
  exact ⟨h.earlier_low, h.earlier_back, h.oldest_low, h.oldest_back,
    h.incoming_low, h.incoming_back, h.previous_incoming,
    h.source_low, h.source_back⟩

#print axioms Direct196Nongrowth.KFourUnitFourIncomingEndpointCore.AncestralClosingCut

example (E : Nat → Nat) (L i : Nat)
    (h : TerminalOneOneZeroCut E L i) :
    carry E i = 1 ∧ backCarry E L i = 0 ∧
    carry (row1 E L) i = 1 ∧ backCarry (row1 E L) L i = 0 ∧
    carry (row2 E L) i = 0 ∧ backCarry (row2 E L) L i = 0 := by
  exact ⟨h.source_low, h.source_back, h.first_low, h.first_back,
    h.second_low, h.second_back⟩

#print axioms Direct196Nongrowth.KFourUnitFourIncomingEndpointCore.TerminalOneOneZeroCut
