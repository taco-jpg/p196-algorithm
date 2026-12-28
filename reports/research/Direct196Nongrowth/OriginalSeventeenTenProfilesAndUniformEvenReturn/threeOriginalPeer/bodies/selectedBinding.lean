import P196.Direct196Nongrowth.ActualElevenSelectedClockReturn

import P196.Direct196Nongrowth.OneNineClockFrontier

/-!
SPECIFICATION ONLY: these definitions name outstanding proof obligations.
No theorem, axiom, or proof placeholder is declared. This file is uncompiled.
The source audit does not assert any defined obligation to be inhabited.
The complete original sources are retained in SOURCE_INPUTS.json.
-/
namespace Audit295.Original24GlobalInterface

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.OneNineClockFrontier

set_option autoImplicit false

abbrev Digits := Nat → Nat

def CommonFrame (T ell : Nat) (D : Digits) : Prop :=
  110 ≤ T ∧ Canonical (orbit 196 T) D ell ∧
  (∀ s, s ≤ T → ¬ Palindrome (orbit 196 s)) ∧
  Palindrome (orbit 196 (T + 1))

/-- Specialization of the complete selected nongrowth tuple, without
discarding the inherited full profile, physical joins, or earlier history. -/
def K3NotNine (T ell W : Nat) (D E G : Digits) : Prop :=
  carry (columnSum D ell) ell = 0 ∧
  (∀ i, i < ell → columnSum D ell i ≤ 9) ∧
  Canonical (orbit 196 (T - 3)) G W ∧
  carry (columnSum G W) W = 1 ∧
  (∀ s, T - 3 < s → s ≤ T → ∀ (f : Digits) (K : Nat),
    Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) ∧
  OneNineClockProfiledRun T ell 3 W D E G ∧
  columnSum E ell 1 ≠ 9

/-- Exactly the data plus ten premises in the original24 public domain.
These rows have the local clock tau, not the global clock T. -/
structure Original24Inputs (tau : Nat) where
  c : Digits
  b : Digits
  f : Digits
  a : Digits
  e : Digits
  d : Digits
  C : Nat
  B : Nat
  U : Nat
  V : Nat
  W : Nat
  L : Nat
  r : Nat
  hc : Canonical (orbit 196 (tau - 5)) c C
  hb : Canonical (orbit 196 (tau - 4)) b B
  hf : Canonical (orbit 196 (tau - 3)) f U
  ha : Canonical (orbit 196 (tau - 2)) a V
  he : Canonical (orbit 196 (tau - 1)) e W
  hd : Canonical (orbit 196 tau) d L
  hL : 6 ≤ L
  hr0 : 5 ≤ r
  hr1 : r ≤ 8
  hcurrent : [columnSum d L 0, columnSum d L 1, columnSum d L 2,
    columnSum d L 3, columnSum d L 4] = [1,7,15,11,r]

def SeedSelected (T : Nat) : Prop :=
  Nonempty (Original24Inputs (T - 6))

/-- This is an UNPROVED proposed universal seed supplier. It may instead
need an exhaustive refinement with a separately handled residual case. -/
def UniversalSeedSupplierObligation : Prop :=
  ∀ (T ell W : Nat) (D E G : Digits),
    CommonFrame T ell D → K3NotNine T ell W D E G → SeedSelected T

/-- Explicit conditional synchronization. All physical identifications
are bounded column equalities; no equality of whole digit functions is used. -/
def SameReturnMap (T ell W tau : Nat) (D E G : Digits)
    (q : Original24Inputs tau) : Prop :=
  T = tau + 6 ∧ W = q.U + 3 ∧ ell = q.U + 4 ∧
  (iterPairs (columnSum q.f q.U) q.U 6).1 = W ∧
  (iterPairs (columnSum q.f q.U) q.U 7).1 = ell ∧
  (iterPairs (columnSum q.f q.U) q.U 9).1 = ell ∧
  (∀ i, i < W →
    (iterPairs (columnSum q.f q.U) q.U 6).2 i = columnSum G W i) ∧
  (∀ i, i < ell →
    (iterPairs (columnSum q.f q.U) q.U 7).2 i = columnSum E ell i) ∧
  (∀ i, i < ell →
    (iterPairs (columnSum q.f q.U) q.U 9).2 i = columnSum D ell i)

def OuterSelection {tau : Nat} (q : Original24Inputs tau) : Prop :=
  q.r = 6 ∧ columnSum q.d q.L 5 = 14 ∧
  [columnSum q.c q.C 0, columnSum q.c q.C 1, columnSum q.c q.C 2,
    columnSum q.c q.C 3, columnSum q.c q.C 4] = [4,14,2,16,8]

/-- The retained outer result supplies these older canonical witnesses.
The complete original result must be carried beside this audit projection. -/
def OlderWitnessFrame {tau : Nat} (q : Original24Inputs tau)
    (j k m w : Digits) (J K N Q : Nat) : Prop :=
  Canonical (orbit 196 (tau - 6)) j J ∧
  Canonical (orbit 196 (tau - 7)) k K ∧
  Canonical (orbit 196 (tau - 8)) m N ∧
  Canonical (orbit 196 (tau - 11)) w Q ∧
  J = N + 1 ∧ K = N + 1 ∧ q.C = N + 1 ∧
  q.B = N + 1 ∧ q.U = N + 1 ∧ q.L = N + 4

def RichSelection {tau : Nat} (q : Original24Inputs tau)
    (m w : Digits) (N Q : Nat) : Prop :=
  columnSum m N 1 = 11 ∧
  [columnSum w Q 0, columnSum w Q 1, columnSum w Q 2,
    columnSum w Q 3, columnSum w Q 4, columnSum w Q 5] = [1,6,8,5,6,14] ∧
  columnSum q.f q.U 5 = 6

/-- Literal additional entry conditions of the f9c2 all-guards endpoint.
The palindrome is an input, not a consequence of the original24 domain. -/
def FutureGuardEntry {tau : Nat} (q : Original24Inputs tau) : Prop :=
  3 ≤ tau ∧ 9 ≤ q.U ∧
  [columnSum q.f q.U 0, columnSum q.f q.U 1, columnSum q.f q.U 2,
    columnSum q.f q.U 3, columnSum q.f q.U 4, columnSum q.f q.U 5,
    columnSum q.f q.U 6] = [18,16,13,5,17,6,9] ∧
  Palindrome (orbit 196 (tau + 7)) ∧
  columnSum q.f q.U 7 = 17 ∧ columnSum q.f q.U 8 = 0

/-- This names the clock-and-row binding still required for the selected
future guard. Its premises are explicit; no such adapter is proved here. -/
def ReturnBindingObligation : Prop :=
  ∀ (T ell W : Nat) (D E G : Digits)
    (q : Original24Inputs (T - 6)),
    CommonFrame T ell D → K3NotNine T ell W D E G →
    FutureGuardEntry q → SameReturnMap T ell W (T - 6) D E G q

/-- Exact two-way coverage boundary for the original24 seed slice. Both
False obligations are open. Naming them does not establish either one. -/
def SelectedSeedFalseObligation : Prop :=
  ∀ (T ell W : Nat) (D E G : Digits),
    CommonFrame T ell D → K3NotNine T ell W D E G →
    SeedSelected T → False

def ComplementSeedFalseObligation : Prop :=
  ∀ (T ell W : Nat) (D E G : Digits),
    CommonFrame T ell D → K3NotNine T ell W D E G →
    ¬ SeedSelected T → False

/-- All seven coarse cases are retained by this original global closure
obligation. No local original24 result proves it in this audit. -/
def GlobalFalseObligation : Prop :=
  ∀ (T ell : Nat) (D : Digits),
    CommonFrame T ell D → OneNineClockCases T ell D → False

end Audit295.Original24GlobalInterface

/-! The original audit295 specification above is literal. The following additive theorem supplies only its conditional return binding. SOURCE_ONLY_UNCOMPILED. -/

namespace P196.Direct196Nongrowth.SelectedSeedReturnBinding

open Lychrel196 DecimalDigits FoldedDecimal
open Audit295.Original24GlobalInterface

set_option autoImplicit false
set_option Elab.async false

theorem selected_seed_return_binding
    (T ell W : Nat) (D E G : Digits)
    (q : Original24Inputs (T-6))
    (hCommon : CommonFrame T ell D)
    (hK3 : K3NotNine T ell W D E G)
    (hEntry : FutureGuardEntry q) :
    SameReturnMap T ell W (T-6) D E G q := by
  have hE : Canonical (orbit 196 (T-3+1)) E ell :=
    hK3.2.2.2.2.2.1.previous.original.entry.full.profiled.run.start
  have hF : Canonical (orbit 196 ((T-6)-3)) q.f q.U := q.hf
  have hSame :=
    _root_.P196.Direct196Nongrowth.ActualElevenSelectedClockReturn.selected_seed_same_return
      T q.U W ell q.f G E D
      hCommon.1 hF hK3.2.2.1 hE hCommon.2.1
      hEntry.2.1 hEntry.2.2.1
      hEntry.2.2.2.2.1 hEntry.2.2.2.2.2
  obtain ⟨_hTauBound,hClock,_hPalClock,hWidthG,hWidthE,
    hIter6,hIter7,hIter9,hMap6,hMap7,hMap9⟩ := hSame
  have hSynchronized : T=(T-6)+6 := hClock
  exact ⟨hSynchronized,hWidthG,hWidthE,
    hIter6,hIter7,hIter9,hMap6,hMap7,hMap9⟩

#print axioms selected_seed_return_binding

end P196.Direct196Nongrowth.SelectedSeedReturnBinding
