import P196.FoldedDFAMonitor.NativeRefinements.GenericLengthModuloMemory0001
import P196.FoldedDFAMonitor.NativeRefinements.Batch31SymbolEightParityPacking0001

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Agent104.DFASafety.NativeRefinements.Batch31SymbolEightParityDFA0001

open Agent107.FoldedTransducer Agent107.FoldedDFA
open GenericLengthModuloMemory0001 (embedState projectState clockState withLengthMod)
open Batch31SymbolEightParity0001 (advance count8 acceptedPairs incomingPairs)
open Batch31SymbolEightParityPacking0001 (packedStep packedRun)

variable {N : Nat}

/-!
Canonical finite-DFA binding for the existing symbol-eight register.
The accepted length adapter supplies the finite coordinate codec, positive
state count, derived-zero start and copied final labels. Only its transition
is replaced. Copied final labels preserve the base language; no new labeling,
Closed/Safe certificate, seed reachability or invariant existence is asserted.

The Nat implementation correspondence has an explicit base-transition
agreement premise. No concrete legacy numeric codec is inferred from it.
The physical terminal statement reuses the canonical indexed-history theorem
and the existing packing parity theorem. Centers are never pair symbols.
-/

private theorem two_pos : 0 < 2 := Nat.zero_lt_succ 1

def coordinates (s : Fin (N * 2)) : Fin N × Fin 2 :=
  (projectState two_pos s, clockState two_pos s)

def withSymbolEight (M : DFA N) : DFA (N * 2) :=
  { withLengthMod 2 two_pos M with
    step := fun s symbol =>
      embedState (M.step (projectState two_pos s) symbol)
        (advance (clockState two_pos s) symbol) }

private theorem coordinates_embed (q : Fin N) (r : Fin 2) :
    coordinates (embedState q r) = (q, r) := by
  have h := Batch31SymbolEightParityPacking0001.decode_encode (q.val, r)
  apply Prod.ext
  · apply Fin.ext
    have hq := congrArg (fun s : Nat × Fin 2 => s.1) h
    change (2 * q.val + r.val) / 2 = q.val at hq
    change (q.val * 2 + r.val) / 2 = q.val
    rw [Nat.mul_comm q.val 2]
    exact hq
  · apply Fin.ext
    have hr := congrArg (fun s : Nat × Fin 2 => s.2.val) h
    change (2 * q.val + r.val) % 2 = r.val at hr
    change (q.val * 2 + r.val) % 2 = r.val
    rw [Nat.mul_comm q.val 2]
    exact hr

private theorem step_coordinates (M : DFA N)
    (s : Fin (N * 2)) (symbol : Nat) :
    coordinates ((withSymbolEight M).step s symbol) =
      Batch31SymbolEightParity0001.step M.step (coordinates s) symbol := by
  change coordinates (embedState (M.step (coordinates s).1 symbol)
    (advance (coordinates s).2 symbol)) =
      (M.step (coordinates s).1 symbol, advance (coordinates s).2 symbol)
  exact coordinates_embed _ _

private theorem run_coordinates (M : DFA N)
    (s : Fin (N * 2)) (xs : List Nat) :
    coordinates ((withSymbolEight M).run s xs) =
      Batch31SymbolEightParity0001.run M.step (coordinates s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons symbol rest ih =>
      change coordinates
        ((withSymbolEight M).run ((withSymbolEight M).step s symbol) rest) =
          Batch31SymbolEightParity0001.run M.step
            (Batch31SymbolEightParity0001.step M.step (coordinates s) symbol) rest
      exact (ih ((withSymbolEight M).step s symbol)).trans
        (congrArg
          (fun t : Fin N × Fin 2 =>
            Batch31SymbolEightParity0001.run M.step t rest)
          (step_coordinates M s symbol))

/-- Every old DFA coordinate is preserved for arbitrary Nat pair labels. -/
theorem run_projection (M : DFA N)
    (s : Fin (N * 2)) (xs : List Nat) :
    projectState two_pos ((withSymbolEight M).run s xs) =
      M.run (projectState two_pos s) xs := by
  exact (congrArg (fun t : Fin N × Fin 2 => t.1)
    (run_coordinates M s xs)).trans
      (Batch31SymbolEightParity0001.project_run M.step
        (coordinates s).1 (coordinates s).2 xs)

private theorem coordinates_start (M : DFA N) :
    coordinates (withSymbolEight M).start = (M.start, (0 : Fin 2)) := by
  apply Prod.ext
  · apply Fin.ext
    change 0 / 2 = 0
    exact Nat.zero_div 2
  · apply Fin.ext
    change 0 % 2 = 0
    exact Nat.zero_mod 2

/-- This copied-label machine recognizes exactly the existing base language. -/
theorem acceptance_iff (M : DFA N) (w : Word) :
    (withSymbolEight M).accepts w ↔ M.accepts w := by
  change M.final
    (projectState two_pos
      ((withSymbolEight M).run (withSymbolEight M).start w.pairs))
    w.center = true ↔ M.final (M.run M.start w.pairs) w.center = true
  rw [run_projection]
  have hs : projectState two_pos (withSymbolEight M).start = M.start :=
    congrArg (fun t : Fin N × Fin 2 => t.1) (coordinates_start M)
  rw [hs]

private theorem run_start_coordinates (M : DFA N) (xs : List Nat) :
    coordinates ((withSymbolEight M).run (withSymbolEight M).start xs) =
      Batch31SymbolEightParity0001.run M.step (M.start, (0 : Fin 2)) xs := by
  exact (run_coordinates M (withSymbolEight M).start xs).trans
    (congrArg
      (fun t : Fin N × Fin 2 => Batch31SymbolEightParity0001.run M.step t xs)
      (coordinates_start M))

/-- Reuse the four already-stated parity separations without new literal checks. -/
theorem four_aliases_separated (M : DFA N) (i : Fin 4) :
    (withSymbolEight M).run (withSymbolEight M).start (acceptedPairs i) ≠
      (withSymbolEight M).run (withSymbolEight M).start (incomingPairs i) := by
  intro he
  apply Batch31SymbolEightParity0001.four_aliases_separated M.step M.start i
  exact (run_start_coordinates M (acceptedPairs i)).symm.trans
    ((congrArg (fun s : Fin (N * 2) => coordinates s) he).trans
      (run_start_coordinates M (incomingPairs i)))

/--
The opaque old Nat coordinate must already agree with the exact base DFA.
No behavior of delta outside the old finite range is assumed.
-/
theorem packed_step_correspondence (M : DFA N) (delta : Nat → Nat → Nat)
    (hdelta : ∀ (q : Fin N) (symbol : Nat),
      delta q.val symbol = (M.step q symbol).val)
    (s : Fin (N * 2)) (symbol : Nat) :
    ((withSymbolEight M).step s symbol).val = packedStep delta s.val symbol := by
  change (M.step (projectState two_pos s) symbol).val * 2 +
      ((s.val % 2 + (if symbol = 8 then 1 else 0)) % 2) =
    2 * delta (s.val / 2) symbol +
      ((s.val % 2 + (if symbol = 8 then 1 else 0)) % 2)
  have hd := hdelta (projectState two_pos s) symbol
  change delta (s.val / 2) symbol =
    (M.step (projectState two_pos s) symbol).val at hd
  rw [hd, Nat.mul_comm (M.step (projectState two_pos s) symbol).val 2]

theorem packed_run_correspondence (M : DFA N) (delta : Nat → Nat → Nat)
    (hdelta : ∀ (q : Fin N) (symbol : Nat),
      delta q.val symbol = (M.step q symbol).val)
    (s : Fin (N * 2)) (xs : List Nat) :
    ((withSymbolEight M).run s xs).val = packedRun delta s.val xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons symbol rest ih =>
      change ((withSymbolEight M).run
        ((withSymbolEight M).step s symbol) rest).val =
          packedRun delta (packedStep delta s.val symbol) rest
      exact (ih ((withSymbolEight M).step s symbol)).trans
        (congrArg (fun z : Nat => packedRun delta z rest)
          (packed_step_correspondence M delta hdelta s symbol))

/--
Input and output registers start independently. The indexed physical history
supplies its exact terminal extra and output center. The output consumes that
extra once; Some 0 still performs a base transition, whereas None performs none.
No equality or inequality between their resulting states is presumed.
-/
theorem indexed_terminal_update (M : DFA N) (delta : Nat → Nat → Nat)
    (hdelta : ∀ (q : Fin N) (symbol : Nat),
      delta q.val symbol = (M.step q symbol).val)
    (L : Nat) (q : Nat → Nat) (p : Nat → State)
    (h : History L) (hh : IndexedAccepts L q p h)
    (inputStart outputStart : Fin (N * 2)) :
    let xs := (foldPrefix L q).pairs
    let ys := List.ofFn (fun i : Fin (L / 2) =>
      (Table.edges.get (h.edgeIndices i)).output)
    let extra := terminalExtra (p (L / 2)) (inputCenter L q)
    ((withSymbolEight M).run inputStart xs).val % 2 =
        (inputStart.val % 2 + count8 xs) % 2 ∧
    ((withSymbolEight M).run outputStart (historyOutput L h).pairs).val % 2 =
        (outputStart.val % 2 + count8 ys +
          (match extra with
           | none => 0
           | some symbol => if symbol = 8 then 1 else 0)) % 2 ∧
    projectState two_pos
        ((withSymbolEight M).run outputStart (historyOutput L h).pairs) =
      M.run (M.run (projectState two_pos outputStart) ys) extra.toList ∧
    (historyOutput L h).center =
      terminalCenter (p (L / 2)) (inputCenter L q) := by
  let xs := (foldPrefix L q).pairs
  let ys := List.ofFn (fun i : Fin (L / 2) =>
    (Table.edges.get (h.edgeIndices i)).output)
  let t := Table.terminals.get h.terminalIndex
  let extra := terminalExtra (p (L / 2)) (inputCenter L q)
  have ht := indexed_terminal_eq L q p h hh
  have hx : t.extra = extra :=
    congrArg (fun r : Table.TerminalRow => r.extra) ht
  have hc : (historyOutput L h).center =
      terminalCenter (p (L / 2)) (inputCenter L q) :=
    congrArg (fun r : Table.TerminalRow => r.outputCenter) ht
  have hp := Batch31SymbolEightParityPacking0001.terminal_pair_parities
    delta inputStart.val outputStart.val xs ys t.extra
  have hi : ((withSymbolEight M).run inputStart xs).val % 2 =
      (inputStart.val % 2 + count8 xs) % 2 :=
    (congrArg (fun z : Nat => z % 2)
      (packed_run_correspondence M delta hdelta inputStart xs)).trans hp.1
  have hout :
      ((withSymbolEight M).run outputStart (historyOutput L h).pairs).val =
        packedRun delta (packedRun delta outputStart.val ys) t.extra.toList := by
    change ((withSymbolEight M).run outputStart (ys ++ t.extra.toList)).val = _
    calc
      ((withSymbolEight M).run outputStart (ys ++ t.extra.toList)).val =
          ((withSymbolEight M).run
            ((withSymbolEight M).run outputStart ys) t.extra.toList).val :=
        congrArg (fun s : Fin (N * 2) => s.val)
          (DFA.run_append (withSymbolEight M) outputStart ys t.extra.toList)
      _ = packedRun delta
          ((withSymbolEight M).run outputStart ys).val t.extra.toList :=
        packed_run_correspondence M delta hdelta
          ((withSymbolEight M).run outputStart ys) t.extra.toList
      _ = packedRun delta (packedRun delta outputStart.val ys) t.extra.toList :=
        congrArg (fun z : Nat => packedRun delta z t.extra.toList)
          (packed_run_correspondence M delta hdelta outputStart ys)
  have ho :
      ((withSymbolEight M).run outputStart (historyOutput L h).pairs).val % 2 =
        (outputStart.val % 2 + count8 ys +
          (match extra with
           | none => 0
           | some symbol => if symbol = 8 then 1 else 0)) % 2 :=
    ((congrArg (fun z : Nat => z % 2) hout).trans hp.2).trans
      (congrArg (fun e : Option Nat =>
        (outputStart.val % 2 + count8 ys +
          (match e with
           | none => 0
           | some symbol => if symbol = 8 then 1 else 0)) % 2) hx)
  have hb :
      projectState two_pos
          ((withSymbolEight M).run outputStart (historyOutput L h).pairs) =
        M.run (M.run (projectState two_pos outputStart) ys) extra.toList := by
    calc
      projectState two_pos
          ((withSymbolEight M).run outputStart (historyOutput L h).pairs) =
          M.run (projectState two_pos outputStart) (historyOutput L h).pairs :=
        run_projection M outputStart (historyOutput L h).pairs
      _ = M.run (M.run (projectState two_pos outputStart) ys) t.extra.toList :=
        DFA.run_append M (projectState two_pos outputStart) ys t.extra.toList
      _ = M.run (M.run (projectState two_pos outputStart) ys) extra.toList :=
        congrArg (fun e : Option Nat =>
          M.run (M.run (projectState two_pos outputStart) ys) e.toList) hx
  exact ⟨hi, ho, hb, hc⟩

#print axioms run_projection
#print axioms acceptance_iff
#print axioms four_aliases_separated
#print axioms packed_step_correspondence
#print axioms packed_run_correspondence
#print axioms indexed_terminal_update

end Agent104.DFASafety.NativeRefinements.Batch31SymbolEightParityDFA0001
