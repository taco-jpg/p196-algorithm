import P196.FoldedDFAMonitor.NativeRefinements.Batch31SymbolEightParity0001

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Agent104.DFASafety.NativeRefinements.Batch31SymbolEightParityPacking0001

/-!
Exact natural-number indexing for the generic Nat x Fin 2 product.
The base transition remains arbitrary. The source asserts no canonical DFA,
physical correspondence, final labeling, closure, or invariant existence.
JavaScript Number packing is not an implementation of this Nat definition.
-/

def encode (state : Nat × Fin 2) : Nat :=
  2 * state.1 + state.2.val

def decode (z : Nat) : Nat × Fin 2 :=
  (z / 2, ⟨z % 2, Nat.mod_lt _ (by decide)⟩)

theorem decode_encode (state : Nat × Fin 2) :
    decode (encode state) = state := by
  apply Prod.ext
  · change (2 * state.1 + state.2.val) / 2 = state.1
    have hr := state.2.isLt
    omega
  · apply Fin.ext
    change (2 * state.1 + state.2.val) % 2 = state.2.val
    have hr := state.2.isLt
    omega

theorem encode_decode (z : Nat) : encode (decode z) = z := by
  change 2 * (z / 2) + z % 2 = z
  omega

theorem encode_lt {N q : Nat} (r : Fin 2) (hq : q < N) :
    encode (q, r) < 2 * N := by
  change 2 * q + r.val < 2 * N
  have hr := r.isLt
  omega

/-- A total Nat transition; the remainder is the symbol-8 parity bit. -/
def packedStep (delta : Nat → Nat → Nat) (z symbol : Nat) : Nat :=
  2 * delta (z / 2) symbol +
    ((z % 2 + (if symbol = 8 then 1 else 0)) % 2)

def packedRun (delta : Nat → Nat → Nat) (z : Nat) (xs : List Nat) : Nat :=
  xs.foldl (packedStep delta) z

theorem packedStep_encode (delta : Nat → Nat → Nat)
    (state : Nat × Fin 2) (symbol : Nat) :
    packedStep delta (encode state) symbol =
      encode (Batch31SymbolEightParity0001.step delta state symbol) := by
  calc
    packedStep delta (encode state) symbol =
        encode (Batch31SymbolEightParity0001.step delta
          (decode (encode state)) symbol) := rfl
    _ = encode (Batch31SymbolEightParity0001.step delta state symbol) :=
      congrArg
        (fun s : Nat × Fin 2 =>
          encode (Batch31SymbolEightParity0001.step delta s symbol))
        (decode_encode state)

theorem decode_packedStep (delta : Nat → Nat → Nat)
    (z symbol : Nat) :
    decode (packedStep delta z symbol) =
      Batch31SymbolEightParity0001.step delta (decode z) symbol := by
  change decode (encode
    (Batch31SymbolEightParity0001.step delta (decode z) symbol)) = _
  exact decode_encode
    (Batch31SymbolEightParity0001.step delta (decode z) symbol)

theorem packedRun_encode (delta : Nat → Nat → Nat)
    (state : Nat × Fin 2) (xs : List Nat) :
    packedRun delta (encode state) xs =
      encode (Batch31SymbolEightParity0001.run delta state xs) := by
  induction xs generalizing state with
  | nil => rfl
  | cons symbol rest ih =>
      change packedRun delta (packedStep delta (encode state) symbol) rest =
        encode (Batch31SymbolEightParity0001.run delta
          (Batch31SymbolEightParity0001.step delta state symbol) rest)
      calc
        packedRun delta (packedStep delta (encode state) symbol) rest =
            packedRun delta
              (encode (Batch31SymbolEightParity0001.step delta state symbol))
              rest :=
          congrArg (fun z : Nat => packedRun delta z rest)
            (packedStep_encode delta state symbol)
        _ = encode (Batch31SymbolEightParity0001.run delta
              (Batch31SymbolEightParity0001.step delta state symbol) rest) :=
          ih (Batch31SymbolEightParity0001.step delta state symbol)

theorem decode_packedRun (delta : Nat → Nat → Nat)
    (z : Nat) (xs : List Nat) :
    decode (packedRun delta z xs) =
      Batch31SymbolEightParity0001.run delta (decode z) xs := by
  calc
    decode (packedRun delta z xs) =
        decode (packedRun delta (encode (decode z)) xs) :=
      congrArg (fun n : Nat => decode (packedRun delta n xs))
        (encode_decode z).symm
    _ = decode (encode
          (Batch31SymbolEightParity0001.run delta (decode z) xs)) :=
      congrArg decode (packedRun_encode delta (decode z) xs)
    _ = Batch31SymbolEightParity0001.run delta (decode z) xs :=
      decode_encode (Batch31SymbolEightParity0001.run delta (decode z) xs)

/-- A pointwise next-base bound suffices for one packed transition. -/
theorem packedStep_lt {N z symbol : Nat}
    (delta : Nat → Nat → Nat)
    (hnext : delta (z / 2) symbol < N) :
    packedStep delta z symbol < 2 * N := by
  exact encode_lt
    (Batch31SymbolEightParity0001.advance (decode z).2 symbol) hnext

/--
A bounded total base transition preserves the packed finite range.
This hypothesis is a range condition, not Core.Closed or Core.Safe.
-/
theorem packedRun_lt {N : Nat} (delta : Nat → Nat → Nat)
    (hdelta : ∀ q symbol, q < N → delta q symbol < N)
    (z : Nat) (xs : List Nat) (hz : z < 2 * N) :
    packedRun delta z xs < 2 * N := by
  induction xs generalizing z with
  | nil => exact hz
  | cons symbol rest ih =>
      have hq : z / 2 < N := by omega
      have hnext : packedStep delta z symbol < 2 * N :=
        packedStep_lt delta (hdelta (z / 2) symbol hq)
      change packedRun delta (packedStep delta z symbol) rest < 2 * N
      exact ih (packedStep delta z symbol) hnext

private theorem packedRun_parity (delta : Nat → Nat → Nat)
    (z : Nat) (xs : List Nat) :
    packedRun delta z xs % 2 =
      (z % 2 + Batch31SymbolEightParity0001.count8 xs) % 2 := by
  have h := congrArg (fun s : Nat × Fin 2 => s.2.val)
    (decode_packedRun delta z xs)
  exact h.trans
    (Batch31SymbolEightParity0001.register_run delta (z / 2) (decode z).2 xs)

private theorem count8_option (extra : Option Nat) :
    Batch31SymbolEightParity0001.count8 extra.toList =
      (match extra with
       | none => 0
       | some symbol => if symbol = 8 then 1 else 0) := by
  cases extra with
  | none => rfl
  | some symbol => rfl

/--
The two word clocks have independent starting indices and pair lists.
Only the supplied output extra pair updates the output clock after the path.
This statement does not identify these lists with any physical relation.
-/
theorem terminal_pair_parities (delta : Nat → Nat → Nat)
    (inputStart outputStart : Nat) (inputPairs outputPairs : List Nat)
    (extra : Option Nat) :
    packedRun delta inputStart inputPairs % 2 =
        (inputStart % 2 +
          Batch31SymbolEightParity0001.count8 inputPairs) % 2 ∧
    packedRun delta (packedRun delta outputStart outputPairs) extra.toList % 2 =
        (outputStart % 2 +
          Batch31SymbolEightParity0001.count8 outputPairs +
          (match extra with
           | none => 0
           | some symbol => if symbol = 8 then 1 else 0)) % 2 := by
  constructor
  · exact packedRun_parity delta inputStart inputPairs
  · calc
      packedRun delta (packedRun delta outputStart outputPairs) extra.toList % 2 =
          (packedRun delta outputStart outputPairs % 2 +
            Batch31SymbolEightParity0001.count8 extra.toList) % 2 :=
        packedRun_parity delta (packedRun delta outputStart outputPairs) extra.toList
      _ = ((outputStart % 2 +
              Batch31SymbolEightParity0001.count8 outputPairs) % 2 +
            Batch31SymbolEightParity0001.count8 extra.toList) % 2 :=
        congrArg
          (fun n : Nat =>
            (n + Batch31SymbolEightParity0001.count8 extra.toList) % 2)
          (packedRun_parity delta outputStart outputPairs)
      _ = (outputStart % 2 +
            Batch31SymbolEightParity0001.count8 outputPairs +
            (match extra with
             | none => 0
             | some symbol => if symbol = 8 then 1 else 0)) % 2 := by
        have he := count8_option extra
        omega

#print axioms decode_encode
#print axioms encode_decode
#print axioms encode_lt
#print axioms packedStep_encode
#print axioms decode_packedStep
#print axioms packedRun_encode
#print axioms decode_packedRun

#print axioms packedStep_lt
#print axioms packedRun_lt
#print axioms terminal_pair_parities

end Agent104.DFASafety.NativeRefinements.Batch31SymbolEightParityPacking0001
