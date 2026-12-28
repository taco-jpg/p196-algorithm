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

#print axioms decode_encode
#print axioms encode_decode
#print axioms encode_lt
#print axioms packedStep_encode
#print axioms decode_packedStep
#print axioms packedRun_encode
#print axioms decode_packedRun

end Agent104.DFASafety.NativeRefinements.Batch31SymbolEightParityPacking0001
