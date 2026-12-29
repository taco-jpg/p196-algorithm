import P196.Direct196Nongrowth.TerminalElevenGlobalFifth

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000ElevenTerminalFifth
open P196.Direct196Nongrowth.TerminalElevenGlobalFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

/-- Complete named scalar contract. -/
example
    (g e b d x y z w : Nat)
    (hg : g ≤ 18) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hE : e = (g + 1) % 10 + (11 + (g + x) / 10) % 10)
    (hReverse : 0 = (e + y) / 10)
    (hB : b = e % 10 + (e + y) % 10)
    (hW : w = (b + z) / 10)
    (hD : d = b % 10 + (b + z) % 10)
    (hLow : d ≤ 9) :
    ElevenGlobalFifthScalars g e b d x y z w :=
  eleven_global_fifth_scalars g e b d x y z w hg hx hy hz hE hReverse hB hW hD hLow

/-- Complete scalar contract with the new predicate expanded. -/
example
    (g e b d x y z w : Nat)
    (hg : g ≤ 18) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hE : e = (g + 1) % 10 + (11 + (g + x) / 10) % 10)
    (hReverse : 0 = (e + y) / 10)
    (hB : b = e % 10 + (e + y) % 10)
    (hW : w = (b + z) / 10)
    (hD : d = b % 10 + (b + z) % 10)
    (hLow : d ≤ 9) :
    (fun (g e b d x y z w : Nat) =>
  (g = 0 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨
    g = 9 ∨ g = 11 ∨ g = 12 ∨ g = 13 ∨ g = 14) ∧
  (w = 0 ↔ g = 0 ∨ g = 9) ∧ w ≤ 1 ∧
  (g = 0 → y = 0 ∧ e = 2 ∧ b = 4 ∧ d = 8 + z) ∧
  (g = 9 →
    (x = 0 ∧ e = 1 ∧ b = 2 + y ∧ d = 4 + 2 * y + z) ∨
    (x = 1 ∧ y = 0 ∧ e = 2 ∧ b = 4 ∧ d = 8 + z)) ∧
  ((g = 2 ∨ g = 11) → y = 1 ∧ z = 1 ∧ e = 4 ∧ b = 9 ∧ d = 9) ∧
  ((g = 3 ∨ g = 12) → e = 5 ∧ b = 10 + y ∧ d = 2 * y + z) ∧
  ((g = 4 ∨ g = 13) → e = 6 ∧ b = 12 + y ∧ d = 4 + 2 * y + z) ∧
  ((g = 5 ∨ g = 14) → y = 0 ∧ e = 7 ∧ b = 14 ∧ d = 8 + z)) g e b d x y z w :=
  eleven_global_fifth_scalars g e b d x y z w hg hx hy hz hE hReverse hB hW hD hLow

/-- Complete named physical contract, including the whole prior terminal result. -/
example
    (g d : Nat → Nat) (N : Nat)
    (hg : Admissible N g) (hN : 5 ≤ N)
    (hg0 : g 0 = 10) (hg1 : g 1 = 9) (hg2 : g 2 = 9) (hg3 : g 3 = 11)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hOld : ElevenTerminalPorts g d N)
    (hMap4 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 4 = d 4)
    (hD4 : d 4 ≤ 9) :
    ElevenTerminalPorts g d N ∧ ElevenGlobalFifthResult g d N :=
  physical_terminal_eleven_global_fifth g d N hg hN hg0 hg1 hg2 hg3 hcG hcE hcB hOld hMap4 hD4

/-- Complete physical contract with both prior ports and all new predicates expanded. -/
example
    (g d : Nat → Nat) (N : Nat)
    (hg : Admissible N g) (hN : 5 ≤ N)
    (hg0 : g 0 = 10) (hg1 : g 1 = 9) (hg2 : g 2 = 9) (hg3 : g 3 = 11)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hOld : (fun (g d : Nat → Nat) (N : Nat) =>
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  d 2 = 0 ∧ carry e (N - 3) = 0 ∧
  d 3 = 8 + carry b (N - 3) ∧ g 4 ≠ 8) g d N)
    (hMap4 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 4 = d 4)
    (hD4 : d 4 ≤ 9) :
    (fun (g d : Nat → Nat) (N : Nat) =>
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  d 2 = 0 ∧ carry e (N - 3) = 0 ∧
  d 3 = 8 + carry b (N - 3) ∧ g 4 ≠ 8) g d N ∧ (fun (g d : Nat → Nat) (N : Nat) =>
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  carry g 4 = 1 ∧ carry g (N - 3) = 1 ∧ e 3 = 2 ∧
  carry e 4 = 0 ∧ carry b 4 = 0 ∧
  carry g (N - 4) = (g 4 + carry g (N - 5)) / 10 ∧
  e 4 = (g 4 + 1) % 10 + (11 + carry g (N - 4)) % 10 ∧
  0 = (e 4 + carry e (N - 4)) / 10 ∧
  b 4 = e 4 % 10 + (e 4 + carry e (N - 4)) % 10 ∧
  carry b (N - 3) = (b 4 + carry b (N - 4)) / 10 ∧
  d 4 = b 4 % 10 + (b 4 + carry b (N - 4)) % 10 ∧
  (fun (g e b d x y z w : Nat) =>
  (g = 0 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨
    g = 9 ∨ g = 11 ∨ g = 12 ∨ g = 13 ∨ g = 14) ∧
  (w = 0 ↔ g = 0 ∨ g = 9) ∧ w ≤ 1 ∧
  (g = 0 → y = 0 ∧ e = 2 ∧ b = 4 ∧ d = 8 + z) ∧
  (g = 9 →
    (x = 0 ∧ e = 1 ∧ b = 2 + y ∧ d = 4 + 2 * y + z) ∨
    (x = 1 ∧ y = 0 ∧ e = 2 ∧ b = 4 ∧ d = 8 + z)) ∧
  ((g = 2 ∨ g = 11) → y = 1 ∧ z = 1 ∧ e = 4 ∧ b = 9 ∧ d = 9) ∧
  ((g = 3 ∨ g = 12) → e = 5 ∧ b = 10 + y ∧ d = 2 * y + z) ∧
  ((g = 4 ∨ g = 13) → e = 6 ∧ b = 12 + y ∧ d = 4 + 2 * y + z) ∧
  ((g = 5 ∨ g = 14) → y = 0 ∧ e = 7 ∧ b = 14 ∧ d = 8 + z)) (g 4) (e 4) (b 4) (d 4)
    (carry g (N - 5)) (carry e (N - 4)) (carry b (N - 4))
    (carry b (N - 3)) ∧
  (d 3 = 8 ↔ g 4 = 0 ∨ g 4 = 9)) g d N :=
  physical_terminal_eleven_global_fifth g d N hg hN hg0 hg1 hg2 hg3 hcG hcE hcB hOld hMap4 hD4

#print axioms P196.Direct196Nongrowth.TerminalElevenGlobalFifth.eleven_global_fifth_scalars
#print axioms P196.Direct196Nongrowth.TerminalElevenGlobalFifth.physical_terminal_eleven_global_fifth
