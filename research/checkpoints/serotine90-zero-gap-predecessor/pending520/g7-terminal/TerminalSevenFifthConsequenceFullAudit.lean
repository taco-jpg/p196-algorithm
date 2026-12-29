import P196.Direct196Nongrowth.TerminalSevenFifthConsequence
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalSevenFifthConsequence
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (g e b d3 d4 x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hG : g = 10 ∨ g = 11) (hE : e = g % 10 + 8)
    (hEBack : 0 = (e + x) / 10)
    (hB : b = (e + 1) % 10 + (e + x) % 10)
    (hBack : z = (b + y) / 10) (hD3 : d3 = 8 + z)
    (hD4 : d4 = (b + 1) % 10 + (b + y) % 10) :
    ((g = 10 → e = 8 ∧ b = 17 + x ∧ z = 1 ∧ d3 = 9 ∧ d4 = 15 + 2 * x + y) ∧
  (g = 11 → e = 9 ∧ x = 0 ∧ b = 9 ∧ z = y ∧
    ((y = 0 ∧ d3 = 8 ∧ d4 = 9) ∨ (y = 1 ∧ d3 = 9 ∧ d4 = 0))) ∧
  (d4 ≤ 9 → g = 11)) := by
  exact seven_fifth_terminal_scalars g e b d3 d4 x y z hx hy hG hE hEBack hB hBack hD3 hD4

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 5 ≤ N)
    (hg0 : g 0 = 10) (hg1 : g 1 = 9) (hg2 : g 2 = 9) (hg3 : g 3 = 7)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD3 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 3 ≤ 9)
    (hSmall : g 4 = 10 ∨ g 4 = 11) :
    (let e := nextColumns g N
    let b := nextColumns e (N + 1)
    let d := nextColumns b (N + 1)
    carry g (N - 3) = (g 3 + carry g (N - 4)) / 10 ∧
    (fun (g x y z : Nat) =>
  let h := (g + x) / 10
  let e := g + 10 - 9 * h - 10 * ((g + 1) / 10)
  let p := (e + y) / 10
  let e2 := 9 - 9 * h
  let p2 := (e2 + p) / 10
  let b2 := 2 * e2 + p - 10 * p2
  let b := 2 * e + y - 10 * (e / 10 + p)
  let q := (b + z) / 10
  let q2 := (b2 + q) / 10
  let d2 := 2 * b2 + q - 10 * (b2 / 10 + q2)
  let d := 2 * b + b2 / 10 + z - 10 * ((b + b2 / 10) / 10 + q)
  (d2, d)) (g 3) (carry g (N - 4))
      (carry e (N - 3)) (carry b (N - 3)) = (d 2, d 3)) ∧ (let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let d := nextColumns b (N + 1)
  e 3 = 17 ∧ carry e 4 = 1 ∧ carry b 4 = 1 ∧ carry e (N - 3) = 0 ∧
  (fun (g e b d3 d4 x y z : Nat) =>
(g = 10 → e = 8 ∧ b = 17 + x ∧ z = 1 ∧ d3 = 9 ∧ d4 = 15 + 2 * x + y) ∧
  (g = 11 → e = 9 ∧ x = 0 ∧ b = 9 ∧ z = y ∧
    ((y = 0 ∧ d3 = 8 ∧ d4 = 9) ∨ (y = 1 ∧ d3 = 9 ∧ d4 = 0))) ∧
  (d4 ≤ 9 → g = 11)) (g 4) (e 4) (b 4) (d 3) (d 4)
    (carry e (N - 4)) (carry b (N - 4)) (carry b (N - 3))) := by
  exact physical_terminal_seven_fifth_consequence g N hg hN hg0 hg1 hg2 hg3 hcG hcE hcB hD3 hSmall

#print axioms P196.Direct196Nongrowth.TerminalSevenFifthConsequence.seven_fifth_terminal_scalars
#print axioms P196.Direct196Nongrowth.TerminalSevenFifthConsequence.physical_terminal_seven_fifth_consequence
