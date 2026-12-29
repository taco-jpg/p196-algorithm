import P196.TemporalCarry.Recover

namespace P196.TemporalCarry

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalWidthGrowth NormalizationBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

example (f : Nat → Nat) (L k r : Nat) (hf : Fits L k r f) :
    2^k ∣ value f L + 99*r :=
  fits_divisibility f L k r hf
#print axioms fits_divisibility

example (f : Nat → Nat) (L k r i : Nat) (hf : Fits L k r f)
    (hi : i ≤ k) (hl : i ≤ L) : partialValue r i = value f i :=
  partial_correct f L k r i hf hi hl
#print axioms partial_correct

example (f : Nat → Nat) (L k r : Nat)
    (hf : Fits L k r f) (hw : L ≤ 2*k) :
    ∀ i, i < L → recover L r i = f i :=
  recover_correct f L k r hf hw
#print axioms recover_correct

example (n W L N k : Nat) (d e : Nat → Nat)
    (hc : Canonical n d W) (ht : Canonical (orbit n N) e L)
    (hN : 2*k+2 ≤ N) (hw : L ≤ 2*k)
    (ho : carry (columnSum e L) L = 1) (hp : Palindrome (orbit n (N+1))) :
    let a := recover L (key k (columnSum d W) W N)
    (∀ i, i < L → a i = columnSum e L i) ∧ value a L = orbit n (N+1) :=
  growing_recover n W L N k d e hc ht hN hw ho hp
#print axioms growing_recover

end P196.TemporalCarry
