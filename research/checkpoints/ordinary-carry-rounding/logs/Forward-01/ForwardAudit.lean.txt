import P196.TemporalCarry.Forward

namespace P196.TemporalCarry

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalWidthGrowth NormalizationBridge LychrelCertificates

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

example (n : Nat) (d : Nat → Nat) (L N k : Nat)
    (hc : Canonical n d L) (hlen : 6*k+4 ≤ N) :
    10^k * orbit n (N+1) < 10^L * weight (columnSum d L) L N :=
  scaled_remainder n d L N k hc hlen
#print axioms scaled_remainder

example (n : Nat) (d : Nat → Nat) (L N : Nat)
    (hc : Canonical n d L) (hlen : 6*L+4 ≤ N) :
    recover (total (columnSum d L) L N) (weight (columnSum d L) L N) = step n :=
  recover_step n d L N hc hlen
#print axioms recover_step

example (n m : Nat) (d e : Nat → Nat) (L N M : Nat)
    (hn : Canonical n d L) (hm : Canonical m e L)
    (hN : 6*L+4 ≤ N) (hM : 6*L+4 ≤ M) :
    recover (total (columnSum d L) L N) (weight (columnSum d L) L N) =
      recover (total (columnSum e L) L M) (weight (columnSum e L) L M) ↔
    ∀ i, i < L → columnSum d L i = columnSum e L i :=
  recover_eq_iff_pairs n m d e L N M hn hm hN hM
#print axioms recover_eq_iff_pairs

example (n : Nat) (d : Nat → Nat) (L N : Nat)
    (hc : Canonical n d L) (hlen : 6*L+4 ≤ N) :
    Palindrome (step n) ↔
      hitTest (carry (columnSum d L) L) (code (columnSum d L) L)
        (total (columnSum d L) L N) (weight (columnSum d L) L N) :=
  step_palindrome_iff_test n d L N hc hlen
#print axioms step_palindrome_iff_test

example (s N : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical (orbit 196 s) d L) (hlen : 6*L+4 ≤ N) :
    Palindrome (orbit 196 (s+1)) ↔
      hitTest (carry (columnSum d L) L) (code (columnSum d L) L)
        (total (columnSum d L) L N) (weight (columnSum d L) L N) :=
  palindrome196_iff_test s N d L hc hlen
#print axioms palindrome196_iff_test

end P196.TemporalCarry
