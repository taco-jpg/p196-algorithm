import P196.TemporalCarry.Window

namespace P196.TemporalCarry

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalWidthGrowth NormalizationBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

example (n : Nat) (d : Nat → Nat) (L N : Nat) (hc : Canonical n d L) :
    orbit n (N+1) + 99 * total (columnSum d L) L N =
      weight (columnSum d L) L N * step n :=
  telescope n d L N hc
#print axioms telescope

example (q : Nat → Nat) (L N : Nat) :
    stays q L N + rises q L N = N ∧ (iterPairs q L N).1 = L + rises q L N :=
  count_partition q L N
#print axioms count_partition

example (q : Nat → Nat) (L N : Nat) :
    weight q L N = 2 ^ stays q L N * 11 ^ rises q L N :=
  weight_formula q L N
#print axioms weight_formula

example (q : Nat → Nat) (L N a b : Nat) (ha : Admissible L q)
    (ht : 2*a + 2 ≤ N ∨ a = 0) (hu : 4*b + 1 ≤ N ∨ b = 0) :
    2^a * 11^b ∣ weight q L N :=
  weight_dvd q L N a b ha ht hu
#print axioms weight_dvd

example (M : Nat) (q : Nat → Nat) (L N : Nat) :
    fold M (sample M q L) N = total q L N % M :=
  fold_eq M q L N
#print axioms fold_eq

example (n : Nat) (d : Nat → Nat) (L N M : Nat)
    (hc : Canonical n d L) (hw : M ∣ weight (columnSum d L) L N) :
    orbit n (N+1) % M = decode M (sample M (columnSum d L) L) N :=
  decode_of_weight n d L N M hc hw
#print axioms decode_of_weight

example (n : Nat) (d : Nat → Nat) (L N a b : Nat)
    (hc : Canonical n d L) (h2 : 2*a + 2 ≤ N ∨ a = 0)
    (h11 : 4*b + 1 ≤ N ∨ b = 0) :
    orbit n (N+1) % (2^a * 11^b) =
      decode (2^a * 11^b) (sample (2^a * 11^b) (columnSum d L) L) N :=
  decode_mixed n d L N a b hc h2 h11
#print axioms decode_mixed

example (s N k : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical (orbit 196 s) d L) (hlen : 4*k+1 ≤ N) :
    orbit 196 (s+(N+1)) % (22^k) =
      decode (22^k) (sample (22^k) (columnSum d L) L) N :=
  decode196 s N k d L hc hlen
#print axioms decode196

end P196.TemporalCarry
