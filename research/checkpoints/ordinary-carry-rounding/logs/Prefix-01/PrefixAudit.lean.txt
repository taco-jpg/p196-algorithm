import P196.TemporalCarry.Prefix

namespace P196.TemporalCarry

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalWidthGrowth NormalizationBridge LychrelCertificates

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

example (q r : Nat → Nat) (L p : Nat)
    (hg : carry q L = carry r L)
    (hb : ∀ i, i ≤ L → i ≤ p → carry q i = carry r i) :
    probe q L p = probe r L p :=
  probe_congr q r L p hg hb
#print axioms probe_congr

example (q : Nat → Nat) (L p : Nat) (ha : Admissible L q) :
    10^L * probe q L p ≤ 10^p * code q L ∧
    9*(10^p * code q L) < 9*(10^L * probe q L p) + 10^L :=
  probe_bound q L p ha
#print axioms probe_bound

example (q : Nat → Nat) (L p N : Nat) (ha : Admissible L q) :
    10^L * partialTotal q L p N ≤ 10^p * total q L N ∧
    9*(10^p * total q L N) + 10^(iterPairs q L N).1 ≤
      9*(10^L * partialTotal q L p N) + 10^L * weight q L N :=
  partial_bound q L p N ha
#print axioms partial_bound

example (q r : Nat → Nat) (L M p N : Nat)
    (hr : ∀ t, t < N → rate q L t = rate r M t)
    (hp : ∀ t, t < N →
      probe (iterPairs q L t).2 (iterPairs q L t).1 p =
      probe (iterPairs r M t).2 (iterPairs r M t).1 p) :
    partialTotal q L p N = partialTotal r M p N ∧ weight q L N = weight r M N ∧
    rises q L N = rises r M N :=
  partial_congr q r L M p N hr hp
#print axioms partial_congr

example (n : Nat) (d : Nat → Nat) (L p N : Nat)
    (hc : Canonical n d L) (hlen : 6*p+4 ≤ N) :
    99*(10^L * partialTotal (columnSum d L) L p N) <
      weight (columnSum d L) L N * (10^p * step n) ∧
    weight (columnSum d L) L N * (10^p * step n) <
      99*(10^L * partialTotal (columnSum d L) L p N) +
        12*(10^L * weight (columnSum d L) L N) :=
  step_band n d L p N hc hlen
#print axioms step_band

example (n : Nat) (d : Nat → Nat) (L p N : Nat)
    (hc : Canonical n d L) (hlen : 6*p+4 ≤ N)
    (hg : carry (columnSum d L) L = 1) (hpal : Palindrome (step n)) :
    11 * probe (columnSum d L) L p * weight (columnSum d L) L N <
      99 * partialTotal (columnSum d L) L p N + 12 * weight (columnSum d L) L N ∧
    81 * partialTotal (columnSum d L) L p N <
      (9 * probe (columnSum d L) L p + 1) * weight (columnSum d L) L N :=
  growing_prefix_guard n d L p N hc hlen hg hpal
#print axioms growing_prefix_guard

end P196.TemporalCarry
