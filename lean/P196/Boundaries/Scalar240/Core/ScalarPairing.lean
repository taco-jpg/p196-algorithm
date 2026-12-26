import P196.Periodic.Rec0.SharpShield.Prefix
import P196.Boundaries.Scalar240.Gauge.GaugeLists

/-! Exact central list pairing for the W20 scalar-stock binder.

These are specializations of the established `P8SharpShield.pairs_frame`.
Normalization and the physical edge exits remain outside this module.
The `window` is exactly the existing physical gauge window, with both
normalized sides retained. No symmetry of `U` or `V` is assumed.
-/

namespace W20ScalarT240.ScalarPairing

open Agent120.Neutral P8SharpShield W20ScalarGauge

/-- A scalar digit stock doubles under mirrored pairing. -/
theorem pairs_scalar_stock (U V : List Nat) (d L : Nat)
    (hlen : U.length = V.length) :
    pairs (U ++ List.replicate L d ++ V) =
      frame (List.zipWith (· + ·) U V.reverse)
        (List.replicate L (2 * d)) := by
  rw [pairs_frame U (List.replicate L d) V hlen]
  simp only [pairs, List.reverse_replicate, List.zipWith_replicate', Nat.two_mul]

/-- At clock zero the physical window appends the doubled stock digit
to the paired cap cells. -/
theorem window_clock_zero (U V : List Nat) (d y : Nat)
    (hlen : U.length = V.length) :
    window 0 y d U V.reverse =
      List.zipWith (· + ·) U V.reverse ++ [2 * d] := by
  change List.zipWith (· + ·) (U ++ [d]) (V.reverse ++ [d]) = _
  rw [List.zipWith_append (by simpa only [List.length_reverse] using hlen)]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, Nat.two_mul]

/-- The actual fixed clock-zero window identifies the paired cap itself. -/
theorem pairs_clock_zero_fixed (U V dst : List Nat) (d y L : Nat)
    (hlen : U.length = V.length)
    (hwindow : window 0 y d U V.reverse = dst ++ [2 * d]) :
    pairs (U ++ List.replicate L d ++ V) =
      frame dst (List.replicate L (2 * d)) := by
  rw [window_clock_zero U V d y hlen] at hwindow
  have hcap : List.zipWith (· + ·) U V.reverse = dst :=
    List.append_cancel_right hwindow
  rw [pairs_scalar_stock U V d L hlen, hcap]

/-- One scalar digit and the aligned upper digit pair to a complete even
frame with the original clock-one window as its exterior. -/
theorem pairs_clock_one_stock_one (U V : List Nat) (d y : Nat)
    (hlen : U.length = V.length) :
    pairs (U ++ [d] ++ V ++ [y]) =
      frame (window 1 y d U V.reverse) [] := by
  have hl : (U ++ [d]).length = (V ++ [y]).length := by
    simp only [List.length_append, List.length_singleton, hlen]
  have hp := pairs_frame (U ++ [d]) [] (V ++ [y]) hl
  simpa only [List.append_nil, List.append_assoc, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    List.cons_append, pairs, List.zipWith_nil_left, window, Nat.one_ne_zero, ite_false] using hp

/-- Two scalar digits leave one doubled digit between the clock-one
window and its reflection. -/
theorem pairs_clock_one_stock_two (U V : List Nat) (d y : Nat)
    (hlen : U.length = V.length) :
    pairs (U ++ [d, d] ++ V ++ [y]) =
      frame (window 1 y d U V.reverse) [2 * d] := by
  have hl : (U ++ [d]).length = (V ++ [y]).length := by
    simp only [List.length_append, List.length_singleton, hlen]
  have hp := pairs_frame (U ++ [d]) [d] (V ++ [y]) hl
  simpa only [List.append_assoc, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append, List.cons_append,
    pairs, List.zipWith_cons_cons, List.zipWith_nil_left, Nat.two_mul,
    window, Nat.one_ne_zero, ite_false] using hp

/-- The fixed clock-one crop moves the terminal scalar coefficient
from both exterior copies into the complete two-cell center. -/
theorem pairs_clock_one_fixed (U V dst : List Nat) (d y s : Nat)
    (hlen : U.length = V.length)
    (hwindow : window 1 y d U V.reverse = dst ++ [s]) :
    pairs (U ++ [d] ++ V ++ [y]) = frame dst [s, s] := by
  rw [pairs_clock_one_stock_one U V d y hlen, hwindow]
  simp only [frame, List.append_nil, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.append_assoc, List.singleton_append,
    List.cons_append]

#print axioms pairs_scalar_stock
#print axioms window_clock_zero
#print axioms pairs_clock_zero_fixed
#print axioms pairs_clock_one_stock_one
#print axioms pairs_clock_one_stock_two
#print axioms pairs_clock_one_fixed

end W20ScalarT240.ScalarPairing
