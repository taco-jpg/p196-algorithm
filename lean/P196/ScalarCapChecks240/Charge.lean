import P196.ScalarCapChecks240.Spec
import P196.Drafts.D20261015Agent2ComplementarySearchAlternatingCharge.AlternatingCharge

/-!
Exact alternating-charge transport for the original W20 scalar T240 checker.
The modular normalization law is reused from Agent2Exterior; this file only
identifies the W20 normalization and binds the actual raw window and crop.
No existence of an accepted cycle, universal shielding, or P196 conclusion
is asserted.
-/

namespace W20ScalarT240

open Agent2Exterior

/-- The original finite checker uses the repository normalization verbatim. -/
theorem norm_eq_normalize (P : List Nat) (c : Nat) :
    norm P c = Agent2Exterior.normalize P c := by
  induction P generalizing c with
  | nil => rfl
  | cons x xs ih =>
      simp only [norm, Agent2Exterior.normalize, ih]

/-- Charge after a clock-one edge, using its actual W20 frame and crop. -/
def resetCharge (sigma : Int) (t : Nat) : Int :=
  let R := (leftLow t (cut t) : Int) - (leftHigh t (cut t) : Int) +
    (leftHighDigit t (cut t + 19) : Int) + sigma * (scalarDigit t : Int)
  if advance t = 1 then
    ((leftRow ((t + 1) % 240)).getD (cut t % 20) 0 : Int) - R
  else
    R - sigma * (scalar ((t + 1) % 240) : Int)

private theorem map_range_getD (P : List Nat) :
    (List.range P.length).map (fun i => P.getD i 0) = P := by
  induction P with
  | nil => rfl
  | cons x xs ih =>
      simpa only [List.length_cons, List.range_succ_eq_map, List.map_cons,
        List.map_map, Function.comp_def, List.getD_cons_zero,
        List.getD_cons_succ] using congrArg (List.cons x) ih

private theorem map_range_zip (n : Nat) (P Q : List Nat)
    (hP : P.length = n) (hQ : Q.length = n) :
    (List.range n).map (fun i => P.getD i 0 + Q.getD i 0) =
      List.zipWith (· + ·) P Q := by
  have hp : (List.range n).map (fun i => P.getD i 0) = P := by
    simpa only [hP] using map_range_getD P
  have hq : (List.range n).map (fun i => Q.getD i 0) = Q := by
    simpa only [hQ] using map_range_getD Q
  calc
    (List.range n).map (fun i => P.getD i 0 + Q.getD i 0) =
        List.zipWith (· + ·)
          ((List.range n).map (fun i => P.getD i 0))
          ((List.range n).map (fun i => Q.getD i 0)) := by
      rw [List.zipWith_map, List.zipWith_self]
    _ = List.zipWith (· + ·) P Q := by rw [hp, hq]

private theorem shifted_window (n : Nat) (hn : 0 < n)
    (P Q : List Nat) (hP : P.length = n) (hQ : Q.length = n)
    (p d : Nat) :
    (List.range n).map
        (fun i => P.getD i 0 + if i = 0 then p else Q.getD (i - 1) 0) ++
        [d + Q.getD (n - 1) 0] =
      List.zipWith (· + ·) (P ++ [d]) (p :: Q) := by
  rw [← map_range_zip (n + 1) (P ++ [d]) (p :: Q)
    (by simp only [List.length_append, List.length_singleton, hP])
    (by simp only [List.length_cons, hQ])]
  rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
  apply congr
  · apply congrArg List.append
    apply List.map_congr_left
    intro i hi
    have hiP : i < P.length := by
      have hi' := List.mem_range.mp hi
      omega
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_left hiP, List.getElem?_cons]
    by_cases hz : i = 0 <;> simp [hz]
  · have hn0 : n ≠ 0 := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right,
      hP, List.getElem?_cons, hn0]

private theorem rawWindow_length (width t : Nat) (src : List Nat) :
    (rawWindow width t src).length = width + 1 := by
  simp only [rawWindow, List.length_append, List.length_map,
    List.length_range, List.length_singleton]

private theorem rawWindow_clock_zero (width t : Nat) (src : List Nat)
    (hs : src.length = width) (hg : clock t = 0) :
    rawWindow width t src =
      List.zipWith (· + ·) (norm src (leftLow t (cut t))).1
        (norm src.reverse (scalarCarry t)).1.reverse ++
        [scalarDigit t + scalarDigit t] := by
  simp only [rawWindow, hg, ite_true]
  rw [map_range_zip width _ _]
  · simp only [norm_eq_normalize, normalize_length, hs]
  · simp only [List.length_reverse, norm_eq_normalize, normalize_length, hs]

private theorem rawWindow_clock_one (width t : Nat) (src : List Nat)
    (hw : 0 < width) (hs : src.length = width) (hg : clock t = 1) :
    rawWindow width t src =
      List.zipWith (· + ·)
        ((norm src (leftLow t (cut t))).1 ++ [scalarDigit t])
        (leftHighDigit t (cut t + 19) ::
          (norm src.reverse (scalarCarry t)).1.reverse) := by
  simp only [rawWindow, hg, Nat.one_ne_zero, ite_false]
  apply shifted_window width hw
  · simp only [norm_eq_normalize, normalize_length, hs]
  · simp only [List.length_reverse, norm_eq_normalize, normalize_length, hs]

private theorem raw_clock_one_charge (width t : Nat) (src : List Nat)
    (hw : 0 < width) (hs : src.length = width)
    (hlo : (norm src (leftLow t (cut t))).2 = scalarCarry t)
    (hhi : (norm src.reverse (scalarCarry t)).2 = leftHigh t (cut t))
    (hg : clock t = 1) :
    alternatingSum (rawWindow width t src) % 11 =
      ((leftLow t (cut t) : Int) - (leftHigh t (cut t) : Int) +
        (leftHighDigit t (cut t + 19) : Int) +
        paritySign width * (scalarDigit t : Int)) % 11 := by
  have hl : (norm src (leftLow t (cut t))).1.length = width := by
    simp only [norm_eq_normalize, normalize_length, hs]
  have hr : (norm src.reverse (scalarCarry t)).1.length = width := by
    simp only [norm_eq_normalize, normalize_length, List.length_reverse, hs]
  have hD := normalize_alternating_mod11 src (leftLow t (cut t))
  have hR := normalize_alternating_mod11 src.reverse (scalarCarry t)
  simp only [← norm_eq_normalize, hlo, hs] at hD
  simp only [← norm_eq_normalize, hhi, alternatingSum_reverse,
    List.length_reverse, hs] at hR
  rw [rawWindow_clock_one width t src hw hs hg]
  rw [alternatingSum_zip_add _ _ (by
    simp only [List.length_append, List.length_singleton, List.length_cons,
      List.length_nil, List.length_reverse, hl, hr])]
  simp only [alternatingSum_append, alternatingSum_reverse, alternatingSum,
    Int.sub_zero, hl, hr]
  rcases paritySign_cases width with hp | hp <;>
    simp only [hp, Int.one_mul, Int.neg_one_mul, Int.neg_neg] at * <;> omega

/-- Nongrowing clock transport from one accepted original W20 edge. -/
theorem edge_charge_clock_zero (width t : Nat) (src dst : List Nat)
    (h : edgeB width t src dst = true) (hg : clock t = 0) :
    alternatingSum dst % 11 =
      (2 * alternatingSum src + (leftLow t (cut t) : Int) +
        (leftHigh t (cut t) : Int) -
        2 * paritySign width * (scalarCarry t : Int)) % 11 := by
  simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hw, hs⟩, hd⟩, hb⟩, hdb⟩, hlo⟩, hhi⟩, hout⟩
  have hm : advance t ≠ 1 := by
    intro hm
    have ht4 : t % 4 = 0 := by
      by_cases ht : t % 4 = 0
      · exact ht
      · simp [advance, ht] at hm
    have ht2 : t % 2 = 0 := by omega
    simp [clock, ht2] at hg
  simp only [hm, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hout
  have hl : (norm src (leftLow t (cut t))).1.length = width := by
    simp only [norm_eq_normalize, normalize_length, hs]
  have hr : (norm src.reverse (scalarCarry t)).1.length = width := by
    simp only [norm_eq_normalize, normalize_length, List.length_reverse, hs]
  have hz :
      (List.zipWith (· + ·) (norm src (leftLow t (cut t))).1
        (norm src.reverse (scalarCarry t)).1.reverse).length = width := by
    simp only [List.length_zipWith, List.length_reverse, hl, hr, Nat.min_self]
  have hd' : dst = List.zipWith (· + ·)
      (norm src (leftLow t (cut t))).1
      (norm src.reverse (scalarCarry t)).1.reverse := by
    have ht := hout.1
    rw [rawWindow_clock_zero width t src hs hg, ← hz, List.take_left] at ht
    exact ht.symm
  have hD := normalize_alternating_mod11 src (leftLow t (cut t))
  have hR := normalize_alternating_mod11 src.reverse (scalarCarry t)
  simp only [← norm_eq_normalize, hlo, hs] at hD
  simp only [← norm_eq_normalize, hhi, alternatingSum_reverse,
    List.length_reverse, hs] at hR
  rw [hd', alternatingSum_zip_add _ _ (by
    simp only [List.length_reverse, hl, hr])]
  simp only [alternatingSum_reverse, hr]
  rcases paritySign_cases width with hp | hp <;>
    simp only [hp, Int.one_mul, Int.neg_one_mul, Int.neg_neg,
      Int.mul_one, Int.mul_neg_one] at * <;> omega

/-- Clock-one charge reset, retaining the accepted moving or fixed crop. -/
theorem edge_charge_clock_one (width t : Nat) (src dst : List Nat)
    (h : edgeB width t src dst = true) (hg : clock t = 1) :
    alternatingSum dst % 11 = resetCharge (paritySign width) t % 11 := by
  simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hw, hs⟩, hd⟩, hb⟩, hdb⟩, hlo⟩, hhi⟩, hout⟩
  have hraw := raw_clock_one_charge width t src hw hs hlo hhi hg
  have hlen := rawWindow_length width t src
  by_cases hm : advance t = 1
  · simp only [hm, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hout
    have hform : rawWindow width t src =
        (leftRow ((t + 1) % 240)).getD (cut t % 20) 0 :: dst := by
      cases hr : rawWindow width t src with
      | nil => simp only [hr, List.length_nil] at hlen; omega
      | cons x xs =>
          have hx : x = (leftRow ((t + 1) % 240)).getD (cut t % 20) 0 := by
            simpa only [hr, List.getD_cons_zero] using hout.1
          have hxs : xs = dst := by
            simpa only [hr, List.drop_succ_cons, List.drop_zero] using hout.2
          simp only [hr, hx, hxs]
    rw [hform] at hraw
    simp only [alternatingSum] at hraw
    simp only [resetCharge, hm, ite_true]
    omega
  · simp only [hm, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hout
    have hform : rawWindow width t src = dst ++ [scalar ((t + 1) % 240)] := by
      rcases List.eq_nil_or_concat (rawWindow width t src) with hz | ⟨P, x, hp⟩
      · simp only [hz, List.length_nil] at hlen; omega
      · rw [List.concat_eq_append] at hp
        have hpL : P.length = width := by
          have hh := congrArg List.length hp
          simp only [List.length_append, List.length_singleton] at hh
          omega
        have hpD : P = dst := by
          have hh := hout.1
          rw [hp, ← hpL, List.take_left] at hh
          exact hh
        have hx : x = scalar ((t + 1) % 240) := by
          have hh := hout.2
          rw [hp, ← hpL] at hh
          simpa only [List.getD_eq_getElem?_getD,
            List.getElem?_concat_length, Option.getD_some] using hh
        simpa only [hpD, hx] using hp
    rw [hform, alternatingSum_append] at hraw
    simp only [hd, alternatingSum, Int.sub_zero] at hraw
    simp only [resetCharge, hm, ite_false]
    omega

/-- Complete modulo-eleven transport for the original accepted W20 edge. -/
theorem edge_charge_mod11 (width t : Nat) (src dst : List Nat)
    (h : edgeB width t src dst = true) :
    alternatingSum dst % 11 =
      (if clock t = 0 then
        2 * alternatingSum src + (leftLow t (cut t) : Int) +
          (leftHigh t (cut t) : Int) -
          2 * paritySign width * (scalarCarry t : Int)
      else resetCharge (paritySign width) t) % 11 := by
  have hc : clock t = 0 ∨ clock t = 1 := by
    by_cases ht : t % 2 = 0 <;> simp [clock, ht]
  rcases hc with hg | hg
  · simpa only [hg, ite_true] using edge_charge_clock_zero width t src dst h hg
  · simpa only [hg, Nat.one_ne_zero, ite_false] using
      edge_charge_clock_one width t src dst h hg

#print axioms norm_eq_normalize
#print axioms edge_charge_clock_zero
#print axioms edge_charge_clock_one
#print axioms edge_charge_mod11

end W20ScalarT240
