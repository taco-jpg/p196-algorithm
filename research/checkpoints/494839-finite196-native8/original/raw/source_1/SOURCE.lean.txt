import P196.OriginalMotifPrefixCycle
import P196.OriginalMotifPositiveReturn

/-!
A four-step exact MotifDynamics frame return is impossible.
The actual first-three-column return is supplied by the existing prefix
bridge. The accepted saturation budget bounds the original width increase;
the unchanged true center makes that increase even. At four steps the only
possible positive increase is two, so the existing saturated-return theorem
would require four to be divisible by eight.

No original transition, carry certificate, saturation proof, safety loop,
actual196 entry, or finite enumeration is introduced.
-/
namespace P196.OriginalMotifFourObstruction

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifPrefixCycle
open P196.Agent4.Saturation P196.Agent4.WholeWord

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The original whole-word projection of the accepted closed-prefix budget.
The projection setup is credited literally to actual_saturated_prefix_return. -/
theorem actual_closed_prefix_width_bounds (q : Nat → Nat) (L n : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hreturn : prefix3 (iterPairs q L n).2 = prefix3 q) :
    2 * (iterPairs q L n).1 ≤ 2 * L + n ∧
      n + 10 * L ≤ 10 * (iterPairs q L n).1 := by
  let s := fun i => prefix3 (iterPairs q L i).2
  let e := fun i => carry (iterPairs q L i).2 ((iterPairs q L i).1-3)
  have hv : ∀ i < n, Valid (s i) := by
    intro i hi
    have had := CarryHistory.iterPairs_admissible q L i ha
    have hw := iterPairs_width_ge q L i
    exact ⟨had.2.1,had.2.2.1 0 (by omega),had.2.2.1 1 (by omega),
      had.2.2.1 2 (by omega)⟩
  have he : ∀ i < n, e i ≤ 1 := by
    intro i hi
    have had := CarryHistory.iterPairs_admissible q L i ha
    exact carry_bounded (iterPairs q L i).2 (iterPairs q L i).1
      had.2.2.1 ((iterPairs q L i).1-3) (by omega)
  have hs : ∀ i < n, (advance (s i) (e i)).1 = s (i+1) := by
    intro i hi
    exact congrArg Prod.fst (iterPairs_prefix_evolution q L i ha hL)
  have hg : (fun i => (advance (s i) (e i)).2) = overflowAt q L := by
    funext i
    exact congrArg Prod.snd (iterPairs_prefix_evolution q L i ha hL)
  have hclose : s n = s 0 := by simpa [s,iterPairs] using hreturn
  have hid := actual_width_overflow_identity q L n ha
  have hb := closed_prefix_overflow_bounds s e n hv he hs hclose
  rw [hg] at hb
  omega

private theorem folded_width (q : Nat → Nat) (L : Nat) :
    width (foldPrefix L q) = L := by
  by_cases h : L % 2 = 0
  · simp only [width, fullCoefficients, foldPrefix, inputCenter, if_pos h,
      List.length_append, List.length_reverse, List.length_ofFn,
      Option.toList, List.length_nil]
    omega
  · simp only [width, fullCoefficients, foldPrefix, inputCenter, if_neg h,
      List.length_append, List.length_reverse, List.length_ofFn,
      Option.toList, List.length_cons, List.length_nil]
    omega

private theorem frame_width (f : Frame) (k : Nat) :
    width (f.word k) =
      2 * (f.word k).pairs.length + f.center.toList.length := by
  change ((f.word k).pairs ++ f.center.toList ++
    (f.word k).pairs.reverse).length = _
  simp only [List.length_append, List.length_reverse]
  omega

/-- The supplied row, every intermediate row, and the returned true center
are original. The finite room hypothesis excludes using the moving suffix
as if it were part of the stable first-three-column prefix. -/
theorem supplied_motif_no_four_return {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k : Nat) (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hentry : foldPrefix L q = (C.frame i).word k)
    (hroom : 3 ≤
      ((C.frame i).left ++ motifPower (C.frame i).motif (k + 1)).length) :
    C.frame (certificateState C i k 4).1 ≠ C.frame i := by
  intro hreturn
  have hcoords :=
    certificate_return_initial_columns C i k q L 4 3 ha hentry hreturn hroom
  have hlength := congrArg (fun w : Word => w.pairs.length) hentry
  have hL : 3 ≤ L := by
    simp only [foldPrefix, Frame.word, List.length_ofFn,
      List.length_append] at hlength
    simp only [List.length_append] at hroom
    omega
  have hprefix : prefix3 (iterPairs q L 4).2 = prefix3 q := by
    unfold prefix3
    rw [hcoords 0 (by omega), hcoords 1 (by omega), hcoords 2 (by omega)]
  have hbudget := actual_closed_prefix_width_bounds q L 4 ha hL hprefix
  have hfinish := certificate_iterPairs_frame C i k q L ha hentry 4
  rw [hreturn] at hfinish
  have hstart_width :
      L = 2 * ((C.frame i).word k).pairs.length +
        (C.frame i).center.toList.length := by
    calc
      L = width (foldPrefix L q) := (folded_width q L).symm
      _ = width ((C.frame i).word k) := congrArg width hentry
      _ = _ := frame_width (C.frame i) k
  have hfinish_width :
      (iterPairs q L 4).1 =
        2 * ((C.frame i).word (certificateState C i k 4).2).pairs.length +
          (C.frame i).center.toList.length := by
    calc
      (iterPairs q L 4).1 =
          width (foldPrefix (iterPairs q L 4).1 (iterPairs q L 4).2) :=
        (folded_width (iterPairs q L 4).2 (iterPairs q L 4).1).symm
      _ = width ((C.frame i).word (certificateState C i k 4).2) :=
        congrArg width hfinish
      _ = _ := frame_width (C.frame i) (certificateState C i k 4).2
  have hsaturated : 2 * (iterPairs q L 4).1 = 2 * L + 4 := by omega
  have hperiod := actual_saturated_prefix_return q L 4 ha hL hprefix hsaturated
  omega

/-- Three copies make the prefix-room premise automatic for a nonempty
motif. No actual196 entry, safe-language test, or periodic stock assumption
is needed for this finite original-edge obstruction. -/
theorem motif_dynamics_no_four_frame_return {p : Nat}
    (C : MotifDynamics p) (i : Fin p)
    (hmotif : (C.frame i).motif ≠ []) :
    C.frame (certificateState C i 2 4).1 ≠ C.frame i := by
  have hpositive : 0 < (C.frame i).motif.length :=
    List.length_pos_iff.mpr hmotif
  have hroom : 3 ≤
      ((C.frame i).left ++ motifPower (C.frame i).motif (2 + 1)).length := by
    simp only [motifPower, List.length_append, List.length_nil]
    omega
  have hready := (motif_edge_sound (C.edge i) 2).1
  exact supplied_motif_no_four_return C i 2
    (columns ((C.frame i).word 2)) (width ((C.frame i).word 2))
    (ready_admissible hready) (ready_fold hready) hroom

/-- Positive-time return supplies nonemptiness through the separate,
unchanged PositiveReturn theorem. This endpoint has no motif premise. -/
theorem motif_dynamics_no_four_return {p : Nat}
    (C : MotifDynamics p) (i : Fin p) :
    C.frame (certificateState C i 2 4).1 ≠ C.frame i := by
  intro hreturn
  have hmotif :=
    P196.OriginalMotifPositiveReturn.positive_frame_return_nonempty
      C i 2 4 (by decide) hreturn
  exact motif_dynamics_no_four_frame_return C i hmotif hreturn

#print axioms P196.OriginalMotifFourObstruction.actual_closed_prefix_width_bounds
#print axioms P196.OriginalMotifFourObstruction.supplied_motif_no_four_return
#print axioms P196.OriginalMotifFourObstruction.motif_dynamics_no_four_frame_return
#print axioms P196.OriginalMotifFourObstruction.motif_dynamics_no_four_return

end P196.OriginalMotifFourObstruction
