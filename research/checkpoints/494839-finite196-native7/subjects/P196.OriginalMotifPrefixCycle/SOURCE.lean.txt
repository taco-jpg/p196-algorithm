import P196.OriginalMotifCertificate
import P196.CarrySwitchOriginalSixPrefixObstruction

/-!
Exact finite-prefix transport for unchanged original motif edges.
The only new dynamics argument iterates the accepted MotifEdge endpoint along
the original iterPairs state, including its changing width and true center.
A returned frame stabilizes every prefix already inside the initial left
segment and motif copies. Three copies of a nonempty motif therefore exclude
a six-step frame return by the existing actual_no_six_return theorem.

No safety or monitor-loop premise is required. No certificate witness,
actual196 entry, safety test, or finite enumeration is created.
The NoSix supplier remains subject to its separate original native result.
-/
namespace P196.OriginalMotifPrefixCycle

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate
open P196.OriginalArithmeticGuard (stepWord_foldPrefix)
open P196.Agent4.WholeWord (prefix3)
open P196.Root494839.SixPrefixObstruction (actual_no_six_return)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Finite original edge data only. Safety and monitor-loop fields are absent. -/
structure MotifDynamics (p : Nat) where
  frame : Fin p → Frame
  next : Fin p → Fin p
  edge : ∀ i, MotifEdge (frame i) (frame (next i))

/-- Every accepted MotifCertificate supplies the smaller exact edge interface. -/
def certificateDynamics {p : Nat} (C : MotifCertificate p) : MotifDynamics p :=
  ⟨C.frame, C.next, C.edge⟩

/-- The exact finite edge itinerary and its accumulated nonnegative offset. -/
def certificateState {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k : Nat) : Nat → Fin p × Nat
  | 0 => (i, k)
  | t + 1 =>
      let s := certificateState C i k t
      (C.next s.1, s.2 + (C.edge s.1).added)

/-- Literal private adapter credited to accepted OriginalMotifCertificate. -/
private theorem motifPower_add (B : List Nat) (m n : Nat) :
    motifPower B (m + n) = motifPower B m ++ motifPower B n := by
  induction m with
  | zero => simp [motifPower]
  | succ m ih =>
    simpa only [Nat.succ_add, motifPower, List.append_assoc] using
      congrArg (fun xs : List Nat => B ++ xs) ih

private theorem frame_pairs_add (f : Frame) (k added : Nat) :
    (f.word (k + added)).pairs =
      (f.left ++ motifPower f.motif (k + 1)) ++
        (motifPower f.motif added ++ f.right) := by
  change (f.left ++ motifPower f.motif (k + added + 1)) ++ f.right = _
  rw [show k + added + 1 = (k + 1) + added by omega, motifPower_add]
  simp only [List.append_assoc]

/-- Every column strictly inside the old prefix remains literal after growth.
The bound concerns the left segment plus the existing positive motif copies,
so the suffix and true center are not silently used as stable columns. -/
theorem frame_prefix_stable (f : Frame) (k added m : Nat)
    (hroom : m ≤ (f.left ++ motifPower f.motif (k + 1)).length) :
    ∀ j, j < m →
      (f.word (k + added)).pairs.getD j 0 =
        (f.word k).pairs.getD j 0 := by
  intro j hj
  have hleft : j < (f.left ++ motifPower f.motif (k + 1)).length :=
    Nat.lt_of_lt_of_le hj hroom
  rw [frame_pairs_add]
  change
    ((f.left ++ motifPower f.motif (k + 1)) ++
      (motifPower f.motif added ++ f.right)).getD j 0 =
    ((f.left ++ motifPower f.motif (k + 1)) ++ f.right).getD j 0
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hleft]

private theorem initial_copies_le {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k t : Nat) :
    k ≤ (certificateState C i k t).2 := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    change k ≤ (certificateState C i k t).2 +
      (C.edge (certificateState C i k t).1).added
    omega

/-- Exact actual iteration, not an assumed pair of matching endpoint rows.
All intermediate widths and centers come from the original iterPairs state. -/
theorem certificate_iterPairs_frame {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k : Nat) (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hentry : foldPrefix L q = (C.frame i).word k) :
    ∀ t,
      foldPrefix (iterPairs q L t).1 (iterPairs q L t).2 =
        (C.frame (certificateState C i k t).1).word
          (certificateState C i k t).2 := by
  intro t
  induction t with
  | zero => exact hentry
  | succ t ih =>
    change
      foldPrefix (nextWidth (iterPairs q L t).2 (iterPairs q L t).1)
        (nextColumns (iterPairs q L t).2 (iterPairs q L t).1) =
      (C.frame (C.next (certificateState C i k t).1)).word
        ((certificateState C i k t).2 +
          (C.edge (certificateState C i k t).1).added)
    rw [← stepWord_foldPrefix (CarryHistory.iterPairs_admissible q L t ha), ih]
    exact (motif_edge_sound (C.edge (certificateState C i k t).1)
      (certificateState C i k t).2).2

/-- Direct ofFn projection: no assumption about out-of-width default values. -/
private theorem fold_pairs_getD (q : Nat → Nat) (L j : Nat)
    (hj : j < L / 2) :
    (foldPrefix L q).pairs.getD j 0 = q j := by
  simp only [foldPrefix, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dif_pos hj, Option.getD_some]

/-- An exact frame return forces the SAME initial actual prefix to return.
The finite room bound supplies both required in-range half-row indices. -/
theorem certificate_return_initial_columns {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k : Nat) (q : Nat → Nat) (L t m : Nat)
    (ha : Admissible L q)
    (hentry : foldPrefix L q = (C.frame i).word k)
    (hreturn : C.frame (certificateState C i k t).1 = C.frame i)
    (hroom : m ≤
      ((C.frame i).left ++ motifPower (C.frame i).motif (k + 1)).length) :
    ∀ j, j < m → (iterPairs q L t).2 j = q j := by
  have hle := initial_copies_le C i k t
  let added := (certificateState C i k t).2 - k
  have hk : (certificateState C i k t).2 = k + added := by
    dsimp only [added]
    omega
  have hfinish :
      foldPrefix (iterPairs q L t).1 (iterPairs q L t).2 =
        (C.frame i).word (k + added) := by
    rw [certificate_iterPairs_frame C i k q L ha hentry t, hreturn, hk]
  have hstart_length :
      ((C.frame i).word k).pairs.length = L / 2 := by
    rw [← hentry]
    simp only [foldPrefix, List.length_ofFn]
  have hfinish_length :
      ((C.frame i).word (k + added)).pairs.length =
        (iterPairs q L t).1 / 2 := by
    rw [← hfinish]
    simp only [foldPrefix, List.length_ofFn]
  have hstart_room : m ≤ ((C.frame i).word k).pairs.length := by
    change m ≤
      (((C.frame i).left ++ motifPower (C.frame i).motif (k + 1)) ++
        (C.frame i).right).length
    rw [List.length_append]
    omega
  have hfinish_room : m ≤ ((C.frame i).word (k + added)).pairs.length := by
    rw [frame_pairs_add, List.length_append]
    omega
  rw [hstart_length] at hstart_room
  rw [hfinish_length] at hfinish_room
  intro j hj
  calc
    (iterPairs q L t).2 j =
        (foldPrefix (iterPairs q L t).1 (iterPairs q L t).2).pairs.getD j 0 :=
      (fold_pairs_getD _ _ j (by omega)).symm
    _ = ((C.frame i).word (k + added)).pairs.getD j 0 :=
      congrArg (fun w : Word => w.pairs.getD j 0) hfinish
    _ = ((C.frame i).word k).pairs.getD j 0 :=
      frame_prefix_stable (C.frame i) k added m hroom j hj
    _ = (foldPrefix L q).pairs.getD j 0 :=
      congrArg (fun w : Word => w.pairs.getD j 0) hentry.symm
    _ = q j := fold_pairs_getD q L j (by omega)

/-- A supplied actual row with three stable half-columns cannot have a
six-step return of its exact frame. No saturation or width-growth equation
is added to the existing NoSix hypothesis. -/
theorem supplied_motif_no_six_return {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k : Nat) (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hentry : foldPrefix L q = (C.frame i).word k)
    (hroom : 3 ≤
      ((C.frame i).left ++ motifPower (C.frame i).motif (k + 1)).length) :
    C.frame (certificateState C i k 6).1 ≠ C.frame i := by
  intro hreturn
  have hcoords :=
    certificate_return_initial_columns C i k q L 6 3 ha hentry hreturn hroom
  have hlength := congrArg (fun w : Word => w.pairs.length) hentry
  have hL : 3 ≤ L := by
    simp only [foldPrefix, Frame.word, List.length_ofFn,
      List.length_append] at hlength
    simp only [List.length_append] at hroom
    omega
  apply actual_no_six_return q L ha hL
  unfold prefix3
  rw [hcoords 0 (by omega), hcoords 1 (by omega), hcoords 2 (by omega)]

/-- Three copies already contain three columns when the motif is nonempty.
Since every certificate edge is sound at every exponent, even an abstract
six-step frame cycle is excluded, without assuming an actual196 entry. -/
theorem motif_certificate_no_six_frame_return {p : Nat}
    (C : MotifDynamics p) (i : Fin p)
    (hmotif : (C.frame i).motif ≠ []) :
    C.frame (certificateState C i 2 6).1 ≠ C.frame i := by
  have hpositive : 0 < (C.frame i).motif.length :=
    List.length_pos_iff.mpr hmotif
  have hroom : 3 ≤
      ((C.frame i).left ++ motifPower (C.frame i).motif (2 + 1)).length := by
    simp only [motifPower, List.length_append, List.length_nil]
    omega
  have hready := (motif_edge_sound (C.edge i) 2).1
  exact supplied_motif_no_six_return C i 2
    (columns ((C.frame i).word 2)) (width ((C.frame i).word 2))
    (ready_admissible hready) (ready_fold hready) hroom

#print axioms frame_prefix_stable
#print axioms certificate_iterPairs_frame
#print axioms certificate_return_initial_columns
#print axioms supplied_motif_no_six_return
#print axioms motif_certificate_no_six_frame_return

end P196.OriginalMotifPrefixCycle
