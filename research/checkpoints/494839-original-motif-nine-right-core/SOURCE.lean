import P196.OriginalMotifNineRightDefect

/-!
Canonical removal of the maximal initial nine block in each original right cap.

The complete preserving-nine loop fixes the full port on every removed cell.
A target residual without an initial nine forces the adjusted right gain to
be nonnegative. Full literal return then telescopes the phase offsets and
preserves the complete total gain, with all original caps, centers, ports,
finishes, and overflow fields retained.

This does not bound the residual cap, construct a cycle from nothing, or
exclude a cycle. No zero-defect or actual-orbit premise is used.

The private path/word/power adapters are literal qualified reuse from
OriginalMotifCertificate and OriginalMotifZeroRightEdge/NormalForm.
The pure split recursion is the existing MovingCarryFailure.Trace stripNines
body with a local name; its unrelated trace module is not imported.
SOURCE_ONLY_UNCOMPILED. No compiler, native invocation, or grid was run.
-/
namespace P196.OriginalMotifNineRightCore

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifSquare
open P196.OriginalMotifNineRightDefect

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def stripNines : List Nat → Nat × List Nat
  | [] => (0, [])
  | x :: xs => if x = 9 then
      let z := stripNines xs
      (z.1 + 1, z.2)
    else (0, x :: xs)

private theorem power_append (B : List Nat) (m n : Nat) :
    motifPower B m ++ motifPower B n = motifPower B (m + n) := by
  induction m with
  | zero => simp only [motifPower, List.nil_append, Nat.zero_add]
  | succ m ih =>
      rw [motifPower, List.append_assoc, ih]
      simpa only [Nat.succ_add] using
        (show B ++ motifPower B (m + n) =
          motifPower B ((m + n) + 1) from rfl)

private theorem commute_power {B X C : List Nat}
    (h : B ++ X = X ++ C) (n : Nat) :
    motifPower B n ++ X = X ++ motifPower C n := by
  induction n with
  | zero => simp [motifPower]
  | succ n ih =>
    change (B ++ motifPower B n) ++ X = X ++ (C ++ motifPower C n)
    calc
      (B ++ motifPower B n) ++ X =
          B ++ (motifPower B n ++ X) := List.append_assoc _ _ _
      _ = B ++ (X ++ motifPower C n) := by rw [ih]
      _ = (B ++ X) ++ motifPower C n := (List.append_assoc _ _ _).symm
      _ = (X ++ C) ++ motifPower C n := by rw [h]
      _ = X ++ (C ++ motifPower C n) := List.append_assoc _ _ _

private theorem motifPower_add (B : List Nat) (m n : Nat) :
    motifPower B (m + n) = motifPower B m ++ motifPower B n := by
  induction m with
  | zero => simp [motifPower]
  | succ m ih =>
    simpa only [Nat.succ_add, motifPower, List.append_assoc] using
      congrArg (fun xs : List Nat => B ++ xs) ih

private theorem right_shift_word (f : Frame) (q : Nat) (R0 : List Nat)
    (hR : f.right = motifPower f.motif q ++ R0) (k : Nat) :
    f.word k =
      (⟨f.left, f.motif, R0, f.center⟩ : Frame).word (k + q) := by
  change (⟨(f.left ++ motifPower f.motif (k + 1)) ++ f.right,
      f.center⟩ : Word) =
    ⟨(f.left ++ motifPower f.motif ((k + q) + 1)) ++ R0, f.center⟩
  apply congrArg (fun xs : List Nat => (⟨xs, f.center⟩ : Word))
  rw [hR]
  have hn : (k + 1) + q = (k + q) + 1 := by omega
  calc
    (f.left ++ motifPower f.motif (k + 1)) ++
        (motifPower f.motif q ++ R0) =
      (f.left ++ (motifPower f.motif (k + 1) ++
        motifPower f.motif q)) ++ R0 := by
          simp only [List.append_assoc]
    _ = (f.left ++ motifPower f.motif ((k + 1) + q)) ++ R0 := by
      rw [← motifPower_add]
    _ = (f.left ++ motifPower f.motif ((k + q) + 1)) ++ R0 := by
      rw [hn]

private theorem strip_spec (R : List Nat) :
    R = motifPower [9] (stripNines R).1 ++ (stripNines R).2 ∧
      ∀ S : List Nat, (stripNines R).2 ≠ 9 :: S := by
  induction R with
  | nil =>
      refine ⟨rfl, ?_⟩
      intro S h
      cases h
  | cons q R ih =>
      by_cases hq : q = 9
      · subst q
        simp only [stripNines, if_pos rfl]
        refine ⟨?_, ih.2⟩
        change 9 :: R =
          9 :: (motifPower [9] (stripNines R).1 ++ (stripNines R).2)
        exact congrArg (fun xs : List Nat => 9 :: xs) ih.1
      · simp only [stripNines, if_neg hq]
        refine ⟨rfl, ?_⟩
        intro S h
        exact hq (List.cons.inj h).1

private theorem prefix_count_le (n m : Nat) (X Y : List Nat)
    (hstop : ∀ S : List Nat, Y ≠ 9 :: S)
    (h : motifPower [9] n ++ X = motifPower [9] m ++ Y) :
    n ≤ m := by
  induction m generalizing n with
  | zero =>
      cases n with
      | zero => exact Nat.le_refl 0
      | succ n =>
          change 9 :: (motifPower [9] n ++ X) = Y at h
          exact False.elim (hstop _ h.symm)
  | succ m ih =>
      cases n with
      | zero => exact Nat.zero_le _
      | succ n =>
          change 9 :: (motifPower [9] n ++ X) =
            9 :: (motifPower [9] m ++ Y) at h
          exact Nat.succ_le_succ (ih n (List.cons.inj h).2)

private theorem singleton_path_data {s t : State} {q : Nat}
    {ys : List Nat} (hp : PairPath s [q] ys t) :
    Transition s q t ∧ ys = [emit s q t.high] := by
  cases hp with
  | cons hst htail =>
      cases htail
      exact ⟨hst, rfl⟩

private theorem nine_transition_unique {s t : State}
    (hs : Transition s 9 s) (ht : Transition s 9 t) :
    t = s := by
  have hb := ht.2.2.1
  have hq := ht.2.2.2.1
  have hh : t.high = s.high := by omega
  calc
    t = nextState s 9 t.high := ht.2.2.2.2
    _ = nextState s 9 s.high := by rw [hh]
    _ = s := hs.2.2.2.2.symm

private theorem nine_suffix_cancel {s t : State}
    (hloop : PairPath s [9] [9] s) (n : Nat) (R Y : List Nat)
    (hp : PairPath s (motifPower [9] n ++ R) Y t) :
    ∃ Z : List Nat,
      Y = motifPower [9] n ++ Z ∧ PairPath s R Z t := by
  obtain ⟨hself, hout⟩ := singleton_path_data hloop
  induction n generalizing Y with
  | zero => exact ⟨Y, rfl, hp⟩
  | succ n ih =>
      change PairPath s ([9] ++ (motifPower [9] n ++ R)) Y t at hp
      obtain ⟨u, X, Z, hY, hfront, hback⟩ := pairPath_split hp
      obtain ⟨hstep, hX⟩ := singleton_path_data hfront
      have hu : u = s := nine_transition_unique hself hstep
      have hX9 : X = [9] := by
        rw [hu] at hX
        exact hX.trans hout.symm
      have hback' : PairPath s (motifPower [9] n ++ R) Z t := by
        simpa only [hu] using hback
      obtain ⟨W, hZ, hpath⟩ := ih Z hback'
      refine ⟨W, ?_, hpath⟩
      calc
        Y = X ++ Z := hY
        _ = [9] ++ (motifPower [9] n ++ W) := by rw [hX9, hZ]
        _ = motifPower [9] (n + 1) ++ W := by rfl

/-- Number of literal leading nines in the complete right cap. -/
def rightNineCount (a : Frame) : Nat :=
  (stripNines a.right).1

/-- Remove only the maximal initial nine block from the right cap.
The complete left cap, motif, and true center are unchanged. -/
def rightNineCore (a : Frame) : Frame :=
  ⟨a.left, a.motif, (stripNines a.right).2, a.center⟩

/-- The selected residual is literal and cannot begin with a nine.
No edge, zero-defect, or short-cap premise is needed for this selection. -/
theorem right_nine_core_spec (a : Frame) :
    a.right = motifPower [9] (rightNineCount a) ++ (rightNineCore a).right ∧
    (∀ S : List Nat, (rightNineCore a).right ≠ 9 :: S) ∧
    (rightNineCore a).left = a.left ∧
    (rightNineCore a).motif = a.motif ∧
    (rightNineCore a).center = a.center := by
  exact ⟨(strip_spec a.right).1, (strip_spec a.right).2, rfl, rfl, rfl⟩

/-- The complete original word is retained with its exact phase offset. -/
theorem right_nine_core_word (a : Frame) (ha : a.motif = [9]) (k : Nat) :
    a.word k = (rightNineCore a).word (k + rightNineCount a) := by
  have hR : a.right =
      motifPower a.motif (rightNineCount a) ++ (rightNineCore a).right := by
    rw [ha]
    exact (right_nine_core_spec a).1
  exact right_shift_word a (rightNineCount a) (rightNineCore a).right hR k

/-- Canonical stripping preserves a complete original edge, including an
arbitrary bridge and both true centers. The residual condition proves the
adjusted right gain is nonnegative; no exponent debt is discarded. -/
theorem nine_edge_right_core {a b : Frame} (e : MotifEdge a b)
    (ha : a.motif = [9]) (hb : b.motif = [9])
    (hout : e.outMotif = [9]) :
    ∃ v : MotifEdge (rightNineCore a) (rightNineCore b),
      v.overflow = e.overflow ∧ v.port = e.port ∧ v.finish = e.finish ∧
      v.outLeft = e.outLeft ∧ v.outMotif = e.outMotif ∧
      v.bridge = e.bridge ∧ v.leftAdded = e.leftAdded ∧
      rightNineCount a + v.rightAdded = e.rightAdded + rightNineCount b ∧
      rightNineCount a + v.added = e.added + rightNineCount b ∧
      e.outRight = motifPower [9] (rightNineCount a) ++ v.outRight := by
  have aloop : PairPath e.port [9] [9] e.port := by
    simpa only [ha, hout] using e.loop
  have asuffix : PairPath e.port
      (motifPower [9] (rightNineCount a) ++ (rightNineCore a).right)
      e.outRight e.finish := by
    rw [← (right_nine_core_spec a).1]
    exact e.suffix
  obtain ⟨X, hX, hpath⟩ := nine_suffix_cancel aloop
    (rightNineCount a) (rightNineCore a).right e.outRight asuffix
  let W := e.bridge ++ (X ++ (terminalExtra e.finish a.center).toList)
  let N := e.rightAdded + rightNineCount b
  have hcomm : [9] ++ e.bridge = e.bridge ++ [9] := by
    simpa only [hb, hout] using e.bridge_layout
  have hwhole :
      motifPower [9] (rightNineCount a) ++ W =
        motifPower [9] N ++ (rightNineCore b).right := by
    calc
      _ = (motifPower [9] (rightNineCount a) ++ e.bridge) ++
            (X ++ (terminalExtra e.finish a.center).toList) := by
          simp only [W, List.append_assoc]
      _ = (e.bridge ++ motifPower [9] (rightNineCount a)) ++
            (X ++ (terminalExtra e.finish a.center).toList) := by
          rw [commute_power hcomm]
      _ = e.bridge ++
            ((motifPower [9] (rightNineCount a) ++ X) ++
              (terminalExtra e.finish a.center).toList) := by
          simp only [List.append_assoc]
      _ = e.bridge ++
            (e.outRight ++ (terminalExtra e.finish a.center).toList) := by
          rw [← hX]
      _ = motifPower b.motif e.rightAdded ++ b.right := e.right_layout
      _ = motifPower [9] e.rightAdded ++
            (motifPower [9] (rightNineCount b) ++ (rightNineCore b).right) := by
          rw [hb, (right_nine_core_spec b).1]
      _ = (motifPower [9] e.rightAdded ++
            motifPower [9] (rightNineCount b)) ++ (rightNineCore b).right :=
          (List.append_assoc _ _ _).symm
      _ = motifPower [9] N ++ (rightNineCore b).right := by
          rw [power_append]
  have hle : rightNineCount a ≤ N :=
    prefix_count_le (rightNineCount a) N W (rightNineCore b).right
      (right_nine_core_spec b).2.1 hwhole
  let r := N - rightNineCount a
  have hn : rightNineCount a + r = N := by dsimp [r]; omega
  have hright : W = motifPower [9] r ++ (rightNineCore b).right := by
    apply List.append_cancel_left (as := motifPower [9] (rightNineCount a))
    calc
      motifPower [9] (rightNineCount a) ++ W =
          motifPower [9] N ++ (rightNineCore b).right := hwhole
      _ = (motifPower [9] (rightNineCount a) ++ motifPower [9] r) ++
            (rightNineCore b).right := by rw [← hn, ← power_append]
      _ = motifPower [9] (rightNineCount a) ++
            (motifPower [9] r ++ (rightNineCore b).right) :=
          List.append_assoc _ _ _
  let v : MotifEdge (rightNineCore a) (rightNineCore b) := {
    overflow := e.overflow
    port := e.port
    finish := e.finish
    outLeft := e.outLeft
    outMotif := e.outMotif
    outRight := X
    bridge := e.bridge
    added := e.leftAdded + r
    leftAdded := e.leftAdded
    rightAdded := r
    added_split := rfl
    start_valid := e.start_valid
    prefixPath := e.prefixPath
    loop := e.loop
    suffix := hpath
    terminal := e.terminal
    left_layout := e.left_layout
    bridge_layout := e.bridge_layout
    right_layout := by
      change W = motifPower b.motif r ++ (rightNineCore b).right
      rw [hb]
      exact hright
    center_layout := e.center_layout }
  refine ⟨v, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, hX⟩
  · change rightNineCount a + r = e.rightAdded + rightNineCount b
    exact hn
  · change rightNineCount a + (e.leftAdded + r) =
      e.added + rightNineCount b
    have hs := e.added_split
    dsimp [N] at hn
    omega

/-- Every supplied positive literal returned singleton-nine path has a
canonical complete returned representation. Every right cap starts with a
non-nine or is empty; all offsets and gains retain their exact arithmetic.
The finite total gain is unchanged, not merely bounded. -/
theorem returned_nine_right_core
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0) (hInitial : (f 0).motif = [9]) :
    ∃ v : ∀ j, j < p →
      MotifEdge (rightNineCore (f j)) (rightNineCore (f (j + 1))),
      rightNineCore (f p) = rightNineCore (f 0) ∧
      (∀ j, j ≤ p →
        (rightNineCore (f j)).left = (f j).left ∧
        (rightNineCore (f j)).motif = [9] ∧
        (rightNineCore (f j)).center = (f j).center ∧
        (∀ R : List Nat, (rightNineCore (f j)).right ≠ 9 :: R) ∧
        ∀ k : Nat, (f j).word k =
          (rightNineCore (f j)).word (k + rightNineCount (f j))) ∧
      (∀ j (hj : j < p),
        (v j hj).overflow = (e j hj).overflow ∧
        (v j hj).port = (e j hj).port ∧
        (v j hj).finish = (e j hj).finish ∧
        (v j hj).outLeft = (e j hj).outLeft ∧
        (v j hj).outMotif = (e j hj).outMotif ∧
        (v j hj).bridge = (e j hj).bridge ∧
        (v j hj).leftAdded = (e j hj).leftAdded ∧
        rightNineCount (f j) + (v j hj).rightAdded =
          (e j hj).rightAdded + rightNineCount (f (j + 1)) ∧
        rightNineCount (f j) + (v j hj).added =
          (e j hj).added + rightNineCount (f (j + 1)) ∧
        (e j hj).outRight =
          motifPower [9] (rightNineCount (f j)) ++ (v j hj).outRight) ∧
      ∀ g h : Nat → Nat,
        (∀ j (hj : j < p), g j = (e j hj).added) →
        (∀ j (hj : j < p), h j = (v j hj).added) →
        budgetSum h p = budgetSum g p := by
  classical
  have hm := (returned_singleton_nine_phase_constraint
    p hp f e hreturn hInitial).1
  have hout : ∀ j (hj : j < p), (e j hj).outMotif = [9] := by
    intro j hj
    exact (returning_cycle_rigid_left p f e hreturn j hj).2.2.2.1.trans
      (hm (j + 1) (by omega))
  let v : ∀ j, j < p →
      MotifEdge (rightNineCore (f j)) (rightNineCore (f (j + 1))) :=
    fun j hj => Classical.choose
      (nine_edge_right_core (e j hj) (hm j (by omega))
        (hm (j + 1) (by omega)) (hout j hj))
  have hv := fun j (hj : j < p) => Classical.choose_spec
    (nine_edge_right_core (e j hj) (hm j (by omega))
      (hm (j + 1) (by omega)) (hout j hj))
  refine ⟨v, congrArg rightNineCore hreturn, ?_, ?_, ?_⟩
  · intro j hj
    have hs := right_nine_core_spec (f j)
    exact ⟨hs.2.2.1, hs.2.2.2.1.trans (hm j hj),
      hs.2.2.2.2, hs.2.1, right_nine_core_word (f j) (hm j hj)⟩
  · intro j hj
    exact hv j hj
  · intro g h hg hh
    have hgain : ∀ j (hj : j < p),
        rightNineCount (f j) + h j =
          g j + rightNineCount (f (j + 1)) := by
      intro j hj
      rcases hv j hj with ⟨_, _, _, _, _, _, _, _, hbalance, _⟩
      rw [hg j hj, hh j hj]
      exact hbalance
    have hsum : ∀ n, n ≤ p →
        rightNineCount (f 0) + budgetSum h n =
          budgetSum g n + rightNineCount (f n) := by
      intro n
      induction n with
      | zero =>
          intro _
          simp only [budgetSum, Nat.add_zero, Nat.zero_add]
      | succ n ih =>
          intro hn
          have hi := ih (by omega)
          have he := hgain n (by omega)
          simp only [budgetSum]
          omega
    have hs := hsum p (Nat.le_refl _)
    rw [hreturn] at hs
    omega

#print axioms P196.OriginalMotifNineRightCore.rightNineCount
#print axioms P196.OriginalMotifNineRightCore.rightNineCore
#print axioms P196.OriginalMotifNineRightCore.right_nine_core_spec
#print axioms P196.OriginalMotifNineRightCore.right_nine_core_word
#print axioms P196.OriginalMotifNineRightCore.nine_edge_right_core
#print axioms P196.OriginalMotifNineRightCore.returned_nine_right_core

end P196.OriginalMotifNineRightCore
