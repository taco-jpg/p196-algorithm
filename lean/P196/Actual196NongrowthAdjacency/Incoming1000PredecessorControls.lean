import P196.Actual196NongrowthAdjacency.CanonicalSharpness
import P196.AllTimePowerResidues.Orbit

/-! Fixed original-number controls with genuine prior steps. These retain
literal digits, full physical frames, carry clocks, first hits, residue phases
and coarse widths. No actual196 orbit membership is asserted. SOURCE ONLY. -/
namespace P196.Actual196NongrowthAdjacency.Incoming1000PredecessorControls
open DecimalDigits FoldedDecimal Lychrel196
open CanonicalSharpness (FiniteCanonical finiteCanonical_sound)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 24000000
abbrev digits : Nat → Nat → Nat := CanonicalSharpness.digit

def seed (c : Fin 3) : Nat :=
  match c.val with
  | 0 => 104984
  | 1 => 99193553200007090
  | _ => 999795937999082650000091005030190

def traceValue (c : Fin 3) (j : Nat) : Nat :=
  match c.val, j with
  | 0, 0 => 104984
  | 0, 1 => 594385
  | 0, 2 => 1177880
  | 0, 3 => 2065591
  | 0, 4 => 4021193
  | 0, 5 => 7932397
  | 1, 0 => 99193553200007090
  | 1, 1 => 108263553435546289
  | 1, 2 => 1090909087790909090
  | 1, 3 => 2000000065599999991
  | 1, 4 => 4000000021199999993
  | 1, 5 => 7999999932399999997
  | 2, 0 => 999795937999082650000091005030190
  | 2, 1 => 1090826438189082706281090744628189
  | 2, 2 => 10909090909090908779090909090909090
  | 2, 3 => 20000000000000006559999999999999991
  | 2, 4 => 40000000000000002119999999999999993
  | 2, 5 => 79999999999999993239999999999999997
  | _, _ => 0

def traceWidth (c : Fin 3) (j : Nat) : Nat :=
  match c.val with
  | 0 => if j ≤ 1 then 6 else 7
  | 1 => if j = 0 then 17 else if j = 1 then 18 else 19
  | _ => if j = 0 then 33 else if j = 1 then 34 else 35

def traceCarry (c : Fin 3) (j : Nat) : Nat :=
  if j = 0 then (if c.val = 0 then 0 else 1) else if j = 1 then 1 else 0

def runLength (c : Fin 3) : Nat :=
  match c.val with
  | 0 => 1
  | 1 => 7
  | _ => 15

def comparisonTime (c : Fin 3) : Nat :=
  match c.val with
  | 0 => 5
  | 1 => 53
  | _ => 119

def traceResidue (j : Nat) : Nat :=
  match j with
  | 0 => 44
  | 1 => 88
  | 2 => 77
  | 3 => 55
  | 4 => 11
  | _ => 22

def postFrame (c : Fin 3) : List Nat :=
  [1] ++ List.replicate (runLength c) 9 ++ [15,14,15] ++
    List.replicate (runLength c) 9 ++ [1]

private theorem trace_table : ∀ c : Fin 3, ∀ j : Fin 6,
    orbit (seed c) j.val = traceValue c j.val := by decide
private theorem canonical_table : ∀ c : Fin 3, ∀ j : Fin 6,
    FiniteCanonical (traceValue c j.val) (traceWidth c j.val) := by decide
private theorem carry_table : ∀ c : Fin 3, ∀ j : Fin 5,
    carry (columnSum (digits (traceValue c j.val)) (traceWidth c j.val))
      (traceWidth c j.val) = traceCarry c j.val := by decide
private theorem first_table : ∀ c : Fin 3,
    Palindrome (traceValue c 5) ∧
      ∀ j : Fin 5, ¬ Palindrome (traceValue c j.val) := by decide
private theorem frame_table : ∀ c : Fin 3,
    (List.range (traceWidth c 2)).map (fun i =>
      columnSum (digits (traceValue c 2)) (traceWidth c 2) i) = postFrame c := by decide
private theorem residue_table : ∀ c : Fin 3, ∀ j : Fin 6,
    traceValue c j.val % 99 = traceResidue j.val ∧
      traceValue c j.val % 11 = 0 := by decide
private theorem phase_table : ∀ c : Fin 3, ∀ j : Fin 6,
    Agent423.TemporalResidues.phase196 (comparisonTime c+j.val) =
      traceResidue j.val := by decide
private theorem time_bound : ∀ c : Fin 3, 3 ≤ comparisonTime c := by decide
private theorem widths_table : ∀ c : Fin 3, ∀ j : Fin 6,
    comparisonTime c+j.val+11 ≤ 4*traceWidth c j.val ∧
      2*traceWidth c j.val ≤ comparisonTime c+j.val+7 := by decide

/-- Six literal states, starting with the genuine predecessor. -/
theorem trace (c : Fin 3) (j : Nat) (hj : j ≤ 5) :
    orbit (seed c) j = traceValue c j :=
  trace_table c ⟨j, by omega⟩

/-- Canonical finite digit soundness is reused from its accepted module. -/
theorem canonical_trace (c : Fin 3) (j : Nat) (hj : j ≤ 5) :
    Canonical (orbit (seed c) j) (digits (orbit (seed c) j)) (traceWidth c j) := by
  rw [trace c j hj]
  exact finiteCanonical_sound (canonical_table c ⟨j, by omega⟩)

/-- Actual clocks01000 for control0,11000 for controls1/2. -/
theorem carry_clock (c : Fin 3) (j : Nat) (hj : j < 5) :
    carry (columnSum (digits (orbit (seed c) j)) (traceWidth c j))
      (traceWidth c j) = traceCarry c j := by
  rw [trace c j (by omega)]
  exact carry_table c ⟨j,hj⟩

/-- Earlier nonpalindromicity includes the predecessor itself. -/
theorem first_hit (c : Fin 3) :
    Palindrome (orbit (seed c) 5) ∧
      ∀ j, j < 5 → ¬ Palindrome (orbit (seed c) j) := by
  constructor
  · rw [trace c 5 (by decide)]
    exact (first_table c).1
  · intro j hj
    rw [trace c j (by omega)]
    exact (first_table c).2 ⟨j,hj⟩

/-- The complete physical frame after both displayed initial transitions. -/
theorem postgrowth_full_frame (c : Fin 3) :
    Canonical (orbit (seed c) 2) (digits (orbit (seed c) 2)) (traceWidth c 2) ∧
      (List.range (traceWidth c 2)).map (fun i =>
        columnSum (digits (orbit (seed c) 2)) (traceWidth c 2) i) = postFrame c := by
  refine ⟨canonical_trace c 2 (by decide), ?_⟩
  rw [trace c 2 (by decide)]
  exact frame_table c

/-- Every compared stage matches the accepted actual196 residue clock.
No fresh actual196 trajectory evaluation or phase theorem is introduced. -/
theorem residue_matches (c : Fin 3) (j : Nat) (hj : j ≤ 5) :
    orbit (seed c) j % 99 = traceResidue j ∧
      orbit (seed c) j % 99 = orbit 196 (comparisonTime c+j) % 99 ∧
      orbit (seed c) j % 11 = 0 ∧
      orbit (seed c) j % 11 = orbit 196 (comparisonTime c+j) % 11 ∧
      orbit (seed c) j % 9 = orbit 196 (comparisonTime c+j) % 9 := by
  have hbase : orbit (seed c) j % 99 = traceResidue j ∧
      orbit (seed c) j % 11 = 0 := by
    rw [trace c j hj]
    exact residue_table c ⟨j,by omega⟩
  have hactual := P196.AllTimePowerResidues.orbit_residue_of_three_le
    (comparisonTime c+j) (by have := time_bound c; omega)
  have h99 : orbit (seed c) j % 99 = orbit 196 (comparisonTime c+j) % 99 := by
    rw [hactual, phase_table c ⟨j,by omega⟩]
    exact hbase.1
  have h11 := congrArg (fun n : Nat => n%11) h99
  have h9 := congrArg (fun n : Nat => n%9) h99
  simp only [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 99)] at h11
  simp only [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 99)] at h9
  exact ⟨hbase.1,h99,hbase.2,h11,h9⟩

/-- The wide growth control uses clocks119..124, retaining both existing
coarse width bounds throughout the late first-hit comparison window. -/
theorem width_bounds (c : Fin 3) (j : Nat) (hj : j ≤ 5) :
    comparisonTime c+j+11 ≤ 4*traceWidth c j ∧
      2*traceWidth c j ≤ comparisonTime c+j+7 :=
  widths_table c ⟨j,by omega⟩

#print axioms trace
#print axioms canonical_trace
#print axioms carry_clock
#print axioms first_hit
#print axioms postgrowth_full_frame
#print axioms residue_matches
#print axioms width_bounds
end P196.Actual196NongrowthAdjacency.Incoming1000PredecessorControls
