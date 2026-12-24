import P196.Boundaries.V3Junctions.FiniteReturnBridge.ProtectedFrames
import P196.Boundaries.V3Junctions.FiniteReturnBridge.Splice
import P196.Boundaries.V3Junctions.JunctionClosure.Cycle

/-! For the exact retained T72/J24 target, a literal finite raw return is
enough for a complete original MovingWall cycle and an ordinary decimal
all-time witness.  No returning junction is supplied by this conditional
theorem.  In particular, numeric endpoint equality is not its premise. -/
namespace V3FiniteReturnBridge
open Agent120.Neutral LatticeBand MovingWall P8UniversalPump P8SharpShield V3JunctionClosure

private theorem family_as_mwtm (J : List Nat) (k : Nat) :
    template 0 8 (frame J (rp (V 0) k ++ (C 0 ++ rp (V 0).reverse k))) =
      mwtm (B 0) (U 0) J (V 0) (C 0) 8 k := by
  change template 0 8 (frame J (rp (V 0) k ++ (C 0 ++ rp (V 0).reverse k))) =
    mwtm (cap 0) (tile 0) J (V 0) (C 0) 8 k
  simp only [template, frame, mwtm, List.reverse_append, reverse_rp, List.append_assoc]

/-- Exact frozen source, with no trace or clock assumption. -/
theorem source_exact (J : List Nat) :
    sourceWord J = mwtm (cap 0) (tile 0) J [10, 10, 4] [10, 10] 8 32 := by
  rw [sourceWord, core_initial]
  exact family_as_mwtm J 32

/-- Exact frozen target: stationary outer count8 and inner count38. -/
theorem target_exact (J : List Nat) :
    targetWord J = mwtm (cap 0) (tile 0) J [10, 10, 4] [10, 10] 8 38 :=
  family_as_mwtm J 38

private theorem expanded_gauge (J : List Nat) (k : Nat) :
    mwtm (B 0) (U 0) (expandedJunction J) (V 0) (C 0) 2 k =
      mwtm (B 0) (U 0) J (V 0) (C 0) 8 (k + 30) := by
  have h := mwtm_trim (B 0) (U 0) J (V 0) (C 0) 0 6 30 0 2 k
  simpa only [expandedJunction, rp_zero, List.append_nil, List.nil_append,
    Nat.add_zero] using h

theorem source_as_mwtm (J : List Nat) :
    sourceWord J = mwtm (B 0) (U 0) (expandedJunction J) (V 0) (C 0) 2 2 := by
  rw [expanded_gauge]
  exact source_exact J

theorem target_as_mwtm (J : List Nat) :
    targetWord J = mwtm (B 0) (U 0) (expandedJunction J) (V 0) (C 0) 2 8 := by
  rw [expanded_gauge]
  exact target_exact J

theorem expanded_length (J : List Nat) (hJlen : J.length = 24) :
    (expandedJunction J).length = 234 := by
  have hu : (U 0).length = 20 := (phase_bounds (phase 0)).2.1
  simp only [expandedJunction, List.length_append, length_rp, hu, v_length, hJlen]

private theorem expanded_slice (J : List Nat) (hJlen : J.length = 24) (k : Nat) :
    ((mwtm (B 0) (U 0) (expandedJunction J) (V 0) (C 0) 2 k).drop 79).take 234 =
      expandedJunction J := by
  rw [mwtm_as_frame]
  have hp : (B 0 ++ rp (U 0) 2).length = 79 := (outer_rows 0).1
  rw [← hp, ← expanded_length J hJlen]
  exact slice_frame _ _ _

theorem junction_initial (J : List Nat) (hJlen : J.length = 24) :
    junction J 0 = expandedJunction J := by
  simp only [junction, wordIter]
  rw [source_as_mwtm]
  exact expanded_slice J hJlen 2

/-- All72 original local splices follow from the actual raw orbit and the
protected full-word factorization, before a return is assumed. -/
theorem orbit_splices (J : List Nat) (hJ : ∀ v ∈ J, v ≤ 18)
    (hJlen : J.length = 24) (t : Nat) (ht : t < 72) :
    mwNextJ 10 (B t) (U t) (junction J t) (V t) (C t) =
      rp (U (t + 1)) 1 ++ (junction J (t + 1) ++ rp (V (t + 1)) 1) := by
  obtain ⟨hln, hb, he⟩ := orbit_frames J hJ hJlen t (by omega)
  obtain ⟨hln', _, he'⟩ := orbit_frames J hJ hJlen (t + 1) (by omega)
  apply raw_step_splice t (junction J t) (junction J (t + 1))
    (innerCount t) (innerCount (t + 1)) hb hln hln'
    (by unfold innerCount; omega) (by unfold innerCount; omega)
  rw [← he, ← he']
  rfl

/-- The exact final raw return restores the literal junction slice. -/
theorem junction_closes (J : List Nat) (hJlen : J.length = 24)
    (hreturn : wordIter 72 (sourceWord J) = targetWord J) :
    junction J 72 = junction J 0 := by
  calc
    junction J 72 = ((targetWord J).drop 79).take 234 := by
      unfold junction
      rw [hreturn]
    _ = expandedJunction J := by
      rw [target_as_mwtm]
      exact expanded_slice J hJlen 8
    _ = junction J 0 := (junction_initial J hJlen).symm

/-- The retained finite raw target supplies the original complete all-width
cycle predicate, without an extra clock or intermediate seam-shape premise. -/
theorem finite_return_cycle (J : List Nat) (hJlen : J.length = 24)
    (hJ : ∀ v ∈ J, v ≤ 18)
    (hreturn : wordIter 72 (sourceWord J) = targetWord J) :
    mwcycleOK 10 (edges (junction J) 0 72) (B 0) (U 0)
      (expandedJunction J) (V 0) (C 0) = true := by
  have h := cycle_checked (junction J)
    (fun t ht => (orbit_frames J hJ hJlen t (by omega)).2.1)
    (orbit_splices J hJ hJlen) (junction_closes J hJlen hreturn)
  simpa only [junction_initial J hJlen] using h

/-- Every original counter choice at least2 is sound after the one literal
reference return.  The stationary outer and growing inner cycle is reused. -/
theorem finite_return_all_counters (J : List Nat) (hJlen : J.length = 24)
    (hJ : ∀ v ∈ J, v ≤ 18)
    (hreturn : wordIter 72 (sourceWord J) = targetWord J)
    (a k : Nat) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    0 < val 10 (mwtm (B 0) (U 0) (expandedJunction J) (V 0) (C 0) a k) ∧
      Lychrel 10 (val 10 (mwtm (B 0) (U 0) (expandedJunction J) (V 0) (C 0) a k)) := by
  have h := positive_lychrel_of_junctions (junction J)
    (fun t ht => (orbit_frames J hJ hJlen t (by omega)).2.1)
    (orbit_splices J hJ hJlen) (junction_closes J hJlen hreturn) a k ha hk
  simpa only [junction_initial J hJlen] using h

/-- Exact conditional bridge to a positive ordinary decimal all-time seed.
The theorem does not assert that a bounded returning J24 exists. -/
theorem finite_return_lychrel (J : List Nat) (hJlen : J.length = 24)
    (hJ : ∀ v ∈ J, v ≤ 18)
    (hreturn : wordIter 72 (sourceWord J) = targetWord J) :
    0 < val 10 (sourceWord J) ∧ Lychrel 10 (val 10 (sourceWord J)) := by
  rw [source_as_mwtm]
  exact finite_return_all_counters J hJlen hJ hreturn 2 2 (by decide) (by decide)

#print axioms source_exact
#print axioms target_exact
#print axioms source_as_mwtm
#print axioms target_as_mwtm
#print axioms expanded_length
#print axioms junction_initial
#print axioms orbit_splices
#print axioms junction_closes
#print axioms finite_return_cycle
#print axioms finite_return_all_counters
#print axioms finite_return_lychrel
end V3FiniteReturnBridge
