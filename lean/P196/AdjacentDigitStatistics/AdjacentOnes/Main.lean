import P196.AdjacentDigitStatistics.AdjacentOnes.Graph
import P196.AdjacentDigitStatistics.AdjacentOnes.Root

/-!
All-run-length and all-repetition no-go for the time-rooted adjacent-ones
family.  The conclusion concerns the exact spatial position automaton.
-/
namespace P196.PaperAdjacentOnes

/-- The all-r,k statement directly in the existing flagged TStep model. -/
theorem no_family_actual_prefix (r k width : Nat) (hr : 1 ≤ r) (hk : 0 < k)
    (hw : 6 ≤ width) (P : Prefix ((r+2)*k) width (familyOverflow r)) : False := by
  have hp : 0 < (r+2)*k := Nat.mul_pos (by omega) hk
  have hroot : PaperRootRun.CanonicalRootColumn 10 ((r+2)*k) (familyOverflow r)
      (P.coefficient 0) := by
    refine ⟨hp,?_,P.closed 0 (by omega),?_⟩
    · intro t ht
      exact P.bounded 0 (by omega) t (by omega)
    · intro t ht
      refine ⟨P.state 1 t,?_⟩
      have hs := P.steps 0 (by omega) t ht
      rwa [P.canonical t ht] at hs
  have he := root_family_run_length r k hr hk (P.coefficient 0) hroot
  subst r
  exact no_six_columns P hk hw

/-- Every source port prefix in this family has spatial width at most
five, uniformly in both positive parameters r and k. -/
theorem no_family_port_prefix (r k width : Nat) (hr : 1 ≤ r) (hk : 0 < k)
    (hw : 6 ≤ width) (P : PortPrefix ((r+2)*k) width (familyOverflow r)) : False := by
  have hp : 0 < (r+2)*k := Nat.mul_pos (by omega) hk
  have hroot := P.root_column hp (by omega)
  have he := root_family_run_length r k hr hk (P.coefficient 0) hroot
  subst r
  exact no_six_port_columns P hk hw

theorem family_spatial_depth (r k width : Nat) (hr : 1 ≤ r) (hk : 0 < k)
    (P : PortPrefix ((r+2)*k) width (familyOverflow r)) : width ≤ 5 := by
  by_cases hw : 6 ≤ width
  · exact False.elim (no_family_port_prefix r k width hr hk hw P)
  · omega

/-- The same bound for the source's partner-digit quotient: nonoverflow
partner fields are unrestricted and are completed internally. -/
theorem no_family_source_prefix (r k width : Nat) (hr : 1 ≤ r) (hk : 0 < k)
    (hw : 6 ≤ width) (P : SourcePrefix ((r+2)*k) width (familyOverflow r)) : False :=
  no_family_port_prefix r k width hr hk hw P.toPorts

theorem source_spatial_depth (r k width : Nat) (hr : 1 ≤ r) (hk : 0 < k)
    (P : SourcePrefix ((r+2)*k) width (familyOverflow r)) : width ≤ 5 :=
  family_spatial_depth r k width hr hk P.toPorts

/-- Public root-to-exterior consequence: no directed cycle at any
reachable spatial depth, for every time-rooted (11 0^r)^k, r,k>=1. -/
theorem no_reachable_spatial_cycle (r k : Nat) (hr : 1 ≤ r) (hk : 0 < k) :
    ¬ ReachableCycle (PositionEdge ((r+2)*k) (familyOverflow r))
      (canonicalState ((r+2)*k) (familyOverflow r)) := by
  intro h
  obtain ⟨q,hq⟩ := reachable_cycle_arbitrary_prefix h 6
  exact no_family_source_prefix r k 6 hr hk (by decide) (prefixOfWalk hq)

theorem no_reachable_spatial_cycle_11000 (k : Nat) (hk : 0 < k) :
    ¬ ReachableCycle (PositionEdge (5*k) overflow) (canonicalState (5*k) overflow) :=
  no_reachable_spatial_cycle 3 k (by decide) hk

#print axioms step_of_tstep
#print axioms tstep_of_step
#print axioms mem_paths
#print axioms mem_fifthPaths_iff
#print axioms fifth_transfer
#print axioms sixth_transfer
#print axioms first_three_coefficients
#print axioms fifth_boundaries
#print axioms no_six_columns
#print axioms no_family_actual_prefix
#print axioms PortPrefix.toActual
#print axioms no_six_port_columns
#print axioms SourcePrefix.toPorts
#print axioms no_six_source_columns
#print axioms root_family_run_length
#print axioms reachable_cycle_arbitrary_prefix
#print axioms family_spatial_depth
#print axioms source_spatial_depth
#print axioms no_reachable_spatial_cycle

end P196.PaperAdjacentOnes
