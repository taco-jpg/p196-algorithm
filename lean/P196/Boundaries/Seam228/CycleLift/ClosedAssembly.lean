import P196.Boundaries.Seam152.CycleLift.Assembly

/-! Shared ordinary-cycle interface for an arbitrary seam stream in the
existing456-step fixture. The general unrolled chain, ledger comparison,
endpoint formula and checker induction are imported without rederivation. -/
namespace N76Fixture

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift

set_option Elab.async false

def fullChain (S : Nat → List Nat) : List MWEdge :=
  N152Audit.unrolledEdges S 0 456

private theorem ledger (S : Nat → List Nat) :
    (fullChain S).length = 456 ∧ sumA (fullChain S) = 915 ∧
    sumK (fullChain S) = 930 ∧ minA (fullChain S) = 2 ∧ minK (fullChain S) = 2 := by
  obtain ⟨hl, ha, hk, hma, hmk⟩ := N152Audit.unrolled_ledger_eq S 0 456
  obtain ⟨hl0, ha0, hk0, hma0, hmk0⟩ := N76CycleLift.cycle_ledger (fun _ => [])
  exact ⟨hl.trans hl0, ha.trans ha0, hk.trans hk0, hma.trans hma0, hmk.trans hmk0⟩

private theorem closes (S : Nat → List Nat) (hS : S 456 = S 0) :
    endB (fullChain S) (pieces 0).B = (pieces 0).B ∧
    endU (fullChain S) (pieces 0).U = (pieces 0).U ∧
    endJ (fullChain S) (junction (pieces 0) (S 0)) = junction (pieces 0) (S 0) ∧
    endV (fullChain S) (pieces 0).V = (pieces 0).V ∧
    endC (fullChain S) (pieces 0).C = (pieces 0).C := by
  have hp : pieces 456 = pieces 0 := by rfl
  simpa only [fullChain, Nat.zero_add, hp, hS] using N152Audit.unrolled_end S 0 456

private theorem checked (S : Nat → List Nat)
    (hE : ∀ t, t < 456 → mwedgeOK 10 (localEdge t (S t) (S (t + 1))) = true) :
    mwchainOK 10 (fullChain S) (pieces 0).B (pieces 0).U
      (junction (pieces 0) (S 0)) (pieces 0).V (pieces 0).C = true := by
  apply N152Audit.unrolled_checked S 0 456
  intro t ht
  simpa only [Nat.zero_add] using hE t ht

theorem closed_cycle_checked (S : Nat → List Nat) (hS : S 456 = S 0)
    (hE : ∀ t, t < 456 → mwedgeOK 10 (localEdge t (S t) (S (t + 1))) = true) :
    mwcycleOK 10 (fullChain S) (pieces 0).B (pieces 0).U
      (junction (pieces 0) (S 0)) (pieces 0).V (pieces 0).C = true := by
  obtain ⟨hlen, hsa, hsk, _, _⟩ := ledger S
  obtain ⟨hB, hU, hJ, hV, hC⟩ := closes S hS
  have hc := checked S hE
  have hne : decide (fullChain S ≠ []) = true := by
    apply decide_eq_true
    intro hz
    rw [hz] at hlen
    contradiction
  simp only [mwcycleOK, hne, decide_true, hc, hB, hU, hJ, hV, hC,
    hlen, hsa, hsk, Bool.true_and]
  decide

theorem closed_ordinary_return (S : Nat → List Nat) (hS : S 456 = S 0)
    (hE : ∀ t, t < 456 → mwedgeOK 10 (localEdge t (S t) (S (t + 1))) = true)
    (a k : Nat) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    orbit 10 (seed S a k) 456 = seed S (a + 3) (k + 18) := by
  obtain ⟨hlen, hsa, hsk, hma, hmk⟩ := ledger S
  obtain ⟨hB, hU, hJ, hV, hC⟩ := closes S hS
  have hA := aEnd_spec (fullChain S) a (by simpa only [hma] using ha)
  have hK := kEnd_spec (fullChain S) k (by simpa only [hmk] using hk)
  rw [hlen, hsa] at hA
  rw [hlen, hsk] at hK
  have hga : aEnd (fullChain S) a = a + 3 := by omega
  have hgk : kEnd (fullChain S) k = k + 18 := by omega
  have hr := (mwchain_run 10 (fullChain S) (pieces 0).B (pieces 0).U
    (junction (pieces 0) (S 0)) (pieces 0).V (pieces 0).C a k (checked S hE)
    (by simpa only [hma] using ha) (by simpa only [hmk] using hk)).2
  simpa only [seed, word, hlen, hB, hU, hJ, hV, hC, hga, hgk] using hr

/-- A closed, actually checked stream supplies the existing ordinary decimal
all-time conclusion, independently of how its seam period is represented. -/
theorem closed_lychrel (S : Nat → List Nat) (hS : S 456 = S 0)
    (hE : ∀ t, t < 456 → mwedgeOK 10 (localEdge t (S t) (S (t + 1))) = true)
    (a k : Nat) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    0 < seed S a k ∧ Lychrel 10 (seed S a k) := by
  obtain ⟨_, _, _, hma, hmk⟩ := ledger S
  refine ⟨N76CycleLift.seed_positive S a k, ?_⟩
  exact lychrel_of_mwcycle 10 (fullChain S) (pieces 0).B (pieces 0).U
    (junction (pieces 0) (S 0)) (pieces 0).V (pieces 0).C
    (closed_cycle_checked S hS hE) a k
    (by simpa only [hma] using ha) (by simpa only [hmk] using hk)

#print axioms closed_cycle_checked
#print axioms closed_ordinary_return
#print axioms closed_lychrel
end N76Fixture
