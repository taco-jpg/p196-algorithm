import P196.Boundaries.Seam152.CycleLift.Lift
import P196.Boundaries.Seam76.CycleLift.Assembly

/-! The modulo152 seam cycle uses the original absolute-phase MovingWall
pieces and trims. Its numeric ledger is imported from N76CycleLift through
trim-only equality; no literal ledger or border table is recomputed here. -/
namespace N152Audit

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift

def unrolledEdges (S : Nat → List Nat) : Nat → Nat → List MWEdge
  | _, 0 => []
  | t, n + 1 => localEdge t (S t) (S (t + 1)) :: unrolledEdges S (t + 1) n

def cycle152 (Q : Nat → List Nat) : List MWEdge :=
  unrolledEdges (fun t => Q (t % 152)) 0 456

/-- Only the trims enter these five quantities. The reference chain is the
already published original fixture, with an arbitrary empty seam table. -/
theorem unrolled_ledger_eq (S : Nat → List Nat) (t n : Nat) :
    (unrolledEdges S t n).length = (edgesQ (fun _ => []) t n).length ∧
    sumA (unrolledEdges S t n) = sumA (edgesQ (fun _ => []) t n) ∧
    sumK (unrolledEdges S t n) = sumK (edgesQ (fun _ => []) t n) ∧
    minA (unrolledEdges S t n) = minA (edgesQ (fun _ => []) t n) ∧
    minK (unrolledEdges S t n) = minK (edgesQ (fun _ => []) t n) := by
  induction n generalizing t with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨hl, ha, hk, hma, hmk⟩ := ih (t + 1)
    simp only [unrolledEdges, edgesQ, List.length_cons, sumA, sumK, minA, minK,
      localEdge, edge, makeEdge, hl, ha, hk, hma, hmk, and_self]

theorem unrolled_end (S : Nat → List Nat) (t n : Nat) :
    endB (unrolledEdges S t n) (pieces t).B = (pieces (t + n)).B ∧
    endU (unrolledEdges S t n) (pieces t).U = (pieces (t + n)).U ∧
    endJ (unrolledEdges S t n) (junction (pieces t) (S t)) =
      junction (pieces (t + n)) (S (t + n)) ∧
    endV (unrolledEdges S t n) (pieces t).V = (pieces (t + n)).V ∧
    endC (unrolledEdges S t n) (pieces t).C = (pieces (t + n)).C := by
  induction n generalizing t with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    have he : t + (n + 1) = (t + 1) + n := by omega
    simpa only [unrolledEdges, MovingWall.endB, endU, endJ, endV, MovingWall.endC,
      localEdge, makeEdge, he] using ih (t + 1)

theorem unrolled_checked (S : Nat → List Nat) (t n : Nat)
    (h : ∀ j, j < n →
      mwedgeOK 10 (localEdge (t + j) (S (t + j)) (S (t + j + 1))) = true) :
    mwchainOK 10 (unrolledEdges S t n) (pieces t).B (pieces t).U
      (junction (pieces t) (S t)) (pieces t).V (pieces t).C = true := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have ht : mwedgeOK 10 (localEdge t (S t) (S (t + 1))) = true := by
      simpa only [Nat.add_zero] using h 0 (by omega)
    have hr : ∀ j, j < n →
        mwedgeOK 10 (localEdge ((t + 1) + j) (S ((t + 1) + j))
          (S ((t + 1) + j + 1))) = true := by
      intro j hj
      have he : t + (j + 1) = (t + 1) + j := by omega
      simpa only [he] using h (j + 1) (by omega)
    have hi := ih (t + 1) hr
    simp only [unrolledEdges, mwchainOK, ht, Bool.and_true]
    simpa only [localEdge, makeEdge, decide_true, Bool.true_and] using hi

theorem cycle152_ledger (Q : Nat → List Nat) :
    (cycle152 Q).length = 456 ∧ sumA (cycle152 Q) = 915 ∧
    sumK (cycle152 Q) = 930 ∧ minA (cycle152 Q) = 2 ∧ minK (cycle152 Q) = 2 := by
  obtain ⟨hl, ha, hk, hma, hmk⟩ := unrolled_ledger_eq (fun t => Q (t % 152)) 0 456
  obtain ⟨hl0, ha0, hk0, hma0, hmk0⟩ := N76CycleLift.cycle_ledger (fun _ => [])
  exact ⟨hl.trans hl0, ha.trans ha0, hk.trans hk0, hma.trans hma0, hmk.trans hmk0⟩

theorem cycle152_gains (Q : Nat → List Nat) (a k : Nat) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    aEnd (cycle152 Q) a = a + 3 ∧ kEnd (cycle152 Q) k = k + 18 := by
  obtain ⟨hlen, hsa, hsk, hma, hmk⟩ := cycle152_ledger Q
  have hA := aEnd_spec (cycle152 Q) a (by simpa only [hma] using ha)
  have hK := kEnd_spec (cycle152 Q) k (by simpa only [hmk] using hk)
  rw [hlen, hsa] at hA
  rw [hlen, hsk] at hK
  omega

theorem cycle152_closes (Q : Nat → List Nat) :
    endB (cycle152 Q) (pieces 0).B = (pieces 0).B ∧
    endU (cycle152 Q) (pieces 0).U = (pieces 0).U ∧
    endJ (cycle152 Q) (junction (pieces 0) (Q 0)) = junction (pieces 0) (Q 0) ∧
    endV (cycle152 Q) (pieces 0).V = (pieces 0).V ∧
    endC (cycle152 Q) (pieces 0).C = (pieces 0).C := by
  have hp : pieces 456 = pieces 0 := by rfl
  have hm : 456 % 152 = 0 := by decide
  simpa only [cycle152, Nat.zero_add, Nat.zero_mod, hp, hm] using
    unrolled_end (fun t => Q (t % 152)) 0 456

theorem chain152_checked (Q : Nat → List Nat)
    (h : ∀ t, t < 456 → mwedgeOK 10 (edge152 Q t) = true) :
    mwchainOK 10 (cycle152 Q) (pieces 0).B (pieces 0).U
      (junction (pieces 0) (Q 0)) (pieces 0).V (pieces 0).C = true := by
  apply unrolled_checked (fun t => Q (t % 152)) 0 456
  intro j hj
  simpa only [Nat.zero_add, edge152, localEdge] using h j hj

theorem full_cycle152_checked (Q : Nat → List Nat)
    (h : ∀ t, t < 456 → mwedgeOK 10 (edge152 Q t) = true) :
    mwcycleOK 10 (cycle152 Q) (pieces 0).B (pieces 0).U
      (junction (pieces 0) (Q 0)) (pieces 0).V (pieces 0).C = true := by
  obtain ⟨hlen, hsa, hsk, _, _⟩ := cycle152_ledger Q
  obtain ⟨hB, hU, hJ, hV, hC⟩ := cycle152_closes Q
  have hc := chain152_checked Q h
  have hne : cycle152 Q ≠ [] := by
    intro hz
    rw [hz] at hlen
    contradiction
  have hne' : decide (cycle152 Q ≠ []) = true := by
    simpa only [decide_eq_true_eq] using hne
  simp only [mwcycleOK, hne', decide_true, hc, hB, hU, hJ, hV, hC,
    hlen, hsa, hsk, Bool.true_and]
  decide

/-- The original ordinary map returns with gains(3,18), without a one-lap
seam identification. The public positive seed definition is reused. -/
theorem cycle152_return_from_first152 (Q : Nat → List Nat)
    (h : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (a k : Nat) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    orbit 10 (seed Q a k) 456 = seed Q (a + 3) (k + 18) := by
  obtain ⟨hlen, _, _, hma, hmk⟩ := cycle152_ledger Q
  obtain ⟨hB, hU, hJ, hV, hC⟩ := cycle152_closes Q
  obtain ⟨hA, hK⟩ := cycle152_gains Q a k ha hk
  have hc := chain152_checked Q (all456_from_first152 Q h)
  have hr := (mwchain_run 10 (cycle152 Q) (pieces 0).B (pieces 0).U
    (junction (pieces 0) (Q 0)) (pieces 0).V (pieces 0).C a k
    hc (by simpa only [hma] using ha) (by simpa only [hmk] using hk)).2
  simpa only [seed, word, hlen, hB, hU, hJ, hV, hC, hA, hK] using hr

/-- Conditional ordinary decimal palindrome freedom at every time. No seam
witness, width restriction, model rows, or independent carry premise is supplied. -/
theorem lychrel_from_first152 (Q : Nat → List Nat)
    (h : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (a k : Nat) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    0 < seed Q a k ∧ Lychrel 10 (seed Q a k) := by
  obtain ⟨_, _, _, hma, hmk⟩ := cycle152_ledger Q
  refine ⟨N76CycleLift.seed_positive Q a k, ?_⟩
  exact lychrel_of_mwcycle 10 (cycle152 Q) (pieces 0).B (pieces 0).U
    (junction (pieces 0) (Q 0)) (pieces 0).V (pieces 0).C
    (full_cycle152_checked Q (all456_from_first152 Q h)) a k
    (by simpa only [hma] using ha) (by simpa only [hmk] using hk)

#print axioms unrolled_ledger_eq
#print axioms unrolled_end
#print axioms unrolled_checked
#print axioms cycle152_ledger
#print axioms cycle152_gains
#print axioms cycle152_closes
#print axioms chain152_checked
#print axioms full_cycle152_checked
#print axioms cycle152_return_from_first152
#print axioms lychrel_from_first152

end N152Audit
