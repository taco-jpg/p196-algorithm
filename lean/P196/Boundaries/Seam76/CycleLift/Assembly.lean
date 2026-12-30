import P196.Boundaries.Seam76.AssemblyMod11.Data

/-! The exact 456-edge N76 fixture ledger. Every physical conclusion in this
module requires acceptance of all 456 original `N76AssemblyMod11.edge` values.
No width assumption or 76-to-456 acceptance implication is supplied here. -/

namespace N76CycleLift

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def edgesQ (Q : Nat → List Nat) : Nat → Nat → List MWEdge
  | _, 0 => []
  | t, n + 1 => edge Q t :: edgesQ Q (t + 1) n

def cycle (Q : Nat → List Nat) : List MWEdge := edgesQ Q 0 456

def seed (Q : Nat → List Nat) (a k : Nat) : Nat :=
  val 10 (word (pieces 0) (Q 0) a k)

theorem edgesQ_length (Q : Nat → List Nat) (t n : Nat) :
    (edgesQ Q t n).length = n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [edgesQ, List.length_cons, ih]

theorem ledger_independent (Q R : Nat → List Nat) (t n : Nat) :
    sumA (edgesQ Q t n) = sumA (edgesQ R t n) ∧
    sumK (edgesQ Q t n) = sumK (edgesQ R t n) ∧
    minA (edgesQ Q t n) = minA (edgesQ R t n) ∧
    minK (edgesQ Q t n) = minK (edgesQ R t n) := by
  induction n generalizing t with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
      obtain ⟨ha, hk, hma, hmk⟩ := ih (t + 1)
      simp only [edgesQ, sumA, sumK, minA, minK, edge, makeEdge,
        ha, hk, hma, hmk, and_self]

private theorem literal_ledger :
    sumA (cycle (fun _ => [])) = 915 ∧
    sumK (cycle (fun _ => [])) = 930 ∧
    minA (cycle (fun _ => [])) = 2 ∧
    minK (cycle (fun _ => [])) = 2 := by
  decide +kernel

/-- The counts depend only on the original trims, even when Q is arbitrary. -/
theorem cycle_ledger (Q : Nat → List Nat) :
    (cycle Q).length = 456 ∧ sumA (cycle Q) = 915 ∧
    sumK (cycle Q) = 930 ∧ minA (cycle Q) = 2 ∧ minK (cycle Q) = 2 := by
  obtain ⟨ha, hk, hma, hmk⟩ := ledger_independent Q (fun _ => []) 0 456
  obtain ⟨ha0, hk0, hma0, hmk0⟩ := literal_ledger
  exact ⟨edgesQ_length Q 0 456, ha.trans ha0, hk.trans hk0,
    hma.trans hma0, hmk.trans hmk0⟩

theorem cycle_gains (Q : Nat → List Nat) (a k : Nat) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    aEnd (cycle Q) a = a + 3 ∧ kEnd (cycle Q) k = k + 18 := by
  obtain ⟨hlen, hsa, hsk, hma, hmk⟩ := cycle_ledger Q
  have hA := aEnd_spec (cycle Q) a (by simpa only [hma] using ha)
  have hK := kEnd_spec (cycle Q) k (by simpa only [hmk] using hk)
  rw [hlen, hsa] at hA
  rw [hlen, hsk] at hK
  omega

theorem edgesQ_end (Q : Nat → List Nat) (t n : Nat) :
    endB (edgesQ Q t n) (pieces t).B = (pieces (t + n)).B ∧
    endU (edgesQ Q t n) (pieces t).U = (pieces (t + n)).U ∧
    endJ (edgesQ Q t n) (junction (pieces t) (Q (t % 76))) =
      junction (pieces (t + n)) (Q ((t + n) % 76)) ∧
    endV (edgesQ Q t n) (pieces t).V = (pieces (t + n)).V ∧
    endC (edgesQ Q t n) (pieces t).C = (pieces (t + n)).C := by
  induction n generalizing t with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
      have ht : t + (n + 1) = (t + 1) + n := by omega
      simpa only [edgesQ, MovingWall.endB, endU, endJ, endV, MovingWall.endC,
        edge, makeEdge, ht] using ih (t + 1)

theorem cycle_closes (Q : Nat → List Nat) :
    endB (cycle Q) (pieces 0).B = (pieces 0).B ∧
    endU (cycle Q) (pieces 0).U = (pieces 0).U ∧
    endJ (cycle Q) (junction (pieces 0) (Q 0)) = junction (pieces 0) (Q 0) ∧
    endV (cycle Q) (pieces 0).V = (pieces 0).V ∧
    endC (cycle Q) (pieces 0).C = (pieces 0).C := by
  have hp : pieces 456 = pieces 0 := by rfl
  have hm : 456 % 76 = 0 := by decide
  simpa only [cycle, Nat.zero_add, Nat.zero_mod, hp, hm] using edgesQ_end Q 0 456

theorem edgesQ_checked (Q : Nat → List Nat) (t n : Nat)
    (h : ∀ j, j < n → mwedgeOK 10 (edge Q (t + j)) = true) :
    mwchainOK 10 (edgesQ Q t n) (pieces t).B (pieces t).U
      (junction (pieces t) (Q (t % 76))) (pieces t).V (pieces t).C = true := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
      have ht : mwedgeOK 10 (edge Q t) = true := by
        simpa only [Nat.add_zero] using h 0 (by omega)
      have hr : ∀ j, j < n → mwedgeOK 10 (edge Q ((t + 1) + j)) = true := by
        intro j hj
        have hj' : j + 1 < n + 1 := by omega
        have he : t + (j + 1) = (t + 1) + j := by omega
        simpa only [he] using h (j + 1) hj'
      have hi := ih (t + 1) hr
      simp only [edgesQ, mwchainOK, ht, Bool.and_true]
      simpa only [edge, makeEdge, decide_true, Bool.true_and] using hi

/-- Acceptance of every original edge makes the full original checker succeed. -/
theorem full_cycle_checked (Q : Nat → List Nat)
    (h : ∀ t, t < 456 → mwedgeOK 10 (edge Q t) = true) :
    mwcycleOK 10 (cycle Q) (pieces 0).B (pieces 0).U
      (junction (pieces 0) (Q 0)) (pieces 0).V (pieces 0).C = true := by
  obtain ⟨hlen, hsa, hsk, _, _⟩ := cycle_ledger Q
  obtain ⟨hB, hU, hJ, hV, hC⟩ := cycle_closes Q
  have hc := edgesQ_checked Q 0 456 (by
    intro j hj
    simpa only [Nat.zero_add] using h j hj)
  have hc' : mwchainOK 10 (cycle Q) (pieces 0).B (pieces 0).U
      (junction (pieces 0) (Q 0)) (pieces 0).V (pieces 0).C = true := hc
  have hne : cycle Q ≠ [] := by
    intro hz
    rw [hz] at hlen
    contradiction
  have hne' : decide (cycle Q ≠ []) = true := by
    simpa only [decide_eq_true_eq] using hne
  simp only [mwcycleOK, hne', decide_true, hc', hB, hU, hJ, hV, hC,
    hlen, hsa, hsk, Bool.true_and]
  decide

/-- The literal fixture returns after 456 ordinary steps with gains (3,18). -/
theorem cycle_return (Q : Nat → List Nat)
    (h : ∀ t, t < 456 → mwedgeOK 10 (edge Q t) = true)
    (a k : Nat) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    orbit 10 (seed Q a k) 456 = seed Q (a + 3) (k + 18) := by
  obtain ⟨hlen, _, _, hma, hmk⟩ := cycle_ledger Q
  obtain ⟨hB, hU, hJ, hV, hC⟩ := cycle_closes Q
  obtain ⟨hA, hK⟩ := cycle_gains Q a k ha hk
  have hc := edgesQ_checked Q 0 456 (by
    intro j hj
    simpa only [Nat.zero_add] using h j hj)
  have hr := (mwchain_run 10 (cycle Q) (pieces 0).B (pieces 0).U
    (junction (pieces 0) (Q 0)) (pieces 0).V (pieces 0).C a k
    hc (by simpa only [hma] using ha) (by simpa only [hmk] using hk)).2
  simpa only [seed, word, hlen, hB, hU, hJ, hV, hC, hA, hK] using hr

theorem seed_positive (Q : Nat → List Nat) (a k : Nat) : 0 < seed Q a k := by
  have hh : (word (pieces 0) (Q 0) a k).head? = some 17 := by rfl
  cases hw : word (pieces 0) (Q 0) a k with
  | nil => simp only [hw, List.head?_nil] at hh; contradiction
  | cons d ds =>
      have hd : d = 17 := by simpa only [hw, List.head?_cons, Option.some.injEq] using hh
      simp only [seed, hw, val_cons, hd]
      omega

/-- This is conditional on all 456 physical checks, with no seam-width premise. -/
theorem lychrel_from_full_acceptance (Q : Nat → List Nat)
    (h : ∀ t, t < 456 → mwedgeOK 10 (edge Q t) = true)
    (a k : Nat) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    0 < seed Q a k ∧ Lychrel 10 (seed Q a k) := by
  obtain ⟨_, _, _, hma, hmk⟩ := cycle_ledger Q
  refine ⟨seed_positive Q a k, ?_⟩
  exact lychrel_of_mwcycle 10 (cycle Q) (pieces 0).B (pieces 0).U
    (junction (pieces 0) (Q 0)) (pieces 0).V (pieces 0).C
    (full_cycle_checked Q h) a k
    (by simpa only [hma] using ha) (by simpa only [hmk] using hk)

end N76CycleLift

#print axioms N76CycleLift.edgesQ_length
#print axioms N76CycleLift.ledger_independent
#print axioms N76CycleLift.cycle_ledger
#print axioms N76CycleLift.cycle_gains
#print axioms N76CycleLift.edgesQ_end
#print axioms N76CycleLift.cycle_closes
#print axioms N76CycleLift.edgesQ_checked
#print axioms N76CycleLift.full_cycle_checked
#print axioms N76CycleLift.cycle_return
#print axioms N76CycleLift.seed_positive
#print axioms N76CycleLift.lychrel_from_full_acceptance
