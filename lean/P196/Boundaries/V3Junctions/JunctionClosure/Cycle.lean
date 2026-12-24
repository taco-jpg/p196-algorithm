import P196.Boundaries.V3Junctions.JunctionClosure.Step

/-! Exactly 72 junction splice equations, bounded sources, and literal junction
closure imply an original MovingWall cycle. The original all-time theorem is
reused; no alternative cycle checker or candidate junction is introduced. -/
namespace V3JunctionClosure
open Agent120.Neutral LatticeBand MovingWall
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def edges (J : Nat → List Nat) : Nat → Nat → List MWEdge
  | _, 0 => []
  | t, n + 1 => edge t (J t) (J (t + 1)) :: edges J (t + 1) n

theorem edges_length (J : Nat → List Nat) (t n : Nat) :
    (edges J t n).length = n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [edges, List.length_cons, ih]

theorem end_components (J : Nat → List Nat) (t n : Nat) :
    endB (edges J t n) (B t) = B (t + n) ∧
    endU (edges J t n) (U t) = U (t + n) ∧
    endJ (edges J t n) (J t) = J (t + n) ∧
    endV (edges J t n) (V t) = V (t + n) ∧
    endC (edges J t n) (C t) = C (t + n) := by
  induction n generalizing t with
  | zero => simp only [edges, MovingWall.endB, endU, endJ, endV, MovingWall.endC, Nat.add_zero, and_self]
  | succ n ih =>
      have hn : (t + 1) + n = t + (n + 1) := by omega
      simpa only [edges, MovingWall.endB, endU, endJ, endV, MovingWall.endC, edge, hn] using ih (t + 1)

theorem chain_checked (J : Nat → List Nat) (t n : Nat)
    (h : ∀ s, t ≤ s → s < t + n → mwedgeOK 10 (edge s (J s) (J (s + 1))) = true) :
    mwchainOK 10 (edges J t n) (B t) (U t) (J t) (V t) (C t) = true := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
      have he := h t (Nat.le_refl _) (by omega)
      have ht := ih (t + 1) (fun s hs hs' => h s (by omega) (by omega))
      simp only [edges, mwchainOK, edge, decide_true, Bool.true_and]
      rw [Bool.and_eq_true]
      exact ⟨he, ht⟩

private theorem sumA_edges (J : Nat → List Nat) (t n : Nat) :
    sumA (edges J t n) = 2 * n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
      change 1 + 1 + sumA (edges J (t + 1) n) = 2 * (n + 1)
      rw [ih]
      omega

private theorem minA_edges (J : Nat → List Nat) (t n : Nat) :
    minA (edges J t (n + 1)) = 2 := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
      change max 2 (minA (edges J (t + 1) (n + 1)) + 2 - (1 + 1)) = 2
      rw [ih]
      decide

private theorem minK_edges (J : Nat → List Nat) (t n : Nat) :
    minK (edges J t (n + 1)) = 2 := by
  induction n generalizing t with
  | zero =>
      have hp : 1 ≤ pC t := by unfold pC; omega
      change max 2 (0 + 2 - (1 + pC t)) = 2
      omega
  | succ n ih =>
      have hp : 1 ≤ pC t := by unfold pC; omega
      change max 2 (minK (edges J (t + 1) (n + 1)) + 2 - (1 + pC t)) = 2
      rw [ih]
      omega

private theorem sumK_edges (J : Nat → List Nat) (t n : Nat) :
    sumK (edges J t n) = ((List.range' t n).map (fun s => 1 + pC s)).sum := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
      simpa only [edges, sumK, edge, List.range'_succ, List.map_cons,
        List.sum_cons] using congrArg (fun z => 1 + pC t + z) (ih (t + 1))

/-- Exact original-checker ledger, independent of all junction contents. -/
theorem cycle_ledger (J : Nat → List Nat) :
    (edges J 0 72).length = 72 ∧ sumA (edges J 0 72) = 144 ∧
    sumK (edges J 0 72) = 150 ∧ minA (edges J 0 72) = 2 ∧
    minK (edges J 0 72) = 2 := by
  have hk : sumK (edges J 0 72) = 150 := by
    rw [sumK_edges]
    decide +kernel
  exact ⟨edges_length J 0 72, sumA_edges J 0 72, hk,
    minA_edges J 0 71, minK_edges J 0 71⟩

/-- The original counter functions give outer gain zero and inner gain six. -/
theorem cycle_counters (J : Nat → List Nat) (a k : Nat) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    aEnd (edges J 0 72) a = a ∧ kEnd (edges J 0 72) k = k + 6 := by
  have hl := cycle_ledger J
  generalize he : edges J 0 72 = es at hl ⊢
  obtain ⟨hlen, hsA, hsK, hmA, hmK⟩ := hl
  have hA := aEnd_spec es a (by rw [hmA]; exact ha)
  have hK := kEnd_spec es k (by rw [hmK]; exact hk)
  rw [hlen, hsA] at hA
  rw [hlen, hsK] at hK
  constructor
  · exact Nat.add_right_cancel hA
  · have hh : kEnd es k + 144 = (k + 6) + 144 := by
      simpa only [Nat.add_assoc] using hK
    exact Nat.add_right_cancel hh

/-- The unknown inputs are precisely bounded junctions, 72 exact splices,
and literal junction closure. All other checks are supplied by the background. -/
theorem cycle_checked (J : Nat → List Nat)
    (hbound : ∀ t, t < 72 → ∀ v ∈ J t, v ≤ 18)
    (hsplice : ∀ t, t < 72 →
      mwNextJ 10 (B t) (U t) (J t) (V t) (C t) =
        rp (U (t + 1)) 1 ++ (J (t + 1) ++ rp (V (t + 1)) 1))
    (hclose : J 72 = J 0) :
    mwcycleOK 10 (edges J 0 72) (B 0) (U 0) (J 0) (V 0) (C 0) = true := by
  have hchain := chain_checked J 0 72 (fun s _ hs =>
    (edge_iff_junction s (J s) (J (s + 1)) (hbound s (by omega))).2
      (hsplice s (by omega)))
  have hend := end_components J 0 72
  have hledger := cycle_ledger J
  generalize he : edges J 0 72 = es at hchain hend hledger ⊢
  simp only [Nat.zero_add] at hend
  obtain ⟨hb, hu, hj, hv, hc⟩ := hend
  have hphase := background_reduce 72 0
  simp only [Nat.add_zero, show 72 % 24 = 0 from rfl] at hphase
  obtain ⟨hb72, hu72, hv72, hc72, _, _⟩ := hphase
  have hB := hb.trans hb72
  have hU := hu.trans hu72
  have hJ := hj.trans hclose
  have hV := hv.trans hv72
  have hC := hc.trans hc72
  obtain ⟨hlen, hsumA, hsumK, _, _⟩ := hledger
  have hne : es ≠ [] := by
    intro hempty
    rw [hempty] at hlen
    contradiction
  have hgainA : 2 * es.length ≤ sumA es := by omega
  have hgainK : 2 * es.length ≤ sumK es := by omega
  simp only [mwcycleOK, Bool.and_eq_true, decide_eq_true_eq]
  repeat' apply And.intro
  all_goals assumption

theorem source_positive (J : List Nat) (a k : Nat) :
    0 < val 10 (mwtm (B 0) (U 0) J (V 0) (C 0) a k) := by
  unfold mwtm
  rw [val_append]
  have hb : 0 < val 10 (B 0) := P8UniversalPump.cap_value_positive (phase 0)
  omega

/-- Every counter choice a,k >= 2 gives an ordinary positive decimal Lychrel
seed once the 72 exact junction equations and closure are supplied. -/
theorem positive_lychrel_of_junctions (J : Nat → List Nat)
    (hbound : ∀ t, t < 72 → ∀ v ∈ J t, v ≤ 18)
    (hsplice : ∀ t, t < 72 →
      mwNextJ 10 (B t) (U t) (J t) (V t) (C t) =
        rp (U (t + 1)) 1 ++ (J (t + 1) ++ rp (V (t + 1)) 1))
    (hclose : J 72 = J 0) (a k : Nat) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    0 < val 10 (mwtm (B 0) (U 0) (J 0) (V 0) (C 0) a k) ∧
      Lychrel 10 (val 10 (mwtm (B 0) (U 0) (J 0) (V 0) (C 0) a k)) := by
  refine ⟨source_positive (J 0) a k, ?_⟩
  have hc := cycle_checked J hbound hsplice hclose
  have hl := cycle_ledger J
  generalize he : edges J 0 72 = es at hc hl
  exact lychrel_of_mwcycle 10 es (B 0) (U 0) (J 0) (V 0) (C 0) hc a k
    (by rw [hl.2.2.2.1]; exact ha) (by rw [hl.2.2.2.2]; exact hk)

/-- A concrete permitted starting counter choice is (2,2). The junction
sequence is still a hypothesis; this statement asserts no witness by itself. -/
theorem positive_seed_at_two (J : Nat → List Nat)
    (hbound : ∀ t, t < 72 → ∀ v ∈ J t, v ≤ 18)
    (hsplice : ∀ t, t < 72 →
      mwNextJ 10 (B t) (U t) (J t) (V t) (C t) =
        rp (U (t + 1)) 1 ++ (J (t + 1) ++ rp (V (t + 1)) 1))
    (hclose : J 72 = J 0) :
    0 < val 10 (mwtm (B 0) (U 0) (J 0) (V 0) (C 0) 2 2) ∧
      Lychrel 10 (val 10 (mwtm (B 0) (U 0) (J 0) (V 0) (C 0) 2 2)) :=
  positive_lychrel_of_junctions J hbound hsplice hclose 2 2 (by decide) (by decide)

#print axioms edges_length
#print axioms end_components
#print axioms chain_checked
#print axioms cycle_ledger
#print axioms cycle_counters
#print axioms cycle_checked
#print axioms source_positive
#print axioms positive_lychrel_of_junctions
#print axioms positive_seed_at_two
end V3JunctionClosure
