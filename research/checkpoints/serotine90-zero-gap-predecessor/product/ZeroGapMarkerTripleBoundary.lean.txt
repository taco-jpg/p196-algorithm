import P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar

/-!
The empty neutral collar has its own exact product-port classification.
The six edges share their three original carry states at every boundary.
The witnesses below terminate immediately after the low-marker edge.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleBoundary

local notation "TPSymbol" => _root_.P196.Agent9.InverseFibers.Symbol
local notation "TPState" => _root_.Direct196Nongrowth.TripleProduct.ProductState
local notation "TPEdge" => _root_.Direct196Nongrowth.TripleProduct.edgeB

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def BoundaryExitPair (p : TPState) (x : TPSymbol) : Prop :=
  (p.val = 2 ∧ x.val = 0) ∨
  (p.val = 6 ∧ (x.val = 4 ∨ x.val = 5)) ∨
  (p.val = 18 ∧ (x.val = 1 ∨ x.val = 2 ∨ x.val = 3)) ∨
  (p.val = 22 ∧ (x.val = 4 ∨ x.val = 6 ∨ x.val = 7 ∨ x.val = 8))

private theorem two_exit :
    ∀ x : TPSymbol, x.val ≤ 8 →
      ((∃ r : TPState, TPEdge x (2 : TPState) r = true) ↔ x.val = 0) := by
  have hnecessary :
      ∀ x : TPSymbol, ∀ r : TPState, x.val ≤ 8 →
        TPEdge x (2 : TPState) r = true → x.val = 0 := by
    decide
  intro x hx
  constructor
  · rintro ⟨r, he⟩
    exact hnecessary x r hx he
  · intro hzero
    have hcert :
        ∀ y : TPSymbol, y.val = 0 →
          TPEdge y (2 : TPState) (0 : TPState) = true := by
      decide
    exact ⟨0, hcert x hzero⟩

private theorem six_exit :
    ∀ x : TPSymbol, x.val ≤ 8 →
      ((∃ r : TPState, TPEdge x (6 : TPState) r = true) ↔
        x.val = 4 ∨ x.val = 5) := by
  have hnecessary :
      ∀ x : TPSymbol, ∀ r : TPState, x.val ≤ 8 →
        TPEdge x (6 : TPState) r = true →
          x.val = 4 ∨ x.val = 5 := by
    decide
  intro x hx
  constructor
  · rintro ⟨r, he⟩
    exact hnecessary x r hx he
  · intro hallowed
    have hcert :
        ∀ y : TPSymbol, (y.val = 4 ∨ y.val = 5) →
          TPEdge y (6 : TPState)
            (if y.val = 4 then 9 else 8) = true := by
      decide
    exact ⟨if x.val = 4 then 9 else 8, hcert x hallowed⟩

private theorem eighteen_exit :
    ∀ x : TPSymbol, x.val ≤ 8 →
      ((∃ r : TPState, TPEdge x (18 : TPState) r = true) ↔
        x.val = 1 ∨ x.val = 2 ∨ x.val = 3) := by
  have hnecessary :
      ∀ x : TPSymbol, ∀ r : TPState, x.val ≤ 8 →
        TPEdge x (18 : TPState) r = true →
          x.val = 1 ∨ x.val = 2 ∨ x.val = 3 := by
    decide
  intro x hx
  constructor
  · rintro ⟨r, he⟩
    exact hnecessary x r hx he
  · intro hallowed
    have hcert :
        ∀ y : TPSymbol, (y.val = 1 ∨ y.val = 2 ∨ y.val = 3) →
          TPEdge y (18 : TPState)
            (if y.val = 1 then 21 else 32) = true := by
      decide
    exact ⟨if x.val = 1 then 21 else 32, hcert x hallowed⟩

private theorem twenty_two_exit (x : TPSymbol) (hx : x.val ≤ 8) :
    (∃ r : TPState, TPEdge x (22 : TPState) r = true) ↔
      x.val = 4 ∨ x.val = 6 ∨ x.val = 7 ∨ x.val = 8 := by
  constructor
  · rintro ⟨r, he⟩
    obtain ⟨_, _, _, _, _, _, _, hallowed⟩ :=
      ZeroGapMarkerTripleCollar.edge22_exact_exit x r hx he
    exact hallowed
  · intro hallowed
    have hcert :
        ∀ y : TPSymbol, (y.val = 4 ∨ y.val = 6 ∨ y.val = 7 ∨ y.val = 8) →
          TPEdge y (22 : TPState)
            (if y.val = 4 then 20 else if y.val = 6 then 29 else 40) = true := by
      decide
    exact ⟨if x.val = 4 then 20 else if x.val = 6 then 29 else 40,
      hcert x hallowed⟩

private theorem high_first_no_low_edge
    (x : TPSymbol) (p r : TPState) (hx : x.val ≤ 8)
    (hp : _root_.P196.Agent9.InverseFibers.high
      (_root_.Direct196Nongrowth.TripleProduct.first p) = 1) :
    TPEdge x p r ≠ true := by
  intro he
  have hz := ZeroGapMarkerTripleCollar.low_edge_first_high_zero x p r hx he
  omega

private theorem boundary_rows (x : TPSymbol) (p : TPState)
    (hp : ZeroGapMarkerTripleCollar.PrefixTarget p) (hx : x.val ≤ 8) :
    (∃ r : TPState, TPEdge x p r = true) ↔ BoundaryExitPair p x := by
  have hv2 : (2 : TPState).val = 2 := rfl
  have hv3 : (3 : TPState).val = 3 := rfl
  have hv6 : (6 : TPState).val = 6 := rfl
  have hv7 : (7 : TPState).val = 7 := rfl
  have hv18 : (18 : TPState).val = 18 := rfl
  have hv19 : (19 : TPState).val = 19 := rfl
  have hv22 : (22 : TPState).val = 22 := rfl
  have hv23 : (23 : TPState).val = 23 := rfl
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [BoundaryExitPair, hv2] using two_exit x hx
  · have hn : ¬ ∃ r : TPState, TPEdge x (3 : TPState) r = true := by
      rintro ⟨r, he⟩
      exact high_first_no_low_edge x 3 r hx (by decide) he
    simp [BoundaryExitPair, hn, hv3]
  · simpa [BoundaryExitPair, hv6] using six_exit x hx
  · have hn : ¬ ∃ r : TPState, TPEdge x (7 : TPState) r = true := by
      rintro ⟨r, he⟩
      exact high_first_no_low_edge x 7 r hx (by decide) he
    simp [BoundaryExitPair, hn, hv7]
  · simpa [BoundaryExitPair, hv18] using eighteen_exit x hx
  · have hn : ¬ ∃ r : TPState, TPEdge x (19 : TPState) r = true := by
      rintro ⟨r, he⟩
      exact high_first_no_low_edge x 19 r hx (by decide) he
    simp [BoundaryExitPair, hn, hv19]
  · simpa [BoundaryExitPair, hv22] using twenty_two_exit x hx
  · have hn : ¬ ∃ r : TPState, TPEdge x (23 : TPState) r = true := by
      rintro ⟨r, he⟩
      exact high_first_no_low_edge x 23 r hx (by decide) he
    simp [BoundaryExitPair, hn, hv23]

/-- Exact low-edge extension criterion at the state reached by the SAME
connected five-edge prefix. A supplied sixth edge provides its own target
as the existential witness on the left. -/
theorem empty_collar_exit_iff
    (labels : Nat → TPSymbol) (states : Nat → TPState)
    (hroot : states 0 = 0)
    (hedges : ∀ i, i < 5 →
      TPEdge (labels i) (states i) (states (i+1)) = true)
    (h0 : labels 0 = 1) (h1 : labels 1 = 0)
    (h2 : labels 2 = 10) (h3 : labels 3 = 0)
    (h4 : labels 4 = 10) (hx : (labels 5).val ≤ 8) :
    (∃ r : TPState, TPEdge (labels 5) (states 5) r = true) ↔
      BoundaryExitPair (states 5) (labels 5) := by
  obtain ⟨_, _, _, _, hp⟩ :=
    ZeroGapMarkerTripleCollar.prefix_states
      labels states hroot hedges h0 h1 h2 h3 h4
  exact boundary_rows (labels 5) (states 5) hp hx

private def witnessStart (x : TPSymbol) : TPState :=
  match x.val with
  | 0 => 2
  | 1 => 18
  | 2 => 18
  | 3 => 18
  | 4 => 6
  | 5 => 6
  | _ => 22

private def witnessEnd (x : TPSymbol) : TPState :=
  match x.val with
  | 0 => 0
  | 1 => 21
  | 2 => 32
  | 3 => 32
  | 4 => 9
  | 5 => 8
  | 6 => 29
  | _ => 40

private theorem witness_edges :
    ∀ x : TPSymbol, x.val ≤ 8 →
      TPEdge (10 : TPSymbol) (1 : TPState) (witnessStart x) = true ∧
      TPEdge x (witnessStart x) (witnessEnd x) = true := by
  decide

/-- Every low label extends some full six-edge prefix. The displayed
intermediate states are shared by successive original product edges. -/
theorem every_low_marker_has_empty_collar_path
    (x : TPSymbol) (hx : x.val ≤ 8) :
    ∃ p r : TPState,
      TPEdge (1 : TPSymbol) (0 : TPState) (0 : TPState) = true ∧
      TPEdge (0 : TPSymbol) (0 : TPState) (1 : TPState) = true ∧
      TPEdge (10 : TPSymbol) (1 : TPState) (2 : TPState) = true ∧
      TPEdge (0 : TPSymbol) (2 : TPState) (1 : TPState) = true ∧
      TPEdge (10 : TPSymbol) (1 : TPState) p = true ∧
      TPEdge x p r = true := by
  obtain ⟨h5, h6⟩ := witness_edges x hx
  exact ⟨witnessStart x, witnessEnd x,
    by decide, by decide, by decide, by decide, h5, h6⟩

#print axioms empty_collar_exit_iff
#print axioms every_low_marker_has_empty_collar_path

end P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleBoundary
