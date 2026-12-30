import P196.Boundaries.Scalar240.Gauge.GaugeLists
import P196.Periodic.Rec0.SharpShield.Prefix

/-! Finite exterior facts for the actual rec0 assembly of arbitrary accepted
W20 rows. Positive scalar-stock lengths are explicitly [2,1,1,2]. -/
namespace W20ScalarT240.Assembly
open Agent120.Neutral LatticeBand P8UniversalPump P8SharpShield
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def phase (t : Nat) : Fin 8 := ⟨t % 8, Nat.mod_lt _ (by decide)⟩
def stockLength (t : Nat) : Nat := if t % 4 = 0 ∨ t % 4 = 3 then 2 else 1
def cutPrefix (t : Nat) : List Nat := (leftRow t).take (cut t % 20)
def winding (t : Nat) : Nat := cut (t + 1) / 20 - cut t / 20
def consumed (t : Nat) : List Nat :=
  if advance t = 1 then [(leftRow ((t + 1) % 240)).getD (cut t % 20) 0] else []
def stockCentre (t : Nat) (Q : List Nat) : List Nat :=
  Q ++ List.replicate (stockLength t) (scalar t) ++ Q.reverse
def smallCentre (t : Nat) (Q : List Nat) : List Nat :=
  frame (cutPrefix t) (stockCentre t Q)
def exterior (t : Nat) : List Nat :=
  cap (phase t) ++ tile (phase t) ++ cutPrefix t
def nextExterior (t : Nat) : List Nat :=
  cap (phase (t + 1)) ++
    rp (tile (phase (t + 1))) (1 + winding t) ++ cutPrefix (t + 1)
def branch (t : Nat) : List Nat :=
  branchPrefix (exterior t) (leftHigh t (cut t))

def ExteriorFacts (t : Nat) : Prop :=
  (exterior t).all (fun v => decide (v ≤ 18)) = true ∧
  exterior t ≠ [] ∧
  (Agent120.Neutral.norm 10 (exterior t) 0).2 = leftLow t (cut t) ∧
  (∀ h : Fin 2, gamma (exterior t) h.val = clock t ∧
    (clock t = 0 → (highDigits (exterior t) h.val).getLast? ≠ some 0)) ∧
  leftHigh t (cut t) ≤ 1 ∧
  (highDigits (exterior t) (leftHigh t (cut t))).headD 0 =
    leftHighDigit t (cut t + 19) ∧
  nextExterior t = branch t ++ consumed t

def StockFacts (t : Nat) : Prop :=
  scalar t ≤ 18 ∧ 0 < stockLength t ∧
  Agent120.Neutral.norm 10 (List.replicate (stockLength t) (scalar t))
    (scalarCarry t) =
      (List.replicate (stockLength t) (scalarDigit t), scalarCarry t) ∧
  scalar (t + 1) = scalar ((t + 1) % 240) ∧
  scalar (t + 1) = 2 * scalarDigit t ∧
  ((clock t = 0 ∧ advance t = 0 ∧ stockLength (t + 1) = stockLength t) ∨
   (clock t = 1 ∧ advance t = 0 ∧ stockLength t = 1 ∧ stockLength (t + 1) = 2) ∨
   (clock t = 1 ∧ advance t = 1 ∧ stockLength t = 2 ∧ stockLength (t + 1) = 1))

theorem exterior_facts_checked : ∀ t : Fin 240, ExteriorFacts t.val := by
  unfold ExteriorFacts
  decide +kernel

theorem stock_facts_checked : ∀ t : Fin 240, StockFacts t.val := by
  unfold StockFacts
  decide +kernel

theorem exterior_facts (t : Nat) (ht : t < 240) : ExteriorFacts t :=
  exterior_facts_checked ⟨t, ht⟩
theorem stock_facts (t : Nat) (ht : t < 240) : StockFacts t :=
  stock_facts_checked ⟨t, ht⟩

theorem phase_next (t : Nat) : nextPhase (phase t) = phase (t + 1) := by
  apply Fin.ext
  simp only [nextPhase, phase]
  omega

theorem cut_step (t : Nat) : cut (t + 1) = cut t + advance t := by
  unfold cut advance
  split <;> omega

theorem winding_step (t : Nat) :
    cut (t + 1) / 20 = cut t / 20 + winding t := by
  have hc := cut_step t
  unfold winding
  omega

theorem leftRow_eq_tile (t : Nat) : leftRow t = tile (phase t) := by
  have hh : ∀ i : Fin 8, leftRow i.val = tile i := by decide +kernel
  simpa only [leftRow, phase, Nat.mod_mod] using
    hh ⟨t % 8, Nat.mod_lt _ (by decide)⟩

theorem cutPrefix_length (t : Nat) : (cutPrefix t).length = cut t % 20 := by
  simp only [cutPrefix, List.length_take, leftRow_eq_tile,
    (phase_bounds (phase t)).2.1]
  exact Nat.min_eq_left (Nat.le_of_lt (Nat.mod_lt _ (by decide)))

theorem cutPrefix_bounded (t : Nat) (ht : t < 240) :
    ∀ v ∈ cutPrefix t, v ≤ 18 := by
  intro v hv
  have hb := (exterior_facts t ht).1
  apply of_decide_eq_true
  apply List.all_eq_true.mp hb v
  simp only [exterior, List.mem_append]
  exact Or.inr hv

theorem stockCentre_bounded (t : Nat) (ht : t < 240) (Q : List Nat)
    (hQ : ∀ v ∈ Q, v ≤ 18) :
    ∀ v ∈ stockCentre t Q, v ≤ 18 := by
  intro v hv
  simp only [stockCentre, List.mem_append, List.mem_reverse] at hv
  rcases hv with ((hv | hv) | hv)
  · exact hQ v hv
  · have he : v = scalar t := List.eq_of_mem_replicate hv
    rw [he]
    exact (stock_facts t ht).1
  · exact hQ v hv

theorem smallCentre_bounded (t : Nat) (ht : t < 240) (Q : List Nat)
    (hQ : ∀ v ∈ Q, v ≤ 18) :
    ∀ v ∈ smallCentre t Q, v ≤ 18 := by
  intro v hv
  simp only [smallCentre, frame, List.mem_append, List.mem_reverse] at hv
  rcases hv with ((hv | hv) | hv)
  · exact cutPrefix_bounded t ht v hv
  · exact stockCentre_bounded t ht Q hQ v hv
  · exact cutPrefix_bounded t ht v hv

theorem source_word_eq (t : Nat) (Q : List Nat) :
    template (phase t) 1 (smallCentre t Q) =
      frame (exterior t) (stockCentre t Q) := by
  simp only [template, smallCentre, exterior, frame, rp_succ, rp_zero,
    List.append_nil, List.reverse_append, List.append_assoc]

theorem target_word_eq (t : Nat) (Q : List Nat) :
    template (phase (t + 1)) (1 + winding t) (smallCentre (t + 1) Q) =
      frame (nextExterior t) (stockCentre (t + 1) Q) := by
  simp only [template, smallCentre, nextExterior, frame,
    List.reverse_append, reverse_rp, List.append_assoc]

#print axioms exterior_facts_checked
#print axioms stock_facts_checked
#print axioms phase_next
#print axioms cut_step
#print axioms winding_step
#print axioms source_word_eq
#print axioms target_word_eq

end W20ScalarT240.Assembly
