import P196.Boundaries.Scalar240.Assembly.AssemblyStep

/-! Complete raw return from arbitrary accepted original W20 rows.
No witness, row symmetry restriction, or shield hypothesis is assumed. -/
namespace W20ScalarT240.Assembly
open Agent120.Neutral LatticeBand P8UniversalPump P8SharpShield
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def capRow (rows : List (List Nat)) (t : Nat) : List Nat :=
  rows.getD (t % 240) []
def initialCentre (Q : List Nat) : List Nat := Q ++ [8, 8] ++ Q.reverse
def assembledWord (q t : Nat) (rows : List (List Nat)) : List Nat :=
  template (phase t) (q + cut t / 20) (smallCentre t (capRow rows t))

def fullPrefix (q t : Nat) : List Nat :=
  cap (phase t) ++ rp (tile (phase t)) (q + cut t / 20) ++ cutPrefix t

theorem assembled_word_frame (q t : Nat) (rows : List (List Nat)) :
    assembledWord q t rows =
      frame (fullPrefix q t) (stockCentre t (capRow rows t)) := by
  simp only [assembledWord, template, smallCentre, fullPrefix, frame,
    List.reverse_append, reverse_rp, List.append_assoc]

theorem fullPrefix_length (q t : Nat) :
    (fullPrefix q t).length = 39 + 20 * q + cut t := by
  simp only [fullPrefix, List.length_append, (phase_bounds (phase t)).1,
    length_rp, (phase_bounds (phase t)).2.1, cutPrefix_length]
  omega

theorem smallCentre_zero (Q : List Nat) : smallCentre 0 Q = initialCentre Q := by
  simp only [smallCentre, cutPrefix, stockCentre, stockLength, scalar,
    cut, frame, initialCentre] <;> simp

theorem smallCentre_240 (Q : List Nat) : smallCentre 240 Q = initialCentre Q := by
  simp only [smallCentre, cutPrefix, stockCentre, stockLength, scalar,
    cut, frame, initialCentre] <;> simp

theorem initialCentre_bounded (Q : List Nat) (hQ : ∀ v ∈ Q, v ≤ 18) :
    ∀ v ∈ initialCentre Q, v ≤ 18 := by
  rw [← smallCentre_zero]
  exact smallCentre_bounded 0 (by decide) Q hQ

theorem caps_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240) :
    edgeB width t (capRow rows t) (capRow rows (t + 1)) = true := by
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hc
  have he := List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)
  simpa only [capRow, Nat.mod_eq_of_lt ht] using he

/-- Every original time, including time240, follows this exact full word. -/
theorem caps_word_trace (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (q : Nat) (hq : 1 ≤ q)
    (n : Nat) (hn : n ≤ 240) :
    wordIter n (template 0 q (initialCentre (rows.getD 0 []))) =
      assembledWord q n rows := by
  induction n with
  | zero =>
      change template 0 q (initialCentre (rows.getD 0 [])) =
        template 0 (q + 0) (smallCentre 0 (rows.getD 0 []))
      simp only [Nat.add_zero, smallCentre_zero]
  | succ n ih =>
      rw [wordIter, ih (by omega)]
      exact edge_word_step width n q (capRow rows n) (capRow rows (n + 1))
        (by omega) hq (caps_edge width rows hc n (by omega))

/-- Complete cap acceptance returns the whole raw word with gain3. -/
theorem caps_raw_return (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (q : Nat) (hq : 1 ≤ q) :
    wordIter 240 (template 0 q (initialCentre (rows.getD 0 []))) =
      template 0 (q + 3) (initialCentre (rows.getD 0 [])) := by
  have hh := caps_word_trace width rows hc q hq 240 (by decide)
  change wordIter 240 (template 0 q (initialCentre (rows.getD 0 []))) =
    template 0 (q + 3) (smallCentre 240 (rows.getD 0 [])) at hh
  simpa only [smallCentre_240] using hh

/-- Reuse raw cancellation to recover the exact243-tile core enlargement. -/
theorem caps_core_return (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) :
    coreIter 0 (initialCentre (rows.getD 0 [])) 240 =
      rp (tile 0) 243 ++ initialCentre (rows.getD 0 []) ++
        rp (tile 0).reverse 243 := by
  have hb : ∀ v ∈ rows.getD 0 [], v ≤ 18 := by
    exact edge_source_bound width 0 (capRow rows 0) (capRow rows 1)
      (caps_edge width rows hc 0 (by decide))
  exact reference_core_return 0 240 240 3 (initialCentre (rows.getD 0 []))
    (initialCentre_bounded _ hb) (phaseIter_period 0 240 (by decide))
    (by decide) (caps_raw_return width rows hc 240 (by decide))

theorem caps_lychrel (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) :
    0 < val 10 (template 0 240 (initialCentre (rows.getD 0 []))) ∧
      Lychrel 10 (val 10 (template 0 240 (initialCentre (rows.getD 0 [])))) := by
  have hb : ∀ v ∈ rows.getD 0 [], v ≤ 18 := by
    exact edge_source_bound width 0 (capRow rows 0) (capRow rows 1)
      (caps_edge width rows hc 0 (by decide))
  exact reference_return_lychrel_of_dvd 0 240 240 3 _
    (initialCentre_bounded _ hb) (by decide) (by decide) (by decide)
    (caps_raw_return width rows hc 240 (by decide))

theorem construction_implies_lychrel (h : Construction) :
    ∃ N : Nat, 0 < N ∧ Lychrel 10 N := by
  obtain ⟨width, rows, _hw, hc⟩ := h
  exact ⟨val 10 (template 0 240 (initialCentre (rows.getD 0 []))),
    caps_lychrel width rows hc⟩

#print axioms caps_word_trace
#print axioms caps_raw_return
#print axioms caps_core_return
#print axioms caps_lychrel
#print axioms construction_implies_lychrel

end W20ScalarT240.Assembly
