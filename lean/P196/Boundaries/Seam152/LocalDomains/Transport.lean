import P196.Boundaries.Seam152.LocalDomains.Coefficients
import P196.Boundaries.Seam152.CycleLift.Lift

/-! The two actual nonclosing windows of a genuine152-phase seam.
Only source phases20..34 and96..110 are used. Q76 is independent of Q0. -/
namespace N152LocalDomains

open Agent120.Neutral MovingWall N76AssemblyMod11 N76CycleLift N152Audit

set_option Elab.async false

def TwoWindowWidth (Q : Nat → List Nat) : Prop :=
  WindowWidth Q ∧ WindowWidth (fun t => Q (t + 76))

def TwoWindowAccepted (Q : Nat → List Nat) : Prop :=
  ∀ t, 20 ≤ t ∧ t ≤ 34 →
    mwedgeOK 10 (edge152 Q t) = true ∧
    mwedgeOK 10 (edge152 Q (t + 76)) = true

theorem actual_windows_to_local (Q : Nat → List Nat)
    (hE : TwoWindowAccepted Q) :
    WindowAccepted Q ∧ WindowAccepted (fun t => Q (t + 76)) := by
  constructor
  · intro t ht
    have h0 : t < 76 := by omega
    have h1 : t + 1 < 76 := by omega
    have ha : t < 152 := by omega
    have hb : t + 1 < 152 := by omega
    simpa only [edge, edge152, Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using (hE t ht).1
  · intro t ht
    have h0 : t < 76 := by omega
    have h1 : t + 1 < 76 := by omega
    have ha : t + 76 < 152 := by omega
    have hb : t + 76 + 1 < 152 := by omega
    have he : mwedgeOK 10
        (localEdge (t + 76) (Q (t + 76)) (Q (t + 76 + 1))) = true := by
      simpa only [edge152, localEdge, Nat.mod_eq_of_lt ha,
        Nat.mod_eq_of_lt hb] using (hE t ht).2
    have hbound : ∀ v ∈ Q (t + 76), v ≤ 18 := by
      intro v hv
      have hJ := (mwedgeOK_sound he).1.boundJ
      apply hJ v
      change v ∈ junction (pieces (t + 76)) (Q (t + 76))
      simp only [junction, List.mem_append]
      exact Or.inl (Or.inr hv)
    have hl := (localEdge_shift76_variable t (by omega)
      (Q (t + 76)) (Q (t + 76 + 1)) hbound).mp he
    have hh : t + 76 + 1 = t + 1 + 76 := by omega
    simpa only [edge, localEdge, Nat.mod_eq_of_lt h0,
      Nat.mod_eq_of_lt h1, hh] using hl

theorem actual_windows_original_facts (Q : Nat → List Nat)
    (hQ : TwoWindowWidth Q) (hE : TwoWindowAccepted Q) :
    N76NarrowedWitness.OriginalFacts (N76PhysicalBridge.fullVal Q) ∧
    N76NarrowedWitness.OriginalFacts
      (N76PhysicalBridge.fullVal (fun t => Q (t + 76))) := by
  have hh := actual_windows_to_local Q hE
  exact ⟨window_original_facts Q hQ.1 hh.1,
    window_original_facts (fun t => Q (t + 76)) hQ.2 hh.2⟩

theorem actual_windows_coefficient_domains (Q : Nat → List Nat)
    (hQ : TwoWindowWidth Q) (hE : TwoWindowAccepted Q) :
    ∀ t i allowed, (t, i, allowed) ∈ coefficientDomains →
      (Q t).getD i 0 ∈ allowed ∧ (Q (t + 76)).getD i 0 ∈ allowed := by
  have hh := actual_windows_to_local Q hE
  intro t i allowed hm
  exact ⟨window_coefficient_domains Q hQ.1 hh.1 t i allowed hm,
    window_coefficient_domains (fun s => Q (s + 76)) hQ.2 hh.2 t i allowed hm⟩

theorem actual_windows_coefficient_bounds (Q : Nat → List Nat)
    (hQ : TwoWindowWidth Q) (hE : TwoWindowAccepted Q) :
    ∀ t i lo hi, (t, i, lo, hi) ∈ coefficientBounds →
      (lo ≤ (Q t).getD i 0 ∧ (Q t).getD i 0 ≤ hi) ∧
      (lo ≤ (Q (t + 76)).getD i 0 ∧ (Q (t + 76)).getD i 0 ≤ hi) := by
  have hh := actual_windows_to_local Q hE
  intro t i lo hi hm
  exact ⟨window_coefficient_bounds Q hQ.1 hh.1 t i lo hi hm,
    window_coefficient_bounds (fun s => Q (s + 76)) hQ.2 hh.2 t i lo hi hm⟩

private theorem first152_windows (Q : Nat → List Nat)
    (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true) :
    TwoWindowWidth Q ∧ TwoWindowAccepted Q := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t ht
    exact hQ t (by omega)
  · intro t ht
    exact hQ (t + 76) (by omega)
  · intro t ht
    exact ⟨hE t (by omega), hE (t + 76) (by omega)⟩

/-- Thirty-two direct necessary seam domains. No solver or carry assignment. -/
theorem first152_coefficient_domains (Q : Nat → List Nat)
    (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true) :
    ∀ t i allowed, (t, i, allowed) ∈ coefficientDomains →
      (Q t).getD i 0 ∈ allowed ∧ (Q (t + 76)).getD i 0 ∈ allowed := by
  have h := first152_windows Q hQ hE
  exact actual_windows_coefficient_domains Q h.1 h.2

/-- The literal lower/upper bounds are a direct interface for this fixed input. -/
theorem first152_coefficient_bounds (Q : Nat → List Nat)
    (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true) :
    ∀ t i lo hi, (t, i, lo, hi) ∈ coefficientBounds →
      (lo ≤ (Q t).getD i 0 ∧ (Q t).getD i 0 ≤ hi) ∧
      (lo ≤ (Q (t + 76)).getD i 0 ∧ (Q (t + 76)).getD i 0 ≤ hi) := by
  have h := first152_windows Q hQ hE
  exact actual_windows_coefficient_bounds Q h.1 h.2

end N152LocalDomains

#print axioms N152LocalDomains.actual_windows_to_local
#print axioms N152LocalDomains.actual_windows_original_facts
#print axioms N152LocalDomains.actual_windows_coefficient_domains
#print axioms N152LocalDomains.actual_windows_coefficient_bounds
#print axioms N152LocalDomains.first152_coefficient_domains
#print axioms N152LocalDomains.first152_coefficient_bounds
