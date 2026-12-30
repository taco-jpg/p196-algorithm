import P196.BulkCarryArithmetic.ForcedOverflow.Codes

/-! Literal periodic rows and the residue/ordinary-coefficient lift. -/

namespace PaperForcedOverflow

open PaperBulkFixedPoints PaperMixedCarries PaperBulkExamples PaperAffineDynamics

def residueRow3 (x : State3) : Row := row 3 (digits3 x)
def residueRow4 (x : State4) : Row := row 4 (digits4 x)
def coefficientRow3 (x : State3) : Row := row 3 (lift3 x)
def coefficientRow4 (x : State4) : Row := row 4 (lift4 x)
def project3 (q : Row) : State3 := code3 (q 0) (q 1) (q 2)
def project4 (q : Row) : State4 := code4 (q 0) (q 1) (q 2) (q 3)

theorem digits3_code (a b c : Nat) : digits3 (code3 a b c) = [a % 9, b % 9, c % 9] := by
  obtain ⟨ha, hb, hc⟩ := code3_digits a b c
  simp only [digits3, ha, hb, hc]

theorem digits4_code (a b c d : Nat) : digits4 (code4 a b c d) = [a % 9, b % 9, c % 9, d % 9] := by
  obtain ⟨ha, hb, hc, hd⟩ := code4_digits a b c d
  simp only [digits4, ha, hb, hc, hd]

theorem residueRow3_project (q : Row) (hp : ∀ i, q (i + 3) = q i) :
    residueRow3 (project3 q) = fun i => q i % 9 := by
  funext i
  have he := periodic_index q 3 (by decide) hp i
  have hi := index_lt 3 (by decide) i
  have hc : index 3 i = 0 ∨ index 3 i = 1 ∨ index 3 i = 2 := by omega
  unfold residueRow3 project3
  rw [digits3_code]
  rcases hc with hc | hc | hc <;> rw [hc] at he <;>
    simpa [row, hc, List.getD] using
      (congrArg (fun n => n % 9) he).symm

theorem residueRow4_project (q : Row) (hp : ∀ i, q (i + 4) = q i) :
    residueRow4 (project4 q) = fun i => q i % 9 := by
  funext i
  have he := periodic_index q 4 (by decide) hp i
  have hi := index_lt 4 (by decide) i
  have hc : index 4 i = 0 ∨ index 4 i = 1 ∨ index 4 i = 2 ∨ index 4 i = 3 := by omega
  unfold residueRow4 project4
  rw [digits4_code]
  rcases hc with hc | hc | hc | hc <;> rw [hc] at he <;>
    simpa [row, hc, List.getD] using
      (congrArg (fun n => n % 9) he).symm

theorem residueRow3_period (x : State3) : ∀ i, residueRow3 x (i + 3) = residueRow3 x i := by
  intro i; exact congrArg (fun n => (digits3 x).getD n 0) (index_period 3 i)

theorem residueRow4_period (x : State4) : ∀ i, residueRow4 x (i + 4) = residueRow4 x i := by
  intro i; exact congrArg (fun n => (digits4 x).getD n 0) (index_period 4 i)

theorem coefficientRow3_period (x : State3) : ∀ i, coefficientRow3 x (i + 3) = coefficientRow3 x i := by
  intro i; exact congrArg (fun n => (lift3 x).getD n 0) (index_period 3 i)

theorem coefficientRow4_period (x : State4) : ∀ i, coefficientRow4 x (i + 4) = coefficientRow4 x i := by
  intro i; exact congrArg (fun n => (lift4 x).getD n 0) (index_period 4 i)

theorem project3_residue (x : State3) : project3 (residueRow3 x) = x := by
  change code3 (d0 x) (d1 x) (d2 x) = x
  exact code3_decode x

theorem project4_residue (x : State4) : project4 (residueRow4 x) = x := by
  change code4 (d0 x) (d1 x) (d2 x) (d3 x) = x
  exact code4_decode x

theorem project3_coefficient (x : State3) : project3 (coefficientRow3 x) = next3 x := rfl
theorem project4_coefficient (x : State4) : project4 (coefficientRow4 x) = next4 x := rfl

theorem coefficientRow3_adjacent (x : State3) :
    coefficientRow3 x = fun i => residueRow3 x i + residueRow3 x (i - 1) := by
  funext i
  have hi := index_lt 3 (by decide) i
  have hc : index 3 i = 0 ∨ index 3 i = 1 ∨ index 3 i = 2 := by omega
  rcases hc with hc | hc | hc <;>
    simp [coefficientRow3, residueRow3, row, lift3, digits3, index_prev 3 (by decide), hc]

theorem coefficientRow4_adjacent (x : State4) :
    coefficientRow4 x = fun i => residueRow4 x i + residueRow4 x (i - 1) := by
  funext i
  have hi := index_lt 4 (by decide) i
  have hc : index 4 i = 0 ∨ index 4 i = 1 ∨ index 4 i = 2 ∨ index 4 i = 3 := by omega
  rcases hc with hc | hc | hc | hc <;>
    simp [coefficientRow4, residueRow4, row, lift4, digits4, index_prev 4 (by decide), hc]

theorem forced_coefficient3 (x : State3) : forced (coefficientRow3 x) = coefficientRow3 (next3 x) := by
  have hr := residueRow3_project (coefficientRow3 x) (coefficientRow3_period x)
  rw [project3_coefficient] at hr
  rw [coefficientRow3_adjacent (next3 x), hr]
  rfl

theorem forced_coefficient4 (x : State4) : forced (coefficientRow4 x) = coefficientRow4 (next4 x) := by
  have hr := residueRow4_project (coefficientRow4 x) (coefficientRow4_period x)
  rw [project4_coefficient] at hr
  rw [coefficientRow4_adjacent (next4 x), hr]
  rfl

theorem coefficient3_project (q : Row) (hp : ∀ i, q (i + 3) = q i) :
    coefficientRow3 (project3 q) = forced q := by
  rw [coefficientRow3_adjacent, residueRow3_project q hp]
  rfl

theorem coefficient4_project (q : Row) (hp : ∀ i, q (i + 4) = q i) :
    coefficientRow4 (project4 q) = forced q := by
  rw [coefficientRow4_adjacent, residueRow4_project q hp]
  rfl

theorem project3_forced (q : Row) (hp : ∀ i, q (i + 3) = q i) :
    project3 (forced q) = next3 (project3 q) := by
  rw [← coefficient3_project q hp, project3_coefficient]

theorem project4_forced (q : Row) (hp : ∀ i, q (i + 4) = q i) :
    project4 (forced q) = next4 (project4 q) := by
  rw [← coefficient4_project q hp, project4_coefficient]

theorem residueRow3_positive (x : State3) (hx : Safe3 x) (i : Int) :
    0 < residueRow3 x i ∧ residueRow3 x i < 9 := by
  have hi := index_lt 3 (by decide) i
  have hc : index 3 i = 0 ∨ index 3 i = 1 ∨ index 3 i = 2 := by omega
  rcases hc with hc | hc | hc <;> simp [residueRow3, row, digits3, hc, d0, d1, d2] <;>
    unfold Safe3 d0 d1 d2 at hx <;> omega

theorem residueRow4_positive (x : State4) (hx : Safe4 x) (i : Int) :
    0 < residueRow4 x i ∧ residueRow4 x i < 9 := by
  have hi := index_lt 4 (by decide) i
  have hc : index 4 i = 0 ∨ index 4 i = 1 ∨ index 4 i = 2 ∨ index 4 i = 3 := by omega
  rcases hc with hc | hc | hc | hc <;> simp [residueRow4, row, digits4, hc, d0, d1, d2, d3] <;>
    unfold Safe4 d0 d1 d2 d3 at hx <;> omega

theorem coefficient3_saturated (x : State3) (hx : Safe3 x) (hn : Safe3 (next3 x)) :
    Saturated (coefficientRow3 x) := by
  intro i
  have ha := residueRow3_positive x hx i
  have hb := residueRow3_positive x hx (i - 1)
  have hc := residueRow3_positive (next3 x) hn i
  have he := congrFun (coefficientRow3_adjacent x) i
  have hr := residueRow3_project (coefficientRow3 x) (coefficientRow3_period x)
  rw [project3_coefficient] at hr
  have hm := congrFun hr i
  omega

theorem coefficient4_saturated (x : State4) (hx : Safe4 x) (hn : Safe4 (next4 x)) :
    Saturated (coefficientRow4 x) := by
  intro i
  have ha := residueRow4_positive x hx i
  have hb := residueRow4_positive x hx (i - 1)
  have hc := residueRow4_positive (next4 x) hn i
  have he := congrFun (coefficientRow4_adjacent x) i
  have hr := residueRow4_project (coefficientRow4 x) (coefficientRow4_period x)
  rw [project4_coefficient] at hr
  have hm := congrFun hr i
  omega

theorem saturated_project3 (q : Row) (hq : Saturated q) : Safe3 (project3 q) := by
  obtain ⟨h0, h1, h2⟩ := code3_digits (q 0) (q 1) (q 2)
  change d0 (project3 q) = q 0 % 9 at h0
  change d1 (project3 q) = q 1 % 9 at h1
  change d2 (project3 q) = q 2 % 9 at h2
  have a := hq 0; have b := hq 1; have c := hq 2
  unfold Safe3
  rw [h0, h1, h2]
  omega

theorem saturated_project4 (q : Row) (hq : Saturated q) : Safe4 (project4 q) := by
  obtain ⟨h0, h1, h2, h3⟩ := code4_digits (q 0) (q 1) (q 2) (q 3)
  change d0 (project4 q) = q 0 % 9 at h0
  change d1 (project4 q) = q 1 % 9 at h1
  change d2 (project4 q) = q 2 % 9 at h2
  change d3 (project4 q) = q 3 % 9 at h3
  have a := hq 0; have b := hq 1; have c := hq 2; have d := hq 3
  unfold Safe4
  rw [h0, h1, h2, h3]
  omega

theorem coefficient3_actual_step (x : State3) (hx : Safe3 x) (hn : Safe3 (next3 x)) :
    CyclicStep 3 true (coefficientRow3 x) (coefficientRow3 (next3 x))
      (lowCarry (coefficientRow3 x)) (highCarry (coefficientRow3 x)) := by
  rw [← forced_coefficient3]
  exact saturated_cyclic_step 3 (by decide) _ (coefficient3_saturated x hx hn) (coefficientRow3_period x)

theorem coefficient4_actual_step (x : State4) (hx : Safe4 x) (hn : Safe4 (next4 x)) :
    CyclicStep 4 true (coefficientRow4 x) (coefficientRow4 (next4 x))
      (lowCarry (coefficientRow4 x)) (highCarry (coefficientRow4 x)) := by
  rw [← forced_coefficient4]
  exact saturated_cyclic_step 4 (by decide) _ (coefficient4_saturated x hx hn) (coefficientRow4_period x)

#print axioms coefficient3_actual_step
#print axioms coefficient4_actual_step
#print axioms coefficient3_project
#print axioms coefficient4_project

end PaperForcedOverflow
