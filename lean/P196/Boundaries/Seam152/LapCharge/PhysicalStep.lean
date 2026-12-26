import P196.Boundaries.Seam152.LapCharge.FrameProjection
import P196.Boundaries.Seam152.LapCharge.RawSplice
import P196.Boundaries.Seam76.DeterministicSuccessor.NextSeam

/-! The recovered splice mass theorem applied to genuine original localEdge
acceptance. All ports are actual normalization results, and all border sums
are the checked projection of the original fixed frame. -/
namespace N152LapCharge.Physical

open MovingWall N76CycleLift N76Construction

set_option Elab.async false

theorem norm_eq_actual (Q : List Nat) (c : Nat) :
    N152LapCharge.norm Q c = Agent120.Neutral.norm 10 Q c := by
  induction Q generalizing c with
  | nil => rfl
  | cons a A ih =>
    simp only [N152LapCharge.norm, Agent120.Neutral.norm, ih]

/-- No width, independently chosen exit, or scalar recurrence is assumed. -/
theorem accepted_mass_step (t : Fin 76) (Q Z : List Nat)
    (hE : mwedgeOK 10 (localEdge t.val Q Z) = true) :
    (Z.sum : Int) % 9 = (2 * (Q.sum : Int) + offset t.val) % 9 := by
  have ht : t.val < 456 := by have h := t.isLt; omega
  have hQ := ((accepted_iff_nextSeam t.val ht Q Z).mp hE).1.1
  obtain ⟨hp, hm, hs⟩ := (localEdge_iff_window_variable t.val ht Q Z hQ).mp hE
  let a : Fin 2 := ⟨(seamLow t.val Q).2, by
    have h := seamLow_exit_le t.val Q hQ; omega⟩
  let b : Fin 2 := ⟨(seamHigh t.val Q).2, by
    have h := seamHigh_exit_le t.val Q hQ; omega⟩
  have hports : portOK (row t) a b = true :=
    (actual_port_guards t a b).mpr ⟨hs, hp⟩
  obtain ⟨hin, hlo, hhi, hout⟩ := actual_port_sums t a b
  have hg := border_geometry t.val ht
  apply raw_splice_step t Q Z
    (lowHead t.val a.val) (highLeft t.val b.val) (highRight t.val a.val)
    (targetLeft t.val) (targetRight t.val) (lowInlet t.val) (highInlet t.val 0)
    a b
  · rw [norm_eq_actual]
    rfl
  · rw [norm_eq_actual]
    rfl
  · exact hports
  · exact hin
  · exact hlo
  · exact hhi
  · exact hout
  · have hgrowth := growth_bound t.val
    simp only [norm_eq_actual, Agent120.Neutral.norm_length,
      List.length_append, List.length_reverse,
      lowHead_length t.val a.val hg.inner_length,
      highLeft_length t.val b.val hg.outer_length,
      highRight_length t.val a.val hg.inner_length]
    omega
  · simp only [norm_eq_actual]
    exact hm

#print axioms norm_eq_actual
#print axioms accepted_mass_step
end N152LapCharge.Physical
