import P196.PaperRegularNoReturn.Table
import P196.PaperX07Predecessors.DecimalBridge

/-! The first sixteen actual ordinary states of the regular r304 seed are
nonpalindromic. The closed check compares adjacent already established phase
values, so it does not recompute their reverse-add trajectory. -/
namespace X07AdaptiveZeros.CoupledRegularR304
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem initial_phase_not_double : ∀ t : Fin 16,
    val 10 (phaseWord (t.val+1) 304) ≠ 2*val 10 (phaseWord t.val 304) := by
  decide +kernel

theorem regular_initial_nonpal (t : Nat) (ht : t<16) :
    ¬Lychrel196.Palindrome
      (Lychrel196.orbit (val 10 (W 10 304)) t) := by
  intro hp
  have h0 := sixteen_step_table 304 t (by decide) (by omega)
  have h1 := sixteen_step_table 304 (t+1) (by decide) (by omega)
  rw [←PaperX07Predecessors.decimal_orbit_eq] at h0 h1
  have hs : Lychrel196.orbit (val 10 (W 10 304)) (t+1)=
      2*Lychrel196.orbit (val 10 (W 10 304)) t := by
    change Lychrel196.orbit (val 10 (W 10 304)) t+
      Lychrel196.reverse10 (Lychrel196.orbit (val 10 (W 10 304)) t)=_
    change Lychrel196.reverse10 (Lychrel196.orbit (val 10 (W 10 304)) t)=_ at hp
    rw [hp]
    omega
  apply initial_phase_not_double ⟨t,ht⟩
  rw [←h0,←h1]
  exact hs

#print axioms regular_initial_nonpal
end X07AdaptiveZeros.CoupledRegularR304
