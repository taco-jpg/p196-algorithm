import P196.RegularInvariantLanguages.RegularFamilies.SecondStage

/-! Every power-of-two base: exact ordinary phase positions, growing
returns, and palindrome avoidance at every ordinary addition. -/

namespace PaperRegularFamily

open Agent120.Neutral

theorem P_power_orbit (b r j : Nat) (hj : 2^j<b) :
    orbit b (val b (P b 1 r)) j=val b (P b (2^j) r) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj0 : 0<2^j := Nat.pow_pos (by decide)
    have he : 2^(j+1)=2*(2^j) := by rw [Nat.pow_succ,Nat.mul_comm]
    rw [he] at hj
    rw [orbit_succ,ih (by omega),ordinary_P_low b (2^j) r (by omega) hj,he]

theorem Q_power_orbit (b r j : Nat) (hj : 2^j<b) :
    orbit b (val b (Q b 1 r)) j=val b (Q b (2^j) r) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj0 : 0<2^j := Nat.pow_pos (by decide)
    have he : 2^(j+1)=2*(2^j) := by rw [Nat.pow_succ,Nat.mul_comm]
    rw [he] at hj
    rw [orbit_succ,ih (by omega),ordinary_Q_low b (2^j) r (by omega) hj,he]

theorem first_phase (b r j : Nat) (hb : 2≤b) (hj : 2^j<b) :
    orbit b (val b (W b (r+2))) (j+1)=val b (P b (2^j) r) := by
  rw [show j+1=1+j by omega,orbit_add]
  change orbit b (step b (val b (W b (r+2)))) j=val b (P b (2^j) r)
  rw [ordinary_W b r hb,P_power_orbit b r j hj]

theorem second_phase (b r j : Nat) (hb : 2≤b) (hj : 2^j<b) :
    orbit b (val b (Wt b (r+1))) (j+1)=val b (Q b (2^j) r) := by
  rw [show j+1=1+j by omega,orbit_add]
  change orbit b (step b (val b (Wt b (r+1)))) j=val b (Q b (2^j) r)
  rw [ordinary_Wt b r hb,Q_power_orbit b r j hj]

theorem power_two_base (ell : Nat) (hell : 1≤ell) : 2≤2^ell := by
  have hp := Nat.pow_le_pow_right (by decide : 0<2) hell
  simpa using hp

theorem first_reset (ell r : Nat) (hell : 1≤ell) :
    orbit (2^ell) (val (2^ell) (W (2^ell) (r+2))) (ell+1)=
      val (2^ell) (Wt (2^ell) (r+2)) := by
  have hb := power_two_base ell hell
  have hj : 2^(ell-1)<2^ell := Nat.pow_lt_pow_of_lt (by decide) (by omega)
  have he : 2*(2^(ell-1))=2^ell := by
    rw [Nat.mul_comm,← Nat.pow_succ]
    congr 1
    omega
  have hphase := first_phase _ r _ hb hj
  rw [show ell-1+1=ell by omega] at hphase
  rw [orbit_succ,hphase]
  exact ordinary_P_reset _ _ r (Nat.pow_pos (by decide)) he

theorem second_reset (ell r : Nat) (hell : 1≤ell) :
    orbit (2^ell) (val (2^ell) (Wt (2^ell) (r+1))) (ell+1)=
      val (2^ell) (W (2^ell) (r+2)) := by
  have hb := power_two_base ell hell
  have hj : 2^(ell-1)<2^ell := Nat.pow_lt_pow_of_lt (by decide) (by omega)
  have he : 2*(2^(ell-1))=2^ell := by
    rw [Nat.mul_comm,← Nat.pow_succ]
    congr 1
    omega
  have hphase := second_phase _ r _ hb hj
  rw [show ell-1+1=ell by omega] at hphase
  rw [orbit_succ,hphase]
  exact ordinary_Q_reset _ _ r (Nat.pow_pos (by decide)) he

theorem first_stage_nonpal (ell r t : Nat) (hell : 1≤ell) (ht : t<ell+1) :
    ¬ IsPal (2^ell) (orbit (2^ell) (val (2^ell) (W (2^ell) (r+2))) t) := by
  have hb := power_two_base ell hell
  cases t with
  | zero => exact W_nonpal _ _ hb (by omega)
  | succ j =>
    have hj : 2^j<2^ell := Nat.pow_lt_pow_of_lt (by decide) (by omega)
    rw [first_phase _ r j hb hj]
    exact P_nonpal _ _ r (Nat.pow_pos (by decide)) hj

theorem second_stage_nonpal (ell r t : Nat) (hell : 1≤ell) (ht : t<ell+1) :
    ¬ IsPal (2^ell) (orbit (2^ell) (val (2^ell) (Wt (2^ell) (r+1))) t) := by
  have hb := power_two_base ell hell
  cases t with
  | zero => exact Wt_nonpal _ _ hb
  | succ j =>
    have hj : 2^j<2^ell := Nat.pow_lt_pow_of_lt (by decide) (by omega)
    rw [second_phase _ r j hb hj]
    exact Q_nonpal _ _ r (Nat.pow_pos (by decide)) hj

theorem cycle_return (ell r : Nat) (hell : 1≤ell) :
    orbit (2^ell) (val (2^ell) (W (2^ell) (r+2))) (2*ell+2)=
      val (2^ell) (W (2^ell) (r+3)) := by
  rw [show 2*ell+2=(ell+1)+(ell+1) by omega,orbit_add,first_reset ell r hell]
  exact second_reset ell (r+1) hell

theorem cycle_prefix_nonpal (ell r t : Nat) (hell : 1≤ell) (ht : t<2*ell+2) :
    ¬ IsPal (2^ell) (orbit (2^ell) (val (2^ell) (W (2^ell) (r+2))) t) := by
  by_cases hfirst : t<ell+1
  · exact first_stage_nonpal ell r t hell hfirst
  · have hs := second_stage_nonpal ell (r+1) (t-(ell+1)) hell (by omega)
    have ho := orbit_add (2^ell) (val (2^ell) (W (2^ell) (r+2))) (ell+1) (t-(ell+1))
    rw [first_reset ell r hell,show ell+1+(t-(ell+1))=t by omega] at ho
    rw [ho]
    exact hs

theorem cycle_rounds (ell r j : Nat) (hell : 1≤ell) :
    orbit (2^ell) (val (2^ell) (W (2^ell) (r+2))) (j*(2*ell+2))=
      val (2^ell) (W (2^ell) (r+j+2)) := by
  induction j with
  | zero => simp [orbit]
  | succ j ih =>
    rw [Nat.succ_mul,orbit_add,ih,cycle_return ell (r+j) hell]
    rfl

theorem all_times_nonpal (ell r : Nat) (hell : 1≤ell) :
    Lychrel (2^ell) (val (2^ell) (W (2^ell) (r+2))) := by
  intro t
  let p := 2*ell+2
  have hp : 0<p := by dsimp [p]; omega
  have ht : (t/p)*p+t%p=t := by simpa [Nat.mul_comm] using Nat.div_add_mod t p
  have hr : t%p<2*ell+2 := Nat.mod_lt _ hp
  have hs := cycle_prefix_nonpal ell (r+t/p) (t%p) hell hr
  have ho := orbit_add (2^ell) (val (2^ell) (W (2^ell) (r+2))) ((t/p)*p) (t%p)
  rw [ht,cycle_rounds ell r (t/p) hell] at ho
  rw [ho]
  exact hs

/-- The exact source statement for every power-of-two base and k>=2. -/
theorem power_two_return (ell k : Nat) (hell : 1≤ell) (hk : 2≤k) :
    orbit (2^ell) (val (2^ell) (W (2^ell) k)) (2*ell+2)=
      val (2^ell) (W (2^ell) (k+1)) := by
  have hh := cycle_return ell (k-2) hell
  simpa only [show k-2+2=k by omega,show k-2+3=k+1 by omega] using hh

theorem power_two_lychrel (ell k : Nat) (hell : 1≤ell) (hk : 2≤k) :
    Lychrel (2^ell) (val (2^ell) (W (2^ell) k)) := by
  have hh := all_times_nonpal ell (k-2) hell
  simpa only [show k-2+2=k by omega] using hh

end PaperRegularFamily
