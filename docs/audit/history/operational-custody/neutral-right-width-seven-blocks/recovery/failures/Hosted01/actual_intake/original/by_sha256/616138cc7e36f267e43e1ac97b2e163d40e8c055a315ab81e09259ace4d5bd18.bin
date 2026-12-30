import Std

/-! The shared scalar reset requested by e8 and d13 in issue481 comments
8023117045 and 8023139169. This isolates the temporal argument already used
by SpatialFourLeftCharge, without any physical frame, cap-width or word-period
premise. The exact final cyclic edge is included for every positive even P.
The established parity Data/Main sources remain unchanged. -/
namespace EvenPeriodAffineReset

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private def predecessor (P t : Nat) : Nat := if t=0 then P-1 else t-1

private theorem predecessor_spec (P t : Nat) (hP : 0<P) (he : P%2=0)
    (ht : t<P) :
    predecessor P t<P ∧ (predecessor P t+1)%P=t ∧
      predecessor P t%2+t%2=1 := by
  by_cases hz : t=0
  · subst t
    have hs : P-1+1=P := by omega
    have hp : predecessor P 0=P-1 := rfl
    rw [hp]
    simp only [Nat.zero_mod,Nat.add_zero]
    exact ⟨by omega,by rw [hs,Nat.mod_self],by omega⟩
  · have hs : t-1+1=t := by omega
    simp only [predecessor,if_neg hz]
    exact ⟨by omega,by rw [hs,Nat.mod_eq_of_lt ht],by omega⟩

/-- Any cyclic scalar sequence satisfying the same affine recurrence as rho
equals rho modulo11 when every even source phase resets the next value.
No condition is imposed on the odd-phase slopes. The recurrence for rho
itself supplies canonical residues; no separate range hypothesis is needed. -/
theorem scalar_reset (P : Nat) (hP : 0<P) (he : P%2=0)
    (alpha delta rho x : Nat → Int)
    (zero_even : ∀ t, t<P → t%2=0 → alpha t=0)
    (rho_edge : ∀ t, t<P → rho ((t+1)%P)=
      (alpha t*rho t+delta t)%11)
    (x_edge : ∀ t, t<P → x ((t+1)%P)%11=
      (alpha t*(x t%11)+delta t)%11) :
    ∀ t, t<P → x t%11=rho t := by
  have even_target (t : Nat) (ht : t<P) (hz : t%2=0) :
      x ((t+1)%P)%11=rho ((t+1)%P) := by
    have hx := x_edge t ht
    have hr := rho_edge t ht
    rw [zero_even t ht hz] at hx hr
    simp only [Int.zero_mul,Int.zero_add] at hx hr
    exact hx.trans hr.symm
  have odd_row (t : Nat) (ht : t<P) (ho : t%2=1) :
      x t%11=rho t := by
    obtain ⟨hp,hn,hpar⟩ := predecessor_spec P t hP he ht
    have hc := even_target (predecessor P t) hp (by omega)
    simpa only [hn] using hc
  intro t ht
  by_cases ho : t%2=1
  · exact odd_row t ht ho
  · obtain ⟨hp,hn,hpar⟩ := predecessor_spec P t hP he ht
    have hodd : predecessor P t%2=1 := by omega
    have hx := x_edge (predecessor P t) hp
    rw [hn,odd_row (predecessor P t) hp hodd] at hx
    have hr := rho_edge (predecessor P t) hp
    rw [hn] at hr
    exact hx.trans hr.symm

#print axioms scalar_reset
end EvenPeriodAffineReset
