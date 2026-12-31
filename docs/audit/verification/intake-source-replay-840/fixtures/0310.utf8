import P196.Agent104P620Witness.PrefixInverse

/-!
Scalar constraints for the retained H9 root-one join.
These implications concern only supplied coefficients and carry equations.
No actual orbit, whole-word existence or original first-hit conclusion is asserted.
-/
namespace Actual196C2BOneHNineRetainedOneTenthScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem forward_tenth_finite :
    ∀ (r : Fin 19) (rb hb ub qb : Fin 2),
      let h := SevenColumn.lowDigit r.val 0 +
        SevenColumn.lowDigit 1 (SevenColumn.carry r.val rb.val)
      let u := SevenColumn.lowDigit h 0 +
        SevenColumn.lowDigit 3 (SevenColumn.carry h hb.val)
      let q := SevenColumn.lowDigit u 0 + SevenColumn.lowDigit u ub.val
      SevenColumn.carry u ub.val=1 →
      SevenColumn.carry q qb.val=1 →
      r.val=5 ∨ r.val=14 := by
  decide +kernel

theorem forward_tenth_cases (r h u q rb hb ub qb : Nat)
    (hr : r<19) (hrb : rb<2) (hhb : hb<2) (hub : ub<2) (hqb : qb<2)
    (hh : h=SevenColumn.lowDigit r 0+
      SevenColumn.lowDigit 1 (SevenColumn.carry r rb))
    (hu : u=SevenColumn.lowDigit h 0+
      SevenColumn.lowDigit 3 (SevenColumn.carry h hb))
    (hq : q=SevenColumn.lowDigit u 0+SevenColumn.lowDigit u ub)
    (hur : SevenColumn.carry u ub=1)
    (hqr : SevenColumn.carry q qb=1) :
    r=5 ∨ r=14 := by
  subst h
  subst u
  subst q
  exact forward_tenth_finite ⟨r,hr⟩ ⟨rb,hrb⟩ ⟨hb,hhb⟩ ⟨ub,hub⟩ ⟨qb,hqb⟩
    hur hqr

private theorem earlier_tenth_finite :
    ∀ (d : Fin 19) (nc nb ne : Fin 2),
      let c := d.val%10
      let b := SevenColumn.lowDigit c 1+SevenColumn.lowDigit c nc.val
      let e := SevenColumn.lowDigit b 0+SevenColumn.lowDigit b nb.val
      let r := SevenColumn.lowDigit e 1+SevenColumn.lowDigit e ne.val
      (d.val=9 ∨ 14≤d.val) →
      SevenColumn.carry c nc.val=0 →
      SevenColumn.carry b nb.val=1 →
      SevenColumn.carry e ne.val=0 →
      (r=5 ∨ r=14) →
      (d.val=15 ∨ d.val=16) ∧ (c=5 ∨ c=6) ∧ nc.val=0 ∧ nb.val=0 := by
  decide +kernel

theorem earlier_tenth_cases (d c b e r nc nb ne : Nat)
    (hd : d<19) (hnc : nc<2) (hnb : nb<2) (hne : ne<2)
    (hcase : d=9 ∨ 14≤d)
    (hc : c=d%10)
    (hb : b=SevenColumn.lowDigit c 1+SevenColumn.lowDigit c nc)
    (he : e=SevenColumn.lowDigit b 0+SevenColumn.lowDigit b nb)
    (hr : r=SevenColumn.lowDigit e 1+SevenColumn.lowDigit e ne)
    (hcr : SevenColumn.carry c nc=0)
    (hbr : SevenColumn.carry b nb=1)
    (her : SevenColumn.carry e ne=0)
    (hroot : r=5 ∨ r=14) :
    (d=15 ∨ d=16) ∧ (c=5 ∨ c=6) ∧ nc=0 ∧ nb=0 := by
  subst c
  subst b
  subst e
  subst r
  exact earlier_tenth_finite ⟨d,hd⟩ ⟨nc,hnc⟩ ⟨nb,hnb⟩ ⟨ne,hne⟩
    hcase hcr hbr her hroot

theorem nongrowing_zero_ports_upper (x y b c : Nat)
    (hx : SevenColumn.carry x b=0)
    (hy : SevenColumn.carry y c=0)
    (he : y=SevenColumn.lowDigit x 0+SevenColumn.lowDigit x b) :
    x≤4 := by
  unfold SevenColumn.carry at hx hy
  have hxb : x+b<10 := by omega
  have hxsmall : x<10 := by omega
  have hysmall : y≤9 := by omega
  change y=x%10+(x+b)%10 at he
  rw [Nat.mod_eq_of_lt hxsmall,Nat.mod_eq_of_lt hxb] at he
  omega

theorem fifteen_sixteen_delay_lower (d b : Nat)
    (hd : d=15 ∨ d=16) (hb : b<2) :
    5≤SevenColumn.lowDigit d b := by
  have hbit : b=0 ∨ b=1 := by omega
  rcases hd with rfl | rfl <;> rcases hbit with rfl | rfl
  all_goals decide

#print axioms forward_tenth_cases
#print axioms earlier_tenth_cases
#print axioms nongrowing_zero_ports_upper
#print axioms fifteen_sixteen_delay_lower

end Actual196C2BOneHNineRetainedOneTenthScalar
