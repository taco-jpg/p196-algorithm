import Std

/-!
A scalar consequence of the SAME later U -> T map, coupled to the
seventh and eighth columns of K -> J -> I -> Q -> W -> V -> U.
This is a local arithmetic lemma only. No orbit entrance or membership
is asserted. All reverse-port equations remain explicit.
-/
namespace Actual196SourceNineE8LaterEighthScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem later_eighth_eight_impossible
    (i6 q6 w6 v6 u6 t6 j7 i7 : Nat)
    (nj ni nq nw nv nu nt zk zj zi : Nat)
    (hnq : nq < 2) (hnw : nw < 2)
    (hnv : nv < 2) (hnu : nu < 2)
    (hzk : zk < 2) (hzj : zj < 2) (hzi : zi < 2)
    (hJ7 : j7 = 9+(8+zk)%10)
    (hJreverse : (j7+zj)/10 = nj)
    (hI7 : i7 = (j7+1)%10+(j7+zj)%10)
    (hIreverse : (i7+zi)/10 = ni)
    (hI6 : i6 = 1+nj)
    (hQ6 : q6 = 2*i6+ni)
    (hW6 : w6 = (q6+1)%10+3+(q6+nq)/10)
    (hV6 : v6 = w6%10+8+(w6+nw)/10)
    (hU6 : u6 = (v6+1)%10+(v6+nv)%10)
    (hT6 : t6 = u6%10+(u6+nu)%10)
    (hTreverse : (t6+nt)/10 = 0) :
    False := by
  have hJrange : 17 ≤ j7 ∧ j7 ≤ 18 := by omega
  have hnj : nj = 1 := by omega
  have hIrange : 15 ≤ i7 ∧ i7 ≤ 18 := by omega
  have hni : ni = 1 := by omega
  have hi6 : i6 = 2 := by omega
  have hq6 : q6 = 5 := by omega
  have hqcarry : (q6+nq)/10 = 0 := by omega
  have hw6 : w6 = 9 := by omega
  have hwcarry : (w6+nw)/10 ≤ 1 := by omega
  have hVrange : 17 ≤ v6 ∧ v6 ≤ 18 := by omega
  have hUrange : 15 ≤ u6 ∧ u6 ≤ 18 := by
    rcases (show v6=17 ∨ v6=18 by omega) with hV | hV <;>
      rcases (show nv=0 ∨ nv=1 by omega) with hN | hN <;>
      rw [hU6,hV,hN] <;>
      decide +kernel
  have hTlarge : 10 ≤ t6 := by omega
  omega

#print axioms later_eighth_eight_impossible

end Actual196SourceNineE8LaterEighthScalar
