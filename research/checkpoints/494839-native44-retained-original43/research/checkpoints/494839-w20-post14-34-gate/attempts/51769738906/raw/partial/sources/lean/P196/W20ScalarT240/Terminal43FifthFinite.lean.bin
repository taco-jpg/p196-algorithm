import P196.W20ScalarT240.PrefixWindowCaps

/-! Fifth-cell restrictions along the SAME original43/44 chain.
SOURCE ONLY: compilation, official replay and axiom audit pending. -/
namespace W20ScalarT240.Terminal43FifthFinite
open ExceptionalPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

structure FifthEquations (a x z w y e c k t : Nat) : Prop where
  source43 : e=(y+(x+(a+1)/10)/10)%10+(y+c)%10
  source44 : t=(e+(w+z/10)/10)%10+(w+(e+k)/10)%10

theorem two_edges_fifth_equations (a x z w y e c k p t : Nat)
    (h43 : partialEdgeB 43 [11,12,a,x,y] [3,6,z,w,e] c=true)
    (h44 : partialEdgeB 44 [3,6,z,w,e] [9,7,p,t] k=true) :
    FifthEquations a x z w y e c k t := by
  have ha43 : advance 43≠1 := by decide
  have ha44 : advance 44=1 := by decide
  simp only [partialEdgeB,if_neg ha43,Bool.and_eq_true,decide_eq_true_eq] at h43
  simp only [partialEdgeB,ha44,if_pos,Bool.and_eq_true,decide_eq_true_eq] at h44
  have e43 := congrArg (fun Q : List Nat => Q.getD 4 0) h43.2
  have e44 := congrArg (fun Q : List Nat => Q.getD 3 0) h44.2.2
  exact ⟨e43.symm,e44.symm⟩

theorem five_third_ten (y e c k t : Nat)
    (hy : y≤18) (he : e≤18) (hc : c≤1) (hk : k≤1)
    (hin : (y+c)/10=0) (ht : t=2 ∨ t=6)
    (h : FifthEquations 10 5 1 11 y e c k t) :
    (t=2 ∧ ((y=0 ∧ c=0) ∨ (y=4 ∧ c=1))) ∨
    (t=6 ∧ ((y=2 ∧ c=0) ∨ (y=6 ∧ c=1))) := by
  have e43 : e=y%10+(y+c)%10 := h.source43
  have e44 : t=(e+1)%10+(11+(e+k)/10)%10 := h.source44
  have hbit : (e+k)/10=0 ∨ (e+k)/10=1 := by omega
  have cb : c=0 ∨ c=1 := by omega
  rcases ht with rfl | rfl
  · left
    refine ⟨rfl,?_⟩
    rcases hbit with hb | hb <;> rcases cb with rfl | rfl <;>
      simp [hb] at e44 <;> omega
  · right
    refine ⟨rfl,?_⟩
    rcases hbit with hb | hb <;> rcases cb with rfl | rfl <;>
      simp [hb] at e44 <;> omega

theorem ten_third_fourteen (y e c k t : Nat)
    (hy : y≤18) (he : e≤18) (hc : c≤1) (hk : k≤1)
    (hin : (y+c)/10=1) (ht : t=2 ∨ t=6)
    (h : FifthEquations 14 10 10 2 y e c k t) :
    (t=2 ∧ y=9 ∧ c=1) ∨
    (t=6 ∧ ((y=11 ∧ c=1) ∨ (y=16 ∧ c=0))) := by
  have e43 : e=(y+1)%10+(y+c)%10 := h.source43
  have e44 : t=e%10+(2+(e+k)/10)%10 := h.source44
  have hbit : (e+k)/10=0 ∨ (e+k)/10=1 := by omega
  have cb : c=0 ∨ c=1 := by omega
  rcases ht with rfl | rfl
  · left
    refine ⟨rfl,?_⟩
    rcases hbit with hb | hb <;> rcases cb with rfl | rfl <;>
      simp [hb] at e44 <;> omega
  · right
    refine ⟨rfl,?_⟩
    rcases hbit with hb | hb <;> rcases cb with rfl | rfl <;>
      simp [hb] at e44 <;> omega

theorem fifteen_third_fourteen (y e c k t : Nat)
    (hy : y≤18) (he : e≤18) (hc : c≤1) (hk : k≤1)
    (hin : (y+c)/10=0) (ht : t=2 ∨ t=6)
    (h : FifthEquations 14 15 10 11 y e c k t) :
    (t=2 ∧ (y=4 ∨ y=9) ∧ c=0) ∨
    (t=6 ∧ ((y=1 ∧ c=1) ∨ (y=6 ∧ c=0))) := by
  have e43 : e=(y+1)%10+(y+c)%10 := h.source43
  have e44 : t=(e+1)%10+(11+(e+k)/10)%10 := h.source44
  have hbit : (e+k)/10=0 ∨ (e+k)/10=1 := by omega
  have cb : c=0 ∨ c=1 := by omega
  rcases ht with rfl | rfl
  · left
    refine ⟨rfl,?_⟩
    rcases hbit with hb | hb <;> rcases cb with rfl | rfl <;>
      simp [hb] at e44 <;> omega
  · right
    refine ⟨rfl,?_⟩
    rcases hbit with hb | hb <;> rcases cb with rfl | rfl <;>
      simp [hb] at e44 <;> omega

theorem seven_third_ten (y e c k : Nat)
    (hy : y≤18) (he : e≤18) (hc : c≤1) (hk : k≤1)
    (hin : (y+c)/10=0)
    (h : FifthEquations 10 7 1 15 y e c k 12) :
    (y=3 ∧ c=0) ∨ (y=7 ∧ c=1) := by
  have e43 : e=y%10+(y+c)%10 := h.source43
  have e44 : 12=(e+1)%10+(15+(e+k)/10)%10 := h.source44
  have hbit : (e+k)/10=0 ∨ (e+k)/10=1 := by omega
  have cb : c=0 ∨ c=1 := by omega
  rcases hbit with hb | hb <;> rcases cb with rfl | rfl <;>
    simp [hb] at e44 <;> omega

theorem twelve_third_fourteen (y e c k : Nat)
    (hy : y≤18) (he : e≤18) (hc : c≤1) (hk : k≤1)
    (hin : (y+c)/10=1)
    (h : FifthEquations 14 12 10 6 y e c k 12) :
    (y=12 ∧ c=1) ∨ (y=17 ∧ c=0) := by
  have e43 : e=(y+1)%10+(y+c)%10 := h.source43
  have e44 : 12=e%10+(6+(e+k)/10)%10 := h.source44
  have hbit : (e+k)/10=0 ∨ (e+k)/10=1 := by omega
  have cb : c=0 ∨ c=1 := by omega
  rcases hbit with hb | hb <;> rcases cb with rfl | rfl <;>
    simp [hb] at e44 <;> omega

#print axioms two_edges_fifth_equations
#print axioms five_third_ten
#print axioms ten_third_fourteen
#print axioms fifteen_third_fourteen
#print axioms seven_third_ten
#print axioms twelve_third_fourteen
end W20ScalarT240.Terminal43FifthFinite
