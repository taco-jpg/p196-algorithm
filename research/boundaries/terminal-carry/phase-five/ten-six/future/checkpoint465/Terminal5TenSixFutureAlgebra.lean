import P196.W20ScalarT240.Terminal5TenSixFourthAlgebra

namespace W20ScalarT240.Terminal5TenSixFuture
open Terminal5TenSixFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

/-- Only the three cuts selected by the retained future are constrained.
The phase6, phase8 and phase10 exterior cuts remain separate. -/
def Port (w a c e : Nat) : Prop :=
  (w=5 ∧ a=0 ∧ c=0 ∧ e=1) ∨
  (w=5 ∧ a=0 ∧ c=1 ∧ e=0) ∨
  (w=6 ∧ a=0 ∧ c=1 ∧ e=1)

theorem five_zero_rows (b d f : Nat)
    (hb : b≤1) (hd : d≤1) (hf : f≤1) :
    u6 5 0=10 ∧ v7 10 b=5 ∧ w8 5 0=10 ∧
    y9 10 d=9 ∧ z10 9 1=0 ∧ l11 0 f=5 := by
  have qb : (10+b)/10=1 := by omega
  have qd : (10+d)/10=1 := by omega
  have qf : f/10=0 := by omega
  exact ⟨rfl,by simp [v7,qb],rfl,by simp [y9,qd],rfl,
    by simp [l11,qf]⟩

theorem five_one_rows (b d f : Nat)
    (hb : b≤1) (hd : d≤1) (hf : f≤1) :
    u6 5 0=10 ∧ v7 10 b=5 ∧ w8 5 1=11 ∧
    y9 11 d=10 ∧ z10 10 0=1 ∧ l11 1 f=6 := by
  have qb : (10+b)/10=1 := by omega
  have qd : (11+d)/10=1 := by omega
  have qf : (1+f)/10=0 := by omega
  exact ⟨rfl,by simp [v7,qb],rfl,by simp [y9,qd],rfl,
    by simp [l11,qf]⟩

theorem six_rows (b d f : Nat)
    (hb : b≤1) (hd : d≤1) (hf : f≤1) :
    u6 6 0=12 ∧ v7 12 b=7 ∧ w8 7 1=15 ∧
    y9 15 d=14 ∧ z10 14 1=10 ∧ l11 10 f=6 := by
  have qb : (12+b)/10=1 := by omega
  have qd : (15+d)/10=1 := by omega
  have qf : (10+f)/10=1 := by omega
  exact ⟨rfl,by simp [v7,qb],rfl,by simp [y9,qd],rfl,
    by simp [l11,qf]⟩

theorem future_port (w a b c d e f : Nat)
    (hb : b≤1) (hc : c≤1) (hd : d≤1) (he : e≤1) (hf : f≤1)
    (scope : w=5 ∨ w=6)
    (selected : Selection w a b c)
    (gate9 : (y9 (w8 (v7 (u6 w a) b) c) d+e)/10=1)
    (bound11 : l11 (z10 (y9 (w8 (v7 (u6 w a) b) c) d) e) f≤6) :
    Port w a c e := by
  have a0 : a=0 := by unfold Selection at selected; omega
  rcases scope with rfl | rfl
  · have cc : c=0 ∨ c=1 := by omega
    rcases cc with h0 | h1
    · obtain ⟨u,v,t,y,_z,_l⟩ := five_zero_rows b d f hb hd hf
      have yy : y9 (w8 (v7 (u6 5 a) b) c) d=9 := by
        rw [a0,h0,u,v,t,y]
      have late := late_inverse 9 e f (by decide) he hf
        (by simpa only [yy] using gate9)
        (by simpa only [yy] using bound11)
      have e1 : e=1 := by rcases late with h | h | h <;> omega
      exact Or.inl ⟨rfl,a0,h0,e1⟩
    · obtain ⟨u,v,t,y,_z,_l⟩ := five_one_rows b d f hb hd hf
      have yy : y9 (w8 (v7 (u6 5 a) b) c) d=10 := by
        rw [a0,h1,u,v,t,y]
      have late := late_inverse 10 e f (by decide) he hf
        (by simpa only [yy] using gate9)
        (by simpa only [yy] using bound11)
      have e0 : e=0 := by rcases late with h | h | h <;> omega
      exact Or.inr (Or.inl ⟨rfl,a0,h1,e0⟩)
  · have c1 : c=1 := by unfold Selection at selected; omega
    obtain ⟨u,v,t,y,_z,_l⟩ := six_rows b d f hb hd hf
    have yy : y9 (w8 (v7 (u6 6 a) b) c) d=14 := by
      rw [a0,c1,u,v,t,y]
    have late := late_inverse 14 e f (by decide) he hf
      (by simpa only [yy] using gate9)
      (by simpa only [yy] using bound11)
    have e1 : e=1 := by rcases late with h | h | h <;> omega
    exact Or.inr (Or.inr ⟨rfl,a0,c1,e1⟩)

theorem port_values (w a c e : Nat) (h : Port w a c e) :
    a=0 ∧ (c=0 → w=5 ∧ e=1) ∧
    (w=6 → c=1 ∧ e=1) ∧ (w=5 ∧ c=1 → e=0) := by
  unfold Port at h
  omega

#print axioms five_zero_rows
#print axioms five_one_rows
#print axioms six_rows
#print axioms future_port
#print axioms port_values
end W20ScalarT240.Terminal5TenSixFuture
