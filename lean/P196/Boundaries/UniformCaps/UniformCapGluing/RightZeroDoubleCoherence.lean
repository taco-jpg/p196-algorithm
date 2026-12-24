import P196.Boundaries.UniformCaps.UniformCapGluing.RightSpatialFifthCoherence
import P196.Boundaries.UniformCaps.UniformCapGluing.RightInteriorPairCoherence

/-! Exact local arithmetic behind two consecutive zero shifted outputs.
The unique nonuniform source triple retains both actual outer carries. -/
namespace N76RightZeroDoubleCoherence
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76RightInteriorCoherence N76RightSpatialFifthCoherence
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Complete scalar classification, including the exact outer carry
requirements for both nonzero alternatives. -/
theorem high_zero_double_arithmetic (a b c l h : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hl : l≤1) (hh : h≤1) :
    ((b+(a+l)/10)%10+(a+(b+(c+h)/10)/10)%10=0 ∧
      (c+(b+(a+l)/10)/10)%10+(b+(c+h)/10)%10=0) ↔
    ((a=0 ∧ b=0 ∧ c=0) ∨
      (a=9 ∧ b=9 ∧ c=9 ∧ l=1 ∧ h=1) ∨
      (a=9 ∧ b=10 ∧ c=9 ∧ l=0 ∧ h=0)) := by
  constructor
  · rintro ⟨e0,e1⟩
    have hl1 : (a+l)/10≤1 := by omega
    have hh1 : (c+h)/10≤1 := by omega
    have p0 := high_zero_pair_arithmetic a b l ((c+h)/10) ha hb hl hh1 e0
    have p1 := high_zero_pair_arithmetic b c ((a+l)/10) h hb hc hl1 hh e1
    have lc : l=0 ∨ l=1 := by omega
    have hcarr : h=0 ∨ h=1 := by omega
    unfold HighZeroPair at p0 p1
    rcases p0 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases p1 with ⟨h1,rfl⟩ | ⟨h1,rfl⟩ | ⟨h1,rfl⟩ | ⟨h1,rfl⟩ <;>
      rcases lc with rfl | rfl <;>
      rcases hcarr with rfl | rfl <;>
      omega
  · intro alternatives
    rcases alternatives with hzero | hnine | hexception
    · rcases hzero with ⟨rfl,rfl,rfl⟩
      have lc : l=0 ∨ l=1 := by omega
      have hcarr : h=0 ∨ h=1 := by omega
      rcases lc with rfl | rfl <;> rcases hcarr with rfl | rfl <;> decide
    · rcases hnine with ⟨rfl,rfl,rfl,rfl,rfl⟩
      decide
    · rcases hexception with ⟨rfl,rfl,rfl,rfl,rfl⟩
      decide

/-- Two genuine consecutive zero target cells on a high-stationary
edge permit exactly three source triples as necessary local alternatives. -/
theorem physical_high_stationary_zero_double
    (f : CapFrame) (P T Z : List Nat) (a b c c0 pad v : Nat)
    (hc0 : c0≤1) (hhi : f.highIn≤1)
    (hH : f.highLeft0.length=1) (hM : f.targetLeft.length=0)
    (hZ : P.length+2<Z.length)
    (z1 : coeff Z (P.length+1)=0)
    (z2 : coeff Z (P.length+2)=0)
    (hcap : Accept (rightFrame f c0 pad v) (P++a::b::c::T) Z) :
    (a=0 ∧ b=0 ∧ c=0) ∨
    (a=9 ∧ b=9 ∧ c=9 ∧ exitCarry P c0=1 ∧ exitCarry T.reverse f.highIn=1) ∨
    (a=9 ∧ b=10 ∧ c=9 ∧ exitCarry P c0=0 ∧ exitCarry T.reverse f.highIn=0) := by
  have hP : bounded P := fun x hx => hcap.1 x (List.mem_append_left _ hx)
  have hT : bounded T.reverse := by
    intro x hx
    exact hcap.1 x (List.mem_append_right P
      (List.mem_cons_of_mem a (List.mem_cons_of_mem b
        (List.mem_cons_of_mem c (List.mem_reverse.mp hx)))))
  have ha : a≤18 := hcap.1 a (by simp)
  have hb : b≤18 := hcap.1 b (by simp)
  have hc : c≤18 := hcap.1 c (by simp)
  have hl := exit_bound P c0 hc0 hP
  have hh := exit_bound T.reverse f.highIn hhi hT
  have e0 := accepted_shifted_coefficient f P (c::T) Z a b c0 pad v 0
    (P.length+1) hH hM (by omega) (by omega) hcap
  have e1 := accepted_shifted_coefficient f (P++[a]) T Z b c c0 pad v 0
    (P.length+2) hH hM
    (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) hZ
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hcap)
  simp only [z1,z2,high_cons,exit_append,exitCarry] at e0 e1
  exact (high_zero_double_arithmetic a b c (exitCarry P c0)
    (exitCarry T.reverse f.highIn) ha hb hc hl hh).mp ⟨e0,e1⟩

#print axioms high_zero_double_arithmetic
#print axioms physical_high_stationary_zero_double
end N76RightZeroDoubleCoherence
