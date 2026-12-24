import P196.Boundaries.UniformCaps.UniformCapGluing.RightSpatialFifthCoherence
import P196.Boundaries.UniformCaps.UniformCapGluing.RightInteriorPairCoherence

/-! Three consecutive zero shifted coefficients preserve a four-cell
uniform source block. Every carry belongs to the same physical word. -/
namespace N76RightZeroTripleCoherence
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76RightInteriorCoherence N76RightSpatialFifthCoherence
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The exceptional pair (9,10,9) cannot extend to three consecutive
zero shifted outputs. The all-nine case retains both actual outer carries. -/
theorem high_zero_triple_arithmetic (a b c d l h : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18)
    (hl : l≤1) (hh : h≤1)
    (e0 : (b+(a+l)/10)%10+(a+(b+(c+(d+h)/10)/10)/10)%10=0)
    (e1 : (c+(b+(a+l)/10)/10)%10+(b+(c+(d+h)/10)/10)%10=0)
    (e2 : (d+(c+(b+(a+l)/10)/10)/10)%10+(c+(d+h)/10)%10=0) :
    (a=0 ∧ b=0 ∧ c=0 ∧ d=0) ∨
    (a=9 ∧ b=9 ∧ c=9 ∧ d=9 ∧ l=1 ∧ h=1) := by
  have hl1 : (a+l)/10≤1 := by omega
  have hl2 : (b+(a+l)/10)/10≤1 := by omega
  have hh2 : (d+h)/10≤1 := by omega
  have hh1 : (c+(d+h)/10)/10≤1 := by omega
  have p0 := high_zero_pair_arithmetic a b l ((c+(d+h)/10)/10)
    ha hb hl hh1 e0
  have p1 := high_zero_pair_arithmetic b c ((a+l)/10) ((d+h)/10)
    hb hc hl1 hh2 e1
  have p2 := high_zero_pair_arithmetic c d ((b+(a+l)/10)/10) h
    hc hd hl2 hh e2
  unfold HighZeroPair at p0 p1 p2
  rcases p0 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases p1 with ⟨h1,rfl⟩ | ⟨h1,rfl⟩ | ⟨h1,rfl⟩ | ⟨h1,rfl⟩ <;>
    rcases p2 with ⟨h2,rfl⟩ | ⟨h2,rfl⟩ | ⟨h2,rfl⟩ | ⟨h2,rfl⟩ <;>
    omega

/-- Three actual consecutive zero output cells of a high-stationary
edge force four actual source cells to be all zero or all nine.
The all-nine alternative also forces both external normalization carries. -/
theorem physical_high_stationary_zero_triple
    (f : CapFrame) (P T Z : List Nat) (a b c d c0 pad v : Nat)
    (hc0 : c0≤1) (hhi : f.highIn≤1)
    (hH : f.highLeft0.length=1) (hM : f.targetLeft.length=0)
    (hZ : P.length+3<Z.length)
    (z1 : coeff Z (P.length+1)=0)
    (z2 : coeff Z (P.length+2)=0)
    (z3 : coeff Z (P.length+3)=0)
    (hcap : Accept (rightFrame f c0 pad v) (P++a::b::c::d::T) Z) :
    (a=0 ∧ b=0 ∧ c=0 ∧ d=0) ∨
    (a=9 ∧ b=9 ∧ c=9 ∧ d=9 ∧
      exitCarry P c0=1 ∧ exitCarry T.reverse f.highIn=1) := by
  have hP : bounded P := fun x hx => hcap.1 x (List.mem_append_left _ hx)
  have hT : bounded T.reverse := by
    intro x hx
    exact hcap.1 x (List.mem_append_right P
      (List.mem_cons_of_mem a (List.mem_cons_of_mem b
        (List.mem_cons_of_mem c (List.mem_cons_of_mem d (List.mem_reverse.mp hx))))))
  have ha : a≤18 := hcap.1 a (by simp)
  have hb : b≤18 := hcap.1 b (by simp)
  have hc : c≤18 := hcap.1 c (by simp)
  have hd : d≤18 := hcap.1 d (by simp)
  have hl := exit_bound P c0 hc0 hP
  have hh := exit_bound T.reverse f.highIn hhi hT
  have e0 := accepted_shifted_coefficient f P (c::d::T) Z a b c0 pad v 0
    (P.length+1) hH hM (by omega) (by omega) hcap
  have e1 := accepted_shifted_coefficient f (P++[a]) (d::T) Z b c c0 pad v 0
    (P.length+2) hH hM
    (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
    (by omega)
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hcap)
  have e2 := accepted_shifted_coefficient f (P++[a,b]) T Z c d c0 pad v 0
    (P.length+3) hH hM
    (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
    hZ
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hcap)
  simp only [z1,z2,z3,high_cons,exit_append,exitCarry] at e0 e1 e2
  exact high_zero_triple_arithmetic a b c d (exitCarry P c0)
    (exitCarry T.reverse f.highIn) ha hb hc hd hl hh e0 e1 e2

#print axioms high_zero_triple_arithmetic
#print axioms physical_high_stationary_zero_triple
end N76RightZeroTripleCoherence
