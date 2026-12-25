import P196.UniformCapLeftTailDynamics.RootEightPhaseSixSevenComplete

/-! The full phase6 residual bounds the actual second coefficient at
phase7. Its bound removes the physical phase8 leading16 alternative,
using the original reverse exit and the accepted non-nine inverse. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseSevenSecondUpper

/-- The high summand is at most8 for source head7 or16.
The low summand is a normalized decimal digit, at most9. -/
theorem phase6_residual_head_upper
    (A : List Nat) (a : Nat) (hA : bounded A) (ha : a=7 ∨ a=16) :
    (PhaseSixSevenComplete.phase6Residual A a).headD 0≤17 := by
  cases A with
  | nil =>
    rcases ha with rfl|rfl <;>
      simp [PhaseSixSevenComplete.phase6Residual,digits,exitCarry]
  | cons r F =>
    have hc : exitCarry (r::F).reverse 0≤1 :=
      exit_bound (r::F).reverse 0 (by decide)
        (fun x hx => hA x (List.mem_reverse.mp hx))
    have hh : (a+exitCarry (r::F).reverse 0)%10≤8 := by
      rcases ha with rfl|rfl <;> omega
    change (r+a/10)%10+(a+exitCarry (r::F).reverse 0)%10≤17
    omega

end PhaseSevenSecondUpper

/-- The second coefficient is read from the same original Q7.
The full phase6 equation retains its final4 until this head projection. -/
theorem returning_phase7_second_le_seventeen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    (Q 7).tail.headD 0≤17 := by
  obtain ⟨U,a,A,hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,
      h6word,hfront,hmap6,hfull6,h6f,h6r⟩ :=
    returning_phase6_seven_complete_cut Q h
  have hh := PhaseSevenSecondUpper.phase6_residual_head_upper A a hA hfront
  cases U with
  | nil => exact False.elim (hUne rfl)
  | cons u T =>
    rw [hfull6] at hh
    simpa only [h7,List.tail_cons,List.cons_append,List.headD_cons] using hh

/-- A phase8 leading16 would require the actual phase7 second coefficient18
under its reverse outlet1. The full earlier physical edge forbids18. -/
theorem returning_phase8_head_ne_sixteen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    (Q 8).headD 0≠16 := by
  intro h16
  obtain ⟨U,h7,hU,hUne,hUr,hUf,h8,h8f⟩ :=
    returning_phase7_eight_complete_cut Q h
  have hu17 : U.headD 0≤17 := by
    simpa only [h7,List.tail_cons] using returning_phase7_second_le_seventeen Q h
  cases U with
  | nil => exact hUne rfl
  | cons u T =>
    have hu : u≤18 := hU u List.mem_cons_self
    have hT : bounded T := by
      intro x hx
      exact hU x (List.mem_cons_of_mem u hx)
    let c := exitCarry T.reverse 0
    have hc : c≤1 := exit_bound T.reverse 0 (by decide)
      (fun x hx => hT x (List.mem_reverse.mp hx))
    have hout : (u+c)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hUr
    have hcell : u%10+(u+c)%10=16 := by
      simpa only [h8,aligned_cons,List.cons_append,List.headD_cons,
        Nat.add_zero,c] using h16
    obtain ⟨hu18,_⟩ := nonnine_cell_unique u 18 0 c 0
      hu (by decide) (by decide) hc (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hout)
      (by simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hcell)
      (by omega)
    simp only [List.headD_cons] at hu17
    omega

#print axioms PhaseSevenSecondUpper.phase6_residual_head_upper
#print axioms returning_phase7_second_le_seventeen
#print axioms returning_phase8_head_ne_sixteen
end UniformCapLeftTailDynamics
