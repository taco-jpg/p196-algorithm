import P196.UniformCapGluing.SixChecker

/-! A concrete two-edge LEFT-cap bridge through the alternative closing
third coefficient9. The complete root cap, including its fourth cell0,
is shared by both accepted windows. Only phases227 and0 are supplied;
this is not a228-edge returning-cap construction. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def alternative227 : List Nat := [6,0,10,9,12,12]
def alternative0 : List Nat := [1,1,0,6,6,2]
def alternative1 : List Nat := [5,2,1,6,12,8]

/-- The complete physical closing window, retaining the actual prefix
guard and physical target-left border13. Its raw output is
[13,1,1,0,6,6,2,2,2]. -/
theorem alternative_closing_accept :
    Accept (leftFrame (tableFrame 75) 1 1 2)
      (alternative227++[10,10]) (alternative0++[2,2]) := by
  apply (acceptB_iff _ _ _).mp
  decide +kernel

/-- The next complete physical window has the very same source cap as
the preceding target. Its raw output is[5,2,1,6,12,8,4,4,4]. -/
theorem alternative_opening_accept :
    Accept (leftFrame (tableFrame 0) 0 2 4)
      (alternative0++[2,2]) (alternative1++[4,4]) := by
  apply (acceptB_iff _ _ _).mp
  decide +kernel

/-- The fixed root/opening triples survive with closing third9 and an
actual root fourth0, rather than the excluded closing third10. -/
theorem alternative_closing_suffixes :
    alternative227=[6,0,10]++[9,12,12] ∧
    alternative0=[1,1]++[0,6,6,2] ∧
    alternative1=[5,2,1]++[6,12,8] := by
  decide +kernel

/-- Both local inlets are actual exits of the displayed preceding
prefixes. They are compatible with the same complete intermediate cap. -/
theorem alternative_closing_prefix_carries :
    exitCarry [6,0,10] (tableFrame 75).lowIn=1 ∧
    exitCarry [1,1] (tableFrame 0).lowIn=0 := by
  decide +kernel

#print axioms alternative_closing_accept
#print axioms alternative_opening_accept
#print axioms alternative_closing_suffixes
#print axioms alternative_closing_prefix_carries

/-- The next source has actual reverse-normalization exit zero. -/
theorem alternative_phase1_high_exit :
    exitCarry (alternative1++[4,4]).reverse 0=0 := by
  decide +kernel

/-- The unchanged physical phase-one guard accepts only high exit one. -/
theorem alternative_phase1_guard_flags :
    (tableFrame 1).prefix0=false ∧ (tableFrame 1).prefix1=true := by
  decide +kernel

/-- The supplied two-edge bridge cannot continue from its fixed phase-one
word to any target whatsoever: the actual physical prefix premise fails. -/
theorem alternative_phase1_no_successor (Z : List Nat) :
    ¬ Accept (leftFrame (tableFrame 1) 0 4 8)
      (alternative1++[4,4]) Z := by
  intro h
  have hg := h.2.1
  change (if exitCarry (alternative1++[4,4]).reverse 0=0 then
    (tableFrame 1).prefix0 else (tableFrame 1).prefix1)=true at hg
  rw [if_pos alternative_phase1_high_exit,
    alternative_phase1_guard_flags.1] at hg
  cases hg

#print axioms alternative_phase1_high_exit
#print axioms alternative_phase1_guard_flags
#print axioms alternative_phase1_no_successor

/-- Exact uniqueness in the scalar closing projection. The four equations
are the unshifted moving outputs for bulk10, with a binary inward
carry supplied as a hypothesis. This is an arithmetic implication only;
it introduces no physical-cap adapter or new inverse-cell proof. -/
theorem alternative_closing_scalar_unique (w z x a : Nat)
    (hw : w≤18) (hz : z≤18) (hx : x≤18) (ha : a≤1) :
    let b := (w+a)/10
    let c := (z+b)/10
    let e := (x+c)/10
    (10+e)%10+1=2 →
    (x+c)%10+(x+1)%10=6 →
    (z+b)%10+(z+(x+1)/10)%10=6 →
    (w+a)%10+(w+(z+(x+1)/10)/10)%10=0 →
    (w,z,x,a)=(9,12,12,1) := by
  dsimp only
  intro hlast hxout hzout hwout
  have hb : (w+a)/10≤1 := by omega
  have hc : (z+(w+a)/10)/10≤1 := by omega
  have he : (x+(z+(w+a)/10)/10)/10≤1 := by omega
  have he1 : (x+(z+(w+a)/10)/10)/10=1 := by omega
  have hxc : x=12 ∧ (z+(w+a)/10)/10=1 :=
    nonnine_cell_unique x 12 1 ((z+(w+a)/10)/10) 1
      hx (by decide) (by decide) hc (by decide)
      (by omega) (by omega) (by omega)
  have hhx : (x+1)/10=1 := by rw [hxc.1]
  rw [hhx] at hzout hwout
  have hzb : z=12 ∧ (w+a)/10=1 :=
    nonnine_cell_unique z 12 1 ((w+a)/10) 1
      hz (by decide) (by decide) hb (by decide)
      (by omega) (by omega) (by omega)
  have hhz : (z+1)/10=1 := by rw [hzb.1]
  rw [hhz] at hwout
  have hwa : w=9 ∧ a=1 :=
    nonnine_cell_unique w 9 1 a 1
      hw (by decide) (by decide) ha (by decide)
      (by omega) (by omega) (by omega)
  rcases hxc with ⟨rfl,_⟩
  rcases hzb with ⟨rfl,_⟩
  rcases hwa with ⟨rfl,rfl⟩
  rfl

#print axioms alternative_closing_scalar_unique
end UniformCapLeftTailDynamics
