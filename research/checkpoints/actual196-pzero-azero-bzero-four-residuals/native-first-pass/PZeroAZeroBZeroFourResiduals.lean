import P196.Actual196NongrowthAdjacency.PZeroAZeroFourthHistory
import P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroThirteenExclusion
import P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroZRoneExclusion

/-! Preserve the original frame while combining the proved b=0 exclusions.
The four remaining alternatives are necessary, not assertions of occurrence. -/
namespace P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroFourResiduals
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.PZeroAZeroFourthHistory
open P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroThirteenExclusion
open P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroZRoneExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

def BZeroResidualBits (z r c : Nat) : Prop :=
  (z=0 ∧ r=0 ∧ c=1) ∨ (z=0 ∧ r=1 ∧ c=0) ∨
  (z=1 ∧ r=0 ∧ c=0) ∨ (z=1 ∧ r=0 ∧ c=1)

def BZeroResidualWords (q : Nat → Nat) : Prop :=
  wordPrefix q 4=[12,7,4,11] ∨ wordPrefix q 4=[12,7,4,4] ∨
  wordPrefix q 4=[12,7,6,5] ∨ wordPrefix q 4=[12,7,6,14]

theorem seven_step_pzero_azero_bzero_residual_bits
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 z r n0 n4 c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 0 z r n0 n4 0 0 c n7) :
    SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 0 z r n0 n4 0 0 c n7 ∧
    PZeroActualSource t L J7 z r 0 0 c n7 e7 ∧ BZeroResidualBits z r c := by
  have source := seven_step_pzero_actual_source t L d e1 e2 e3 e4 e5 e6 e7
    J1 J2 J3 J4 J5 J6 J7 0 z r n0 n4 0 0 c n7 history rfl
  have classified := (pzero_azero_fourth_history t L J7 z r 0 c n7 e7 source).2
  have positive : 0<z+r+c := by
    obtain ⟨e,K,f,H,w,g,N,v,_parent,cuts⟩ := classified
    have pos := cuts.1
    omega
  have zBit : z<2 := source.2.2.2.1
  have rBit : r<2 := source.2.2.2.2.1
  have sourceKeep := source
  obtain ⟨_can,_join,_wide,_zBit,_rBit,ports,_low,_word⟩ := source
  have cBit : c<2 := ports.2.2.1
  have noThirteen : ¬(z=0 ∧ r=1 ∧ c=1) := by
    rintro ⟨hz,hr,hc⟩
    have chosen : PZeroActualSource t L J7 0 1 0 0 1 n7 e7 := by
      simpa only [hz,hr,hc] using sourceKeep
    exact pzero_azero_bzero_z0_r1_c1_impossible t L J7 n7 e7 chosen
  have noZRone : ¬(z=1 ∧ r=1) := by
    rintro ⟨hz,hr⟩
    have chosen : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
        J1 J2 J3 J4 J5 J6 J7 0 1 1 n0 n4 0 0 c n7 := by
      simpa only [hz,hr] using history
    exact seven_step_pzero_azero_bzero_zrone_impossible t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 n0 n4 c n7 chosen
  refine ⟨history,sourceKeep,?_⟩
  unfold BZeroResidualBits
  omega

theorem seven_step_pzero_azero_bzero_four_source_words
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 z r n0 n4 c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 0 z r n0 n4 0 0 c n7) :
    SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 0 z r n0 n4 0 0 c n7 ∧
    PZeroActualSource t L J7 z r 0 0 c n7 e7 ∧
    BZeroResidualWords (columnSum e7 J7) := by
  have reduced := seven_step_pzero_azero_bzero_residual_bits t L d e1 e2 e3 e4 e5 e6 e7
    J1 J2 J3 J4 J5 J6 J7 z r n0 n4 c n7 history
  have source := reduced.2.1
  obtain ⟨_can,_join,_wide,_zBit,_rBit,_ports,_low,word⟩ := source
  refine ⟨history,reduced.2.1,?_⟩
  rcases reduced.2.2 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact Or.inl word
  · exact Or.inr (Or.inl word)
  · exact Or.inr (Or.inr (Or.inl word))
  · exact Or.inr (Or.inr (Or.inr word))

#print axioms seven_step_pzero_azero_bzero_residual_bits
#print axioms seven_step_pzero_azero_bzero_four_source_words
end P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroFourResiduals
