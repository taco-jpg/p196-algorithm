import P196.NeutralNineCap.EightBulkThirteenFinalFifthProfile
import P196.NeutralNineCap.EightBulkSeventeenElevenUpperFifthExclusion

/-! Actual predecessor transport above the phase13 fifth-ten tail.
The existing tail and phase17 obstruction are consumed directly. The
remaining relation retains the original low scans across phases13--16.
SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkThirteenTenSixthRestriction

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkThirteenFinalFifthProfile
open NeutralNineCap.EightBulkSeventeenElevenUpperFifthExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingThirteenTenHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))

private theorem large_fifth_image (C g D n s Z : Nat)
    (hg : g≤1) (hn : n≤1)
    (zero : (C+g)/10=0)
    (hD : D=2*C+g) (hs : s=(D+n)/10)
    (hZ : Z=(15+s)%10+(D+1)%10)
    (large : 8≤C) : 13≤Z ∧ Z≤15 := by
  have small : C+g≤9 := by omega
  have image : 16≤D ∧ D≤18 := by omega
  have s1 : s=1 := by omega
  rw [s1] at hZ
  simp only [Nat.reduceAdd,Nat.reduceMod] at hZ
  omega

private theorem original_predecessor_relation (x e f U q C : Nat)
    (he : e≤1) (hf : f≤1)
    (zero : (x+e)/10=0)
    (hU : U=(x+e)%10+(x+1)%10)
    (hq : q=(U+f)/10) (hC : C=U%10+q)
    (small : C≤7) :
    x≤7 ∧ C+9*q=2*x+e+1 := by
  have xle : x≤9 := by omega
  have xsmall : x≤7 := by
    apply Classical.byContradiction
    intro hn
    have cases : x=8 ∨ x=9 := by omega
    rcases cases with rfl | rfl
    · have values : U=17 ∨ U=18 := by omega
      rcases values with rfl | rfl <;>
        simp only [Nat.reduceMod] at hC <;> omega
    · omega
  have xe : x+e<10 := by omega
  have xp : x+1<10 := by omega
  have affine : U=2*x+e+1 := by
    rw [Nat.mod_eq_of_lt xe,Nat.mod_eq_of_lt xp] at hU
    omega
  exact ⟨xsmall,by omega⟩

/-- The predecessor equations use the real crop15 and both real carry scans. -/
private theorem trace_ten_predecessor_transport
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (highBound : ∀ u i, H u i≤1)
    (a1 : A 13 1=10) (a2 : A 13 2=3)
    (a3 : A 13 3=7) (a4 : A 13 4=7) (a5 : A 13 5=5)
    (incoming : L 13 1=0) (fifteen : A 16 1=15) (zero : L 15 2=0) :
    (A 13 0+L 13 0)/10=0 ∧
    A 14 0=(A 13 0+L 13 0)%10+(A 13 0+1)%10 ∧
    L 14 1=(A 14 0+L 14 0)/10 ∧
    A 15 1=A 14 0%10+L 14 1 ∧
    (A 15 1+L 15 1)/10=0 ∧
    A 16 0=2*A 15 1+L 15 1 ∧
    L 16 1=(A 16 0+L 16 0)/10 ∧
    A 17 1=(15+L 16 1)%10+(A 16 0+1)%10 := by
  rcases existingZeroCropVaryingTrace A L H tr a2 a3 a4 a5 with
    ⟨Ueq,l132eq,l142eq,Ceq,_,_,_,_,_,_,_⟩
  have b1 : A 14 1=0 := by
    simpa only [a1,incoming,Nat.reduceAdd,Nat.reduceMod] using Ueq
  have l132 : L 13 2=1 := by
    simpa only [a1,incoming,Nat.reduceAdd,Nat.reduceDiv] using l132eq
  have l142 : L 14 2=0 := by
    have bit := tr.low_bound 14 1
    simp only [b1,Nat.zero_add] at l142eq
    omega
  have c2 : A 15 2=7 := by
    simpa only [l132,l142,b1,Nat.reduceAdd,Nat.reduceMod] using Ceq
  have h132 : H 13 2=0 := by
    have eqn := tr.high 13 2 (by decide)
    have bound := highBound 13 3
    simp only [Nat.reduceAdd,a2] at eqn
    omega
  have h133 : H 13 3=0 := by
    have eqn := tr.high 13 3 (by decide)
    have bound := highBound 13 4
    simp only [Nat.reduceAdd,a3] at eqn
    omega
  have h131 : H 13 1=1 := by
    simpa only [Nat.reduceAdd,a1,h132,Nat.reduceDiv] using tr.high 13 1 (by decide)
  have first : (A 13 0+L 13 0)/10=0 :=
    (tr.low 13 0 (by decide)).symm.trans incoming
  have U : A 14 0=(A 13 0+L 13 0)%10+(A 13 0+1)%10 := by
    simpa only [Nat.reduceAdd,h131] using tr.odd 13 (by decide) 0 (by decide)
  have b2 : A 14 2=7 := by
    simpa [a2,l132,h133] using tr.odd 13 (by decide) 2 (by decide)
  have h142 : H 14 2=0 := by
    have eqn := tr.high 14 2 (by decide)
    have bound := highBound 14 3
    simp only [Nat.reduceAdd,b2] at eqn
    omega
  have h141 : H 14 1=0 := by
    simpa only [Nat.reduceAdd,b1,h142,Nat.reduceDiv] using tr.high 14 1 (by decide)
  have q : L 14 1=(A 14 0+L 14 0)/10 := tr.low 14 0 (by decide)
  have C : A 15 1=A 14 0%10+L 14 1 := by
    have eqn := tr.even 14 (by decide) 1 (by decide) (by decide)
    have bit := tr.low_bound 14 1
    have small : L 14 1%10=L 14 1 := Nat.mod_eq_of_lt (by omega)
    simp only [Nat.reduceAdd,Nat.reduceSub,b1,h141,
      Nat.zero_add,Nat.add_zero,small] at eqn
    omega
  have scan : (A 15 1+L 15 1)/10=0 :=
    (tr.low 15 1 (by decide)).symm.trans zero
  have h152 : H 15 2=0 := by
    have eqn := tr.high 15 2 (by decide)
    have bound := highBound 15 3
    simp only [Nat.reduceAdd,c2] at eqn
    omega
  have D : A 16 0=2*A 15 1+L 15 1 := by
    have eqn := tr.crop15 0 (by decide)
    have small : (A 15 1+L 15 1)%10=A 15 1+L 15 1 :=
      Nat.mod_eq_of_lt (by omega)
    have small0 : A 15 1%10=A 15 1 := Nat.mod_eq_of_lt (by omega)
    simp only [Nat.reduceAdd,h152,Nat.add_zero,small,small0] at eqn
    omega
  have h161 : H 16 1=1 := by
    have eqn := tr.high 16 1 (by decide)
    have bound := highBound 16 2
    simp only [Nat.reduceAdd,fifteen] at eqn
    omega
  have s : L 16 1=(A 16 0+L 16 0)/10 := tr.low 16 0 (by decide)
  have Z : A 17 1=(15+L 16 1)%10+(A 16 0+1)%10 := by
    simpa only [Nat.reduceAdd,Nat.reduceSub,fifteen,h161] using
      tr.even 16 (by decide) 1 (by decide) (by decide)
  exact ⟨first,U,q,C,scan,D,s,Z⟩

/-- Original fifth-ten tails have a bounded predecessor and an exact affine transport. -/
theorem returning_phase_thirteen_ten_sixth_transport
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (a1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=10)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 4=3)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 3=7)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 2=7)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 1=5)
    (incoming : tailLow k R 13 1=0) :
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6≤7 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 15 5≤7 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 15 5+9*tailLow k R 14 1=
      2*NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6+tailLow k R 13 0+1 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 16 6=
      2*NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 15 5+tailLow k R 15 1 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 16 6≤15 ∧
    tailLow k R 16 1=
      (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 16 6+tailLow k R 16 0)/10 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 5=
      (15+tailLow k R 16 1)%10+
      (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 16 6+1)%10 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4=11 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=6 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 2=5 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 1=5 := by
  have tr := actual_tail_trace k R hk h hw
  let A := tailCell k R
  let L := tailLow k R
  let H := tailHigh k R
  change TailTrace A L H at tr
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have highBound (u i : Nat) : H u i≤1 := by
    change highAt (fullRow k R u) (rightFrameAt u).highIn (2+(R 0).length+i)≤1
    exact existingThirteenTenHighBound (fullRow k R u)
      (existingPhaseElevenEdge k R hk h u).1 (rightFrameAt u).highIn
      (2+(R 0).length+i)
      (table_shape (u%76) (Nat.mod_lt _ (by decide))).highIn
  have profile := returning_phase_thirteen_final_fifth_profile
    k R hk h hw (by omega) a2 a3 a4 a5
  have image :
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 16 5=15 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4=11 := by
    rcases profile.1 with ten | eleven | fifteen
    · exact ⟨ten.2.2.1,ten.2.2.2⟩
    · have other := eleven.1
      omega
    · have other := fifteen.1
      omega
  rcases trace_ten_predecessor_transport A L H tr highBound
    ((cap 13 1 (by decide)).trans a1) ((cap 13 2 (by decide)).trans a2)
    ((cap 13 3 (by decide)).trans a3) ((cap 13 4 (by decide)).trans a4)
    ((cap 13 5 (by decide)).trans a5) incoming
    ((cap 16 1 (by decide)).trans image.1) profile.2.1 with
    ⟨scan13,U,q,C,scan15,D,s,Z⟩
  have Csmall : A 15 1≤7 := by
    apply Classical.byContradiction
    intro hn
    have large : 8≤A 15 1 := by omega
    have upper := large_fifth_image
      (A 15 1) (L 15 1) (A 16 0) (L 16 0) (L 16 1) (A 17 1)
      (tr.low_bound 15 1) (tr.low_bound 16 0) scan15 D s Z large
    have upperCap :
        13≤NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 5 ∧
        NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 5≤15 := by
      simpa only [A,cap 17 1 (by decide)] using upper
    exact returning_phase_seventeen_eleven_upper_fifth_impossible
      k R hk h hw upperCap image.2 profile.2.2.2.1
      profile.2.2.2.2.1 profile.2.2.2.2.2
  have predecessor := original_predecessor_relation
    (A 13 0) (L 13 0) (L 14 0) (A 14 0) (L 14 1) (A 15 1)
    (tr.low_bound 13 0) (tr.low_bound 14 0) scan13 U q C Csmall
  have Dsmall : A 16 0≤15 := by
    have bit := tr.low_bound 15 1
    omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,image.2,profile.2.2.2.1,
    profile.2.2.2.2.1,profile.2.2.2.2.2⟩
  · simpa only [A,cap 13 0 (by decide)] using predecessor.1
  · simpa only [A,cap 15 1 (by decide)] using Csmall
  · simpa only [A,L,cap 15 1 (by decide),cap 13 0 (by decide)] using predecessor.2
  · simpa only [A,L,cap 16 0 (by decide),cap 15 1 (by decide)] using D
  · simpa only [A,cap 16 0 (by decide)] using Dsmall
  · simpa only [A,L,cap 16 0 (by decide)] using s
  · simpa only [A,L,cap 17 1 (by decide),cap 16 0 (by decide)] using Z

/-- The original eighth and ninth predecessor cells are excluded, with no free carry. -/
theorem returning_phase_thirteen_ten_sixth_eight_nine_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (a1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=10)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 4=3)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 3=7)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 2=7)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 1=5)
    (incoming : tailLow k R 13 1=0)
    (sixth : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6=8 ∨
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6=9) : False := by
  have bound := (returning_phase_thirteen_ten_sixth_transport
    k R hk h hw a1 a2 a3 a4 a5 incoming).1
  rcases sixth with eight | nine <;> omega

#print axioms returning_phase_thirteen_ten_sixth_transport
#print axioms returning_phase_thirteen_ten_sixth_eight_nine_impossible
end NeutralNineCap.EightBulkThirteenTenSixthRestriction
