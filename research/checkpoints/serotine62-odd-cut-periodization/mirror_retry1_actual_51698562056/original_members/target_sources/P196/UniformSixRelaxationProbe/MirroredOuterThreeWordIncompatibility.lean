import P196.UniformSixRelaxationProbe.MirroredOuterThreeIncompatibility
import P196.Actual196NongrowthAdjacency.OuterElevenSupport

/-!
Source only: this companion has not been compiled or replayed.
It substitutes the SAME admissible U,T,R words and their original inward
carries into the fixed mirrored two-edge obstruction. The proposed two
ThreeTailStep relations remain explicit hypotheses. No actual196 branch
or other coordinate map is excluded.
-/
namespace UniformSixRelaxationProbe.MirroredOuterThreeWordIncompatibility

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open UniformCapLeftTailTriples (ThreeTailStep)
open MirroredOuterThreeIncompatibility (no_two_consecutive_mirrored_outer_edges)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem quotient_one (q r : Nat)
    (hq : q=10 ∨ q=11) (hr : r≤1) : (q+r)/10=1 := by
  omega

private theorem mirrored_last (F : Nat → Nat) (L : Nat)
    (hF : Admissible L F) : F (L-1)=F 0 := by
  have hs := hF.2.2.2.1 0 hF.1
  simpa only [Nat.sub_zero] using hs.symm

private theorem mirrored_second (F : Nat → Nat) (L : Nat)
    (hF : Admissible L F) (hL : 3≤L) : F (L-2)=F 1 := by
  have hi : 1<L := by omega
  have hindex : L-1-1=L-2 := by omega
  have hs := hF.2.2.2.1 1 hi
  simpa only [hindex] using hs.symm

private theorem preceding_position_exists (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hL : 3≤L) (hzero : U 0=1)
    (htwo : U 2=10 ∨ U 2=11) : 4≤L := by
  by_cases hfour : 4≤L
  · exact hfour
  · have hthree : L=3 := by omega
    have hs := hU.2.2.2.1 0 hU.1
    rw [hthree] at hs
    change U 0=U 2 at hs
    have hone : U 2=1 := hs.symm.trans hzero
    rcases htwo with hten | heleven
    · exact False.elim ((by decide : (10 : Nat)≠1) (hten.symm.trans hone))
    · exact False.elim ((by decide : (11 : Nat)≠1) (heleven.symm.trans hone))

/-- One original-word map only. No coefficient, fourth source value, or
inward carry is reselected between the two original nongrowth edges. -/
theorem no_original_word_mirrored_edges
    (U : Nat → Nat) (L start u0 u1 : Nat)
    (hU : Admissible L U) (hL : 3≤L)
    (hcU : carry U L=0)
    (hcT : carry (T U L) L=0)
    (hcR : carry (R U L) L=0)
    (hQ : Q U L 0=11)
    (hUone : U 1=7) (hUtwo : U 2=10 ∨ U 2=11)
    (hfirst : ThreeTailStep (decide (start%2=0)) false u0
      (U (L-4)) (U (L-3)) (U (L-2)) (U (L-1))
      (carry U (L-4))
      (T U L (L-3)) (T U L (L-2)) (T U L (L-1)))
    (hsecond : ThreeTailStep (decide ((start+1)%2=0)) false u1
      (T U L (L-4)) (T U L (L-3)) (T U L (L-2)) (T U L (L-1))
      (carry (T U L) (L-4))
      (R U L (L-3)) (R U L (L-2)) (R U L (L-1))) :
    False := by
  obtain ⟨hUzero,hTzero,hRzero,_⟩ :=
    outer_chain U L hU hL hcU hcT hcR hQ
  obtain ⟨_hUbound,_hTbound,_hRbound,hprior,_hTprior,_hRprior,hcarry,_⟩ :=
    third_column_data U L hU hL hcU hcT hcR hQ
  obtain ⟨_hUoneBound,_hToneBound,_hRoneBound,_hUcarryBound,
      _hTcarryBound,_hRcarryBound,_hUtop,hTemit,_⟩ :=
    second_column_data U L hU hL hcU hcT hcR hQ
  have hcarryOne : carry U (L-2)=1 :=
    hcarry.trans (quotient_one (U 2) (carry U (L-3)) hUtwo hprior)
  have hTone : T U L 1=15 := by
    rw [hUone,hcarryOne] at hTemit
    exact hTemit
  have hLfour := preceding_position_exists U L hU hL hUzero hUtwo
  have hLthree : 3≤L := Nat.le_trans (by decide : 3≤4) hLfour
  have hT : Admissible L (T U L) := by
    simpa only [T,nextWidth,hcU,if_true] using
      NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [R,nextWidth,hcT,if_true] using
      NormalizationBridge.admissible_next (T U L) L hT
  have hUz : U (L-2)=7 := (mirrored_second U L hU hLthree).trans hUone
  have hUx : U (L-1)=1 := (mirrored_last U L hU).trans hUzero
  have hTz : T U L (L-2)=15 :=
    (mirrored_second (T U L) L hT hLthree).trans hTone
  have hTx : T U L (L-1)=2 := (mirrored_last (T U L) L hT).trans hTzero
  have hRx : R U L (L-1)=5 := (mirrored_last (R U L) L hR).trans hRzero
  apply no_two_consecutive_mirrored_outer_edges start u0 u1
    (U (L-4)) (U (L-3)) (carry U (L-4))
    (T U L (L-3)) (T U L (L-4)) (carry (T U L) (L-4))
    (R U L (L-3)) (R U L (L-2))
  · simpa only [hUz,hUx,hTz,hTx] using hfirst
  · simpa only [hTz,hTx,hRx] using hsecond

#print axioms no_original_word_mirrored_edges

end UniformSixRelaxationProbe.MirroredOuterThreeWordIncompatibility
