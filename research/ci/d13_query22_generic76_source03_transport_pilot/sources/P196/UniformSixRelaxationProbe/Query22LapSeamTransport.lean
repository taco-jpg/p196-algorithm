import P196.N228LapRotation.Core
import P196.N76CycleLift.PhaseFacts
import P196.UniformSixRelaxationProbe.First228Fields
import P196.UniformSixRelaxationProbe.FiniteNormalizedFieldReadouts

/-! Actual seam coefficients and low carries under a whole 76-step lap.
Every inlet is the carry of the same literal seam prefix; the fixed-prefix
seed equality is reused from PhaseFacts. No independent carry is selected. -/
namespace UniformSixRelaxationProbe.Query22LapSeamTransport
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N228Construction.Rotation N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree First228Fields
open StationaryTripleCycle StationaryTripleProjection StationaryClockComplement
open FiniteNormalizedFieldReadouts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem column_seam_readout (Q : Nat → List Nat) (s i : Nat)
    (hi : i<(Q (s%228)).length) :
    Fields.column (edge228 Q) s (displacement s+i) =
      (Q (s%228)).getD i 0 := by
  have ho := origin_left s
  have hoff : displacement s+i-origin s=(pieces s).left.length+i := by omega
  change (((pieces s).left++Q (s%228))++(pieces s).right).getD
    (displacement s+i-origin s) 0=(Q (s%228)).getD i 0
  rw [hoff]
  simp only [List.append_assoc,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega),
    show (pieces s).left.length+i-(pieces s).left.length=i by omega,
    List.getElem?_append_left hi]

/-- Actual low carry at an offset in the same unknown seam. -/
theorem inlet_seam_readout (Q : Nat → List Nat) (s i : Nat)
    (hi : i ≤ (Q (s%228)).length) :
    Fields.inlet (edge228 Q) s (displacement s+i) =
      (norm 10 ((Q (s%228)).take i) (lowInlet s)).2 := by
  have ho := origin_left s
  have hoff : displacement s+i-origin s=(pieces s).left.length+i := by omega
  change (norm 10
    ((((pieces s).left++Q (s%228))++(pieces s).right).take
      (displacement s+i-origin s))
    (mwcU 10 (pieces s).B (pieces s).U)).2=_
  rw [hoff,List.append_assoc,List.take_append,List.take_append_of_le_length hi]
  simp only [norm_append,lowInlet]

theorem rotated_seam_word (Q : Nat → List Nat) (s : Nat) :
    rotateLaps Q (1 : Fin 3) (s%228)=Q ((s+76)%228) := by
  change Q ((s%228+76)%228)=Q ((s+76)%228)
  congr 1
  omega

theorem rotated_constant_width (Q : Nat → List Nat) (hQ : First228 Q) :
    (rotateLaps Q (1 : Fin 3) 0).length=(Q 0).length := by
  change (Q 76).length=(Q 0).length
  exact first228_constant_width Q hQ 76 (by decide)

/-- The coefficient at the same seam offset after the lap rotation. -/
theorem column_seam_shift76 (Q : Nat → List Nat) (s i : Nat)
    (hi : i < (Q ((s+76)%228)).length) :
    Fields.column (edge228 (rotateLaps Q (1 : Fin 3))) s (displacement s+i)=
      Fields.column (edge228 Q) (s+76) (displacement (s+76)+i) := by
  have hw := rotated_seam_word Q s
  have hleft : i < (rotateLaps Q (1 : Fin 3) (s%228)).length := by
    rw [hw]
    exact hi
  rw [column_seam_readout _ _ _ hleft,column_seam_readout _ _ _ hi,hw]

/-- The low carry at the same seam offset after the lap rotation. -/
theorem inlet_seam_shift76 (Q : Nat → List Nat) (s i : Nat)
    (hi : i ≤ (Q ((s+76)%228)).length) :
    Fields.inlet (edge228 (rotateLaps Q (1 : Fin 3))) s (displacement s+i)=
      Fields.inlet (edge228 Q) (s+76) (displacement (s+76)+i) := by
  have hw := rotated_seam_word Q s
  have hleft : i ≤ (rotateLaps Q (1 : Fin 3) (s%228)).length := by
    rw [hw]
    exact hi
  rw [inlet_seam_readout _ _ _ hleft,inlet_seam_readout _ _ _ hi,hw,
    lowInlet_shift76]

/-- Both physical observations at one seam-internal translated column.
The width is that of the original accepted seam, without a width ceiling. -/
theorem first228_fields_back76
    (Q : Nat → List Nat) (hQ : First228 Q) (s C : Nat)
    (inside : displacement (s+76) ≤ C) (width : C < (Q 0).length) :
    Fields.column (edge228 (rotateLaps Q (1 : Fin 3))) s (C-10)=
      Fields.column (edge228 Q) (s+76) C ∧
    Fields.inlet (edge228 (rotateLaps Q (1 : Fin 3))) s (C-10)=
      Fields.inlet (edge228 Q) (s+76) C := by
  let i := C-displacement (s+76)
  have shift := displacement_shift76 s
  have oldColumn : displacement (s+76)+i=C := by dsimp only [i]; omega
  have newColumn : displacement s+i=C-10 := by dsimp only [i]; omega
  have seamWidth := first228_constant_width Q hQ ((s+76)%228)
    (Nat.mod_lt _ (by decide))
  have hi : i < (Q ((s+76)%228)).length := by
    rw [seamWidth]
    dsimp only [i]
    omega
  constructor
  · simpa only [oldColumn,newColumn] using column_seam_shift76 Q s i hi
  · simpa only [oldColumn,newColumn] using
      inlet_seam_shift76 Q s i (Nat.le_of_lt hi)

private theorem normalized_clock_back76 (rotation s : Nat) :
    normalizedPhase (rotation+76) s=normalizedPhase rotation (s+76) := by
  have parity : (rotation+76)%2=rotation%2 := by omega
  apply Fin.ext
  change (s+clockOffset (rotation+76))%6=(s+76+clockOffset rotation)%6
  by_cases he : rotation%2=0
  · simp only [clockOffset,parity,if_pos he]
    omega
  · simp only [clockOffset,parity,if_neg he]
    omega

private theorem normalized_vertex_shift76 (rotation : Nat) (v : Vertex) :
    normalizeVertex (rotation+76) v=normalizeVertex rotation v := by
  have parity : (rotation+76)%2=rotation%2 := by omega
  simp only [normalizeVertex,parity]

/-- The encoded observation keeps all three coefficients, the actual incoming
low carry, and its normalized six-clock phase. The new rotation is rotation+76. -/
theorem first228_normalized_row_back76
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation s K : Nat)
    (width : K+5 < (Q 0).length)
    (inside : displacement (s+76) ≤ K)
    (oldOrigin : origin (s+76)+1 ≤ K)
    (newOrigin : origin s+1 ≤ K-10) :
    normalizedEncodedRow (edge228 (rotateLaps Q (1 : Fin 3)))
        (rotation+76) s (K-10)=
      normalizedEncodedRow (edge228 Q) rotation (s+76) K := by
  have rotated := rotated_first228 Q hQ (1 : Fin 3)
  have rotatedWidth := rotated_constant_width Q hQ
  have newLaws := first228_column_laws (rotateLaps Q (1 : Fin 3)) rotated (s+1)
  have oldLaws := first228_column_laws Q hQ (s+76+1)
  have newCode := fields_normalized_code_eq
    (edge228 (rotateLaps Q (1 : Fin 3))) newLaws (rotation+76) s (K-10)
    (by omega) (by rw [rotatedWidth]; omega) newOrigin
  have oldCode := fields_normalized_code_eq
    (edge228 Q) oldLaws rotation (s+76) K (by omega) width oldOrigin
  have fields0 := first228_fields_back76 Q hQ s K inside (by omega)
  have fields1 := first228_fields_back76 Q hQ s (K+1) (by omega) (by omega)
  have fields2 := first228_fields_back76 Q hQ s (K+2) (by omega) (by omega)
  have shift := displacement_shift76 s
  have kTen : 10 ≤ K := by omega
  have secondIndex : K+1-10=K-10+1 := by omega
  have thirdIndex : K+2-10=K-10+2 := by omega
  have secondColumn :
      Fields.column (edge228 (rotateLaps Q (1 : Fin 3))) s (K-10+1)=
        Fields.column (edge228 Q) (s+76) (K+1) := by
    simpa only [secondIndex] using fields1.1
  have thirdColumn :
      Fields.column (edge228 (rotateLaps Q (1 : Fin 3))) s (K-10+2)=
        Fields.column (edge228 Q) (s+76) (K+2) := by
    simpa only [thirdIndex] using fields2.1
  rw [newCode,oldCode,normalized_clock_back76,normalized_vertex_shift76,
    fields0.1,secondColumn,thirdColumn,fields0.2]

#print axioms UniformSixRelaxationProbe.Query22LapSeamTransport.inlet_seam_readout
#print axioms UniformSixRelaxationProbe.Query22LapSeamTransport.rotated_seam_word
#print axioms UniformSixRelaxationProbe.Query22LapSeamTransport.rotated_constant_width
#print axioms UniformSixRelaxationProbe.Query22LapSeamTransport.column_seam_shift76
#print axioms UniformSixRelaxationProbe.Query22LapSeamTransport.inlet_seam_shift76
#print axioms UniformSixRelaxationProbe.Query22LapSeamTransport.first228_fields_back76
#print axioms UniformSixRelaxationProbe.Query22LapSeamTransport.first228_normalized_row_back76
end UniformSixRelaxationProbe.Query22LapSeamTransport
