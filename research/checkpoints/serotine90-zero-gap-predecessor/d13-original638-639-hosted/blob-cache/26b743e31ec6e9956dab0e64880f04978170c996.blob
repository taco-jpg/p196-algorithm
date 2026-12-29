import P196.UniformSixRelaxationProbe.First228Fields
import P196.UniformSixRelaxationProbe.FiniteNormalizedFieldReadouts
import P196.SpatialFourRigidity.PeriodFree.Physical

/-! The offset-two border is impossible throughout the first half-cycle.
Only two actual prefix rows, the supplied two normalized coefficients,
and the same physical predecessor update are used.
Source verification and native acceptance remain distinct. -/
namespace UniformSixRelaxationProbe.Query22C0SecondPlacementHalfCycleExclusion
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Exact residue of the unbounded displacement at the 152-clock phase. -/
theorem displacement_clock_remainder (s : Nat) :
    displacement s%20=(s%152)*10/76 := by
  have split : s*10=(s%152)*10+76*(20*(s/152)) := by
    have hs := Nat.mod_add_div s 152
    omega
  have small : (s%152)*10/76<20 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0<76)).2
    have hs := Nat.mod_lt s (by decide : 0<152)
    omega
  change (s*10/76)%20=(s%152)*10/76
  rw [split,Nat.add_mul_div_left _ _ (by decide : 0<76),
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]

/-- The exact clock residue is the part beyond the current whole-copy origin. -/
theorem displacement_clock_decomposition (s : Nat) :
    displacement s=origin s+(s%152)*10/76 := by
  have h := origin_left s
  rw [left_length,displacement_clock_remainder] at h
  exact h.symm

private theorem prefix_readout (Q : Nat → List Nat) (s k : Nat)
    (hk : k<displacement s%20) :
    Fields.column (edge228 Q) s (origin s+k)=
      ((outerBands.getD (s%8) []).take (displacement s%20)).getD k 0 := by
  have hlen : (pieces s).left.length=displacement s%20 := left_length s
  have hindex : origin s+k-origin s=k := by omega
  change (((pieces s).left ++ Q (s%228) ++ (pieces s).right).getD
    (origin s+k-origin s) 0)=_
  rw [hindex]
  simp only [List.append_assoc,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by omega)] <;> rfl

private theorem second_prefix_update_literal :
    ∀ k : Fin 76, ∀ p l h : Fin 2,
      k.val%2=1 → 2≤k.val*10/76 →
      let n := k.val*10/76
      let m := (k.val-1)*10/76
      let w := ((outerBands.getD (k.val%8) []).take n).getD (n-1) 0
      let a := ((outerBands.getD ((k.val-1)%8) []).take m).getD (n-2) 0
      let z := if p.val=0 then 0 else 18
      (if p.val=0 then w else 18-w)=8 →
      w=(z+(a+l.val)/10)%10+(a+(z+h.val)/10)%10 →
      False := by
  decide +kernel

/-- The normalized transition 0 to8 cannot occur at offset two in an
odd first-half clock of the genuine First228 family. Both predecessor
carry bits remain the actual fields from the same Q. -/
theorem first228_second_placement_half_cycle_excluded
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation s c : Nat)
    (hc : c+2<(Q 0).length) (ho : origin s+4≤c)
    (half : s%152<76) (odd : (s%152)%2=1)
    (position : c=displacement s+2)
    (current : normalizeCoefficient rotation
      (Fields.column (edge228 Q) s (c-3))=8)
    (previous : normalizeCoefficient rotation
      (Fields.column (edge228 Q) (s-1) (c-3))=0) : False := by
  let E := edge228 Q
  have laws : Fields.Laws E (Q 0).length (s+1) :=
    First228Fields.first228_column_laws Q hQ (s+1)
  have positive : 1≤s%152 := by omega
  have decomposition : displacement s=origin s+(s%152)*10/76 :=
    displacement_clock_decomposition s
  have room : 2≤(s%152)*10/76 := by omega
  have currentLength : displacement s%20=(s%152)*10/76 :=
    displacement_clock_remainder s
  have previousLength : displacement (s-1)%20=(s%152-1)*10/76 := by
    have previousPhase : (s-1)%152=s%152-1 := by omega
    simpa only [previousPhase] using displacement_clock_remainder (s-1)
  have sameOrigin : origin (s-1)=origin s := by
    unfold origin displacement
    omega
  have currentBand : s%8=(s%152)%8 := by omega
  have previousBand : (s-1)%8=(s%152-1)%8 := by omega
  have currentColumn : c-3=origin s+((s%152)*10/76-1) := by omega
  have previousColumn : c-4=origin (s-1)+((s%152)*10/76-2) := by omega
  have currentTime : s-1+1=s := by omega
  have growthOne : growth (s-1)=1 := by unfold growth; omega
  have shift : c-3-1=c-4 := by omega
  have shiftBack : c-4+1=c-3 := by omega
  have nextColumn : c-3+1=c-2 := by omega
  have rawCurrent := prefix_readout Q s ((s%152)*10/76-1) (by omega)
  have rawPrevious := prefix_readout Q (s-1) ((s%152)*10/76-2) (by omega)
  have currentRead : Fields.column E s (c-3)=
      ((outerBands.getD ((s%152)%8) []).take ((s%152)*10/76)).getD
        ((s%152)*10/76-1) 0 := by
    simpa only [E,currentColumn,currentBand,currentLength] using rawCurrent
  have previousRead : Fields.column E (s-1) (c-4)=
      ((outerBands.getD ((s%152-1)%8) []).take ((s%152-1)*10/76)).getD
        ((s%152)*10/76-2) 0 := by
    simpa only [E,previousColumn,previousBand,previousLength] using rawPrevious
  have previousBound : Fields.column E (s-1) (c-3)≤18 :=
    Physical.column_bound E laws (s-1) (c-3) (by omega)
  have previousValue : Fields.column E (s-1) (c-3)=
      (if rotation%2=0 then 0 else 18) := by
    by_cases parity : rotation%2=0
    · simpa only [normalizeCoefficient,if_pos parity] using previous
    · have complemented : 18-Fields.column E (s-1) (c-3)=0 := by
        simpa only [normalizeCoefficient,if_neg parity] using previous
      rw [if_neg parity]
      clear laws hQ
      omega
  have lowBit : Fields.inlet E (s-1) (c-4)≤1 :=
    Physical.inlet_bound E laws (s-1) (c-4) (by omega)
  have highBit : Fields.high E (s-1) (c-2)≤1 :=
    Physical.high_bound E laws (s-1) (c-2) (by omega)
  have lowLaw : Fields.inlet E (s-1) (c-3)=
      (Fields.column E (s-1) (c-4)+Fields.inlet E (s-1) (c-4))/10 := by
    have eq := Physical.inlet_step E laws (s-1) (c-4)
      (by omega) (by omega) (by omega)
    simpa only [shiftBack] using eq
  have highLaw : Fields.high E (s-1) (c-3)=
      (Fields.column E (s-1) (c-3)+Fields.high E (s-1) (c-2))/10 := by
    have eq := Physical.high_step E laws (s-1) (c-3)
      (by omega) (by omega) (by omega)
    simpa only [nextColumn] using eq
  have update : Fields.column E s (c-3)=
      (Fields.column E (s-1) (c-3)+Fields.inlet E (s-1) (c-3))%10+
      (Fields.column E (s-1) (c-4)+Fields.high E (s-1) (c-3))%10 := by
    have eq := Physical.column_step E laws (s-1) (c-3)
      (by omega) (by omega) (by omega)
      (by simpa only [currentTime] using (show origin s ≤ c-3 by omega))
    simpa only [currentTime,growthOne,shift,shiftBack] using eq
  have normalized :
      (if rotation%2=0 then
        ((outerBands.getD ((s%152)%8) []).take ((s%152)*10/76)).getD
          ((s%152)*10/76-1) 0
       else 18-((outerBands.getD ((s%152)%8) []).take ((s%152)*10/76)).getD
          ((s%152)*10/76-1) 0)=8 := by
    change normalizeCoefficient rotation (Fields.column E s (c-3))=8 at current
    simpa only [normalizeCoefficient,currentRead] using current
  rw [lowLaw,highLaw] at update
  rw [currentRead,previousValue,previousRead] at update
  exact second_prefix_update_literal ⟨s%152,half⟩
    ⟨rotation%2,Nat.mod_lt _ (by decide)⟩
    ⟨Fields.inlet E (s-1) (c-4),Nat.lt_succ_of_le lowBit⟩
    ⟨Fields.high E (s-1) (c-2),Nat.lt_succ_of_le highBit⟩ odd room normalized update

#print axioms first228_second_placement_half_cycle_excluded
end UniformSixRelaxationProbe.Query22C0SecondPlacementHalfCycleExclusion
