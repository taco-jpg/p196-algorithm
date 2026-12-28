import P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions

/-!
SOURCE ONLY, UNCOMPILED.
For one SAME positive 304*k returning physical right cap of width at
least four, an actual phase-seven cell 11 equal to nine cannot have
actual phase-eight cell 10 equal to eighteen. The first endpoint retains
the explicit zero low inlet; the second derives both zero inlets from
the actual odd-seven output equation.

The four actual cells at indices 8..11 are followed through the original
phase-fifteen crop. Their three surviving actual cells are then followed
through the original phase-twenty-two boundary equation. Tail carries
remain the scans of those SAME complete rows. The finite certificates
are necessary-path obstructions, not existence or interval claims.
-/
namespace NeutralNineCap.EightBulkPhaseSevenNineEntryExclusion

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts
open NeutralNineCap.EightBulkPhaseSevenLeftCropSeam
open NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingNineEntryHeadEquations" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions
    `NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions.actual_head_equations))
macro "existingNineEntrySecondStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions
    `NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions.uncropped_second))
macro "existingNineEntrySevenStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions
    `NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions.phase_seven_cell))
macro "existingNineEntryLowBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_bound))

private abbrev Row := Nat × Nat × Nat × Nat
private abbrev Triple := Nat × Nat × Nat
private def high3 (q : Row) (t : Nat) : Nat := (q.2.2.2+t)/10
private def high2 (q : Row) (t : Nat) : Nat := (q.2.2.1+high3 q t)/10
private def high1 (q : Row) (t : Nat) : Nat := (q.2.1+high2 q t)/10
private def high0 (q : Row) (t : Nat) : Nat := (q.1+high1 q t)/10
private def low1 (q : Row) (s : Nat) : Nat := (q.1+s)/10
private def low2 (q : Row) (s : Nat) : Nat := (q.2.1+low1 q s)/10
private def low3 (q : Row) (s : Nat) : Nat := (q.2.2.1+low2 q s)/10

private def rowStep (parity bulk inlet : Nat) (q : Row) (tail : Nat) : Row :=
  if parity=0 then
    ((q.1+inlet)%10+(bulk+high0 q tail)%10,
     (q.2.1+low1 q inlet)%10+(q.1+high1 q tail)%10,
     (q.2.2.1+low2 q inlet)%10+(q.2.1+high2 q tail)%10,
     (q.2.2.2+low3 q inlet)%10+(q.2.2.1+high3 q tail)%10)
  else
    ((q.1+inlet)%10+(q.1+high1 q tail)%10,
     (q.2.1+low1 q inlet)%10+(q.2.1+high2 q tail)%10,
     (q.2.2.1+low2 q inlet)%10+(q.2.2.1+high3 q tail)%10,
     (q.2.2.2+low3 q inlet)%10+(q.2.2.2+tail)%10)

private def cropThree (q : Row) (inlet tail : Nat) : Triple :=
  ((q.2.1+low1 q inlet)%10+(q.2.1+high2 q tail)%10,
   (q.2.2.1+low2 q inlet)%10+(q.2.2.1+high3 q tail)%10,
   (q.2.2.2+low3 q inlet)%10+(q.2.2.2+tail)%10)

private def triHigh2 (q : Triple) (t : Nat) : Nat := (q.2.2+t)/10
private def triHigh1 (q : Triple) (t : Nat) : Nat := (q.2.1+triHigh2 q t)/10
private def triHigh0 (q : Triple) (t : Nat) : Nat := (q.1+triHigh1 q t)/10
private def triLow1 (q : Triple) (s : Nat) : Nat := (q.1+s)/10
private def triLow2 (q : Triple) (s : Nat) : Nat := (q.2.1+triLow1 q s)/10

private def tripleStep (parity bulk inlet : Nat) (q : Triple) (tail : Nat) : Triple :=
  if parity=0 then
    ((q.1+inlet)%10+(bulk+triHigh0 q tail)%10,
     (q.2.1+triLow1 q inlet)%10+(q.1+triHigh1 q tail)%10,
     (q.2.2+triLow2 q inlet)%10+(q.2.1+triHigh2 q tail)%10)
  else
    ((q.1+inlet)%10+(q.1+triHigh1 q tail)%10,
     (q.2.1+triLow1 q inlet)%10+(q.2.1+triHigh2 q tail)%10,
     (q.2.2+triLow2 q inlet)%10+(q.2.2+tail)%10)

private def earlyGuard (u : Nat) (q : Row) (tail : Nat) : Bool :=
  decide (u%2=0 ∨ high0 q tail=0)

private def cropFifteen (q : Row) (tail : Nat) : Bool :=
  decide (high0 q tail=0 ∧
    (q.1+1)%10+(q.1+high1 q tail)%10=16)

private def lateGuard (u : Nat) (q : Triple) (tail : Nat) : Bool :=
  decide (u%2=0 ∨ triHigh0 q tail=1)

private def cropTwentyTwo (q : Triple) (tail : Nat) : Bool :=
  decide ((q.1+1)%10+(16+triHigh0 q tail)%10=12)

private def lateSurvives : Nat → Nat → Triple → Bool
  | 0, _, q => cropTwentyTwo q 0 || cropTwentyTwo q 1
  | fuel+1, u, q =>
      (lateGuard u q 0 &&
        lateSurvives fuel (u+1) (tripleStep (u%2) 16 (1-u%2) q 0)) ||
      (lateGuard u q 1 &&
        lateSurvives fuel (u+1) (tripleStep (u%2) 16 (1-u%2) q 1))

private def earlySurvives : Nat → Nat → Row → Bool
  | 0, _, q =>
      (cropFifteen q 0 && lateSurvives 6 16 (cropThree q 1 0)) ||
      (cropFifteen q 1 && lateSurvives 6 16 (cropThree q 1 1))
  | fuel+1, u, q =>
      (earlyGuard u q 0 &&
        earlySurvives fuel (u+1) (rowStep (u%2) 0 (u%2) q 0)) ||
      (earlyGuard u q 1 &&
        earlySurvives fuel (u+1) (rowStep (u%2) 0 (u%2) q 1))

private def entrySeed (y m z : Nat) : Row :=
  ((y+1)%10+y,2*m+(y+1)/10,18,z)

private theorem even_six_gap_certificate :
    ∀ v u : Fin 19, ∀ r : Fin 2,
      let p := (u.val+r.val)/10
      let y := v.val%10+(v.val+p)/10
      let m := (u.val+v.val/10)%10+(v.val+p)%10
      y≤9 → y≤m+1 := by decide

private theorem even_six_gap (v u r y m : Nat)
    (hv : v≤18) (hu : u≤18) (hr : r≤1) (hy9 : y≤9)
    (hy : y=v%10+(v+(u+r)/10)/10)
    (hm : m=(u+v/10)%10+(v+(u+r)/10)%10) : y≤m+1 := by
  have cert := even_six_gap_certificate ⟨v,by omega⟩ ⟨u,by omega⟩ ⟨r,by omega⟩
  change v%10+(v+(u+r)/10)/10≤9 →
    v%10+(v+(u+r)/10)/10≤(u+v/10)%10+(v+(u+r)/10)%10+1 at cert
  rw [←hy,←hm] at cert
  exact cert hy9

private theorem no_entry_1 :
    ∀ m : Fin 10, ∀ z : Fin 19,
      m.val+(1+1)/10≤9 → 1≤m.val+1 →
      earlySurvives 7 8 (entrySeed 1 m.val z.val)=false := by decide

private theorem no_entry_2 :
    ∀ m : Fin 10, ∀ z : Fin 19,
      m.val+(2+1)/10≤9 → 2≤m.val+1 →
      earlySurvives 7 8 (entrySeed 2 m.val z.val)=false := by decide

private theorem no_entry_3 :
    ∀ m : Fin 10, ∀ z : Fin 19,
      m.val+(3+1)/10≤9 → 3≤m.val+1 →
      earlySurvives 7 8 (entrySeed 3 m.val z.val)=false := by decide

private theorem no_entry_4 :
    ∀ m : Fin 10, ∀ z : Fin 19,
      m.val+(4+1)/10≤9 → 4≤m.val+1 →
      earlySurvives 7 8 (entrySeed 4 m.val z.val)=false := by decide

private theorem no_entry_5 :
    ∀ m : Fin 10, ∀ z : Fin 19,
      m.val+(5+1)/10≤9 → 5≤m.val+1 →
      earlySurvives 7 8 (entrySeed 5 m.val z.val)=false := by decide

private theorem no_entry_6 :
    ∀ m : Fin 10, ∀ z : Fin 19,
      m.val+(6+1)/10≤9 → 6≤m.val+1 →
      earlySurvives 7 8 (entrySeed 6 m.val z.val)=false := by decide

private theorem no_entry_7 :
    ∀ m : Fin 10, ∀ z : Fin 19,
      m.val+(7+1)/10≤9 → 7≤m.val+1 →
      earlySurvives 7 8 (entrySeed 7 m.val z.val)=false := by decide

private theorem no_entry_8 :
    ∀ m : Fin 10, ∀ z : Fin 19,
      m.val+(8+1)/10≤9 → 8≤m.val+1 →
      earlySurvives 7 8 (entrySeed 8 m.val z.val)=false := by decide

private theorem no_entry_9 :
    ∀ m : Fin 10, ∀ z : Fin 19,
      m.val+(9+1)/10≤9 → 9≤m.val+1 →
      earlySurvives 7 8 (entrySeed 9 m.val z.val)=false := by decide

private theorem entry_impossible (y m z : Nat)
    (hy0 : 1≤y) (hy1 : y≤9) (hm : m≤9) (hz : z≤18)
    (hsmall : m+(y+1)/10≤9) (hgap : y≤m+1) :
    earlySurvives 7 8 (entrySeed y m z)=false := by
  have cases : y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact no_entry_1 ⟨m,by omega⟩ ⟨z,by omega⟩ hsmall hgap
  · exact no_entry_2 ⟨m,by omega⟩ ⟨z,by omega⟩ hsmall hgap
  · exact no_entry_3 ⟨m,by omega⟩ ⟨z,by omega⟩ hsmall hgap
  · exact no_entry_4 ⟨m,by omega⟩ ⟨z,by omega⟩ hsmall hgap
  · exact no_entry_5 ⟨m,by omega⟩ ⟨z,by omega⟩ hsmall hgap
  · exact no_entry_6 ⟨m,by omega⟩ ⟨z,by omega⟩ hsmall hgap
  · exact no_entry_7 ⟨m,by omega⟩ ⟨z,by omega⟩ hsmall hgap
  · exact no_entry_8 ⟨m,by omega⟩ ⟨z,by omega⟩ hsmall hgap
  · exact no_entry_9 ⟨m,by omega⟩ ⟨z,by omega⟩ hsmall hgap

private def rowOf (A : Nat → Nat → Nat) (u : Nat) : Row :=
  (A u 8,A u 9,A u 10,A u 11)

private theorem high_chain (A H : Nat → Nat → Nat) (u : Nat)
    (hs : ∀ j, 8≤j → j≤11 → H u j=(A u j+H u (j+1))/10) :
    H u 8=high0 (rowOf A u) (H u 12) ∧
    H u 9=high1 (rowOf A u) (H u 12) ∧
    H u 10=high2 (rowOf A u) (H u 12) ∧
    H u 11=high3 (rowOf A u) (H u 12) := by
  have h11 : H u 11=high3 (rowOf A u) (H u 12) := by
    exact hs 11 (by decide) (by decide)
  have h10 : H u 10=high2 (rowOf A u) (H u 12) := by
    have e := hs 10 (by decide) (by decide)
    change H u 10=(A u 10+H u 11)/10 at e
    rw [h11] at e
    exact e
  have h9 : H u 9=high1 (rowOf A u) (H u 12) := by
    have e := hs 9 (by decide) (by decide)
    change H u 9=(A u 9+H u 10)/10 at e
    rw [h10] at e
    exact e
  have h8 : H u 8=high0 (rowOf A u) (H u 12) := by
    have e := hs 8 (by decide) (by decide)
    change H u 8=(A u 8+H u 9)/10 at e
    rw [h9] at e
    exact e
  exact ⟨h8,h9,h10,h11⟩

private theorem low_chain (A L : Nat → Nat → Nat) (u inlet : Nat)
    (hs : ∀ j, 8≤j → j≤11 → L u (j+1)=(A u j+L u j)/10)
    (hleft : L u 8=inlet) :
    L u 9=low1 (rowOf A u) inlet ∧
    L u 10=low2 (rowOf A u) inlet ∧
    L u 11=low3 (rowOf A u) inlet := by
  have h9 : L u 9=low1 (rowOf A u) inlet := by
    have e := hs 8 (by decide) (by decide)
    rw [hleft] at e
    exact e
  have h10 : L u 10=low2 (rowOf A u) inlet := by
    have e := hs 9 (by decide) (by decide)
    change L u 10=(A u 9+L u 9)/10 at e
    rw [h9] at e
    exact e
  have h11 : L u 11=low3 (rowOf A u) inlet := by
    have e := hs 10 (by decide) (by decide)
    change L u 11=(A u 10+L u 10)/10 at e
    rw [h10] at e
    exact e
  exact ⟨h9,h10,h11⟩

private theorem row_step_transport
    (A L H : Nat → Nat → Nat) (u parity inlet : Nat)
    (hlow : ∀ j, 8≤j → j≤11 → L u (j+1)=(A u j+L u j)/10)
    (hhigh : ∀ j, 8≤j → j≤11 → H u j=(A u j+H u (j+1))/10)
    (hleft : L u 8=inlet)
    (hs : ∀ j, 8≤j → j≤11 →
      A (u+1) j=if parity=0 then
        (A u j+L u j)%10+(A u (j-1)+H u j)%10
      else (A u j+L u j)%10+(A u j+H u (j+1))%10) :
    rowOf A (u+1)=rowStep parity (A u 7) inlet (rowOf A u) (H u 12) := by
  rcases high_chain A H u hhigh with ⟨h8,h9,h10,h11⟩
  rcases low_chain A L u inlet hlow hleft with ⟨l9,l10,l11⟩
  have s8 := hs 8 (by decide) (by decide)
  have s9 := hs 9 (by decide) (by decide)
  have s10 := hs 10 (by decide) (by decide)
  have s11 := hs 11 (by decide) (by decide)
  by_cases hp : parity=0
  · simp only [rowStep,hp,ite_true,rowOf]
    exact Prod.ext
      (by simpa only [hp,ite_true,hleft,h8,rowOf] using s8)
      (Prod.ext
        (by simpa only [hp,ite_true,l9,h9,rowOf] using s9)
        (Prod.ext
          (by simpa only [hp,ite_true,l10,h10,rowOf] using s10)
          (by simpa only [hp,ite_true,l11,h11,rowOf] using s11)))
  · simp only [rowStep,hp,ite_false,rowOf]
    exact Prod.ext
      (by simpa only [hp,ite_false,hleft,h9,rowOf] using s8)
      (Prod.ext
        (by simpa only [hp,ite_false,l9,h10,rowOf] using s9)
        (Prod.ext
          (by simpa only [hp,ite_false,l10,h11,rowOf] using s10)
          (by simpa only [hp,ite_false,l11,rowOf] using s11)))

private theorem crop_transport
    (A L H : Nat → Nat → Nat) (u inlet : Nat)
    (hlow : ∀ j, 8≤j → j≤11 → L u (j+1)=(A u j+L u j)/10)
    (hhigh : ∀ j, 8≤j → j≤11 → H u j=(A u j+H u (j+1))/10)
    (hleft : L u 8=inlet)
    (hs : ∀ j, 9≤j → j≤11 →
      A (u+1) (j-1)=(A u j+L u j)%10+(A u j+H u (j+1))%10) :
    (A (u+1) 8,A (u+1) 9,A (u+1) 10)=
      cropThree (rowOf A u) inlet (H u 12) := by
  rcases high_chain A H u hhigh with ⟨_h8,_h9,h10,h11⟩
  rcases low_chain A L u inlet hlow hleft with ⟨l9,l10,l11⟩
  have s9 := hs 9 (by decide) (by decide)
  have s10 := hs 10 (by decide) (by decide)
  have s11 := hs 11 (by decide) (by decide)
  simp only [cropThree,rowOf]
  exact Prod.ext
    (by simpa only [l9,h10,rowOf] using s9)
    (Prod.ext
      (by simpa only [l10,h11,rowOf] using s10)
      (by simpa only [l11,rowOf] using s11))

private def tripleOf (A : Nat → Nat → Nat) (u : Nat) : Triple :=
  (A u 8,A u 9,A u 10)

private theorem triple_high_chain (A H : Nat → Nat → Nat) (u : Nat)
    (hs : ∀ j, 8≤j → j≤10 → H u j=(A u j+H u (j+1))/10) :
    H u 8=triHigh0 (tripleOf A u) (H u 11) ∧
    H u 9=triHigh1 (tripleOf A u) (H u 11) ∧
    H u 10=triHigh2 (tripleOf A u) (H u 11) := by
  have h10 : H u 10=triHigh2 (tripleOf A u) (H u 11) := by
    exact hs 10 (by decide) (by decide)
  have h9 : H u 9=triHigh1 (tripleOf A u) (H u 11) := by
    have e := hs 9 (by decide) (by decide)
    change H u 9=(A u 9+H u 10)/10 at e
    rw [h10] at e
    exact e
  have h8 : H u 8=triHigh0 (tripleOf A u) (H u 11) := by
    have e := hs 8 (by decide) (by decide)
    change H u 8=(A u 8+H u 9)/10 at e
    rw [h9] at e
    exact e
  exact ⟨h8,h9,h10⟩

private theorem triple_low_chain (A L : Nat → Nat → Nat) (u inlet : Nat)
    (hs : ∀ j, 8≤j → j≤10 → L u (j+1)=(A u j+L u j)/10)
    (hleft : L u 8=inlet) :
    L u 9=triLow1 (tripleOf A u) inlet ∧
    L u 10=triLow2 (tripleOf A u) inlet := by
  have h9 : L u 9=triLow1 (tripleOf A u) inlet := by
    have e := hs 8 (by decide) (by decide)
    rw [hleft] at e
    exact e
  have h10 : L u 10=triLow2 (tripleOf A u) inlet := by
    have e := hs 9 (by decide) (by decide)
    change L u 10=(A u 9+L u 9)/10 at e
    rw [h9] at e
    exact e
  exact ⟨h9,h10⟩

private theorem triple_step_transport
    (A L H : Nat → Nat → Nat) (u parity inlet : Nat)
    (hlow : ∀ j, 8≤j → j≤10 → L u (j+1)=(A u j+L u j)/10)
    (hhigh : ∀ j, 8≤j → j≤10 → H u j=(A u j+H u (j+1))/10)
    (hleft : L u 8=inlet)
    (hs : ∀ j, 8≤j → j≤10 →
      A (u+1) j=if parity=0 then
        (A u j+L u j)%10+(A u (j-1)+H u j)%10
      else (A u j+L u j)%10+(A u j+H u (j+1))%10) :
    tripleOf A (u+1)=
      tripleStep parity (A u 7) inlet (tripleOf A u) (H u 11) := by
  rcases triple_high_chain A H u hhigh with ⟨h8,h9,h10⟩
  rcases triple_low_chain A L u inlet hlow hleft with ⟨l9,l10⟩
  have s8 := hs 8 (by decide) (by decide)
  have s9 := hs 9 (by decide) (by decide)
  have s10 := hs 10 (by decide) (by decide)
  by_cases hp : parity=0
  · simp only [tripleStep,hp,ite_true,tripleOf]
    exact Prod.ext
      (by simpa only [hp,ite_true,hleft,h8,tripleOf] using s8)
      (Prod.ext
        (by simpa only [hp,ite_true,l9,h9,tripleOf] using s9)
        (by simpa only [hp,ite_true,l10,h10,tripleOf] using s10))
  · simp only [tripleStep,hp,ite_false,tripleOf]
    exact Prod.ext
      (by simpa only [hp,ite_false,hleft,h9,tripleOf] using s8)
      (Prod.ext
        (by simpa only [hp,ite_false,l9,h10,tripleOf] using s9)
        (by simpa only [hp,ite_false,l10,tripleOf] using s10))

private def coefficient (k : Nat) (R : Nat → List Nat) (u j : Nat) : Nat :=
  cell (fullRow k R u) j
private def lowScan (k : Nat) (R : Nat → List Nat) (u j : Nat) : Nat :=
  lowAt (fullRow k R u) (rightFrameAt u).lowIn j
private def highScan (k : Nat) (R : Nat → List Nat) (u j : Nat) : Nat :=
  highAt (fullRow k R u) (rightFrameAt u).highIn j

private theorem actual_coefficient_bound
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (u j : Nat) :
    coefficient k R u j≤18 :=
  existingSeamHeadCellBound (fullRow k R u)
    (existingSeamHeadEdge k R hk h u).1 j

private theorem actual_high_bit
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (u j : Nat) :
    highScan k R u j≤1 :=
  existingSeamHeadHighBound (fullRow k R u)
    (existingSeamHeadEdge k R hk h u).1
    (rightFrameAt u).highIn j (existingSeamHeadFrameHigh u)

private theorem actual_low_recurrence
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (u j : Nat) (_hj0 : 7≤j) (hj1 : j≤11) :
    lowScan k R u (j+1)=(coefficient k R u j+lowScan k R u j)/10 :=
  existingSeamHeadLowSucc (fullRow k R u) (rightFrameAt u).lowIn j
    (by rw [existingSeamHeadLength k R hk h]; omega)

private theorem actual_high_recurrence
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (u j : Nat) (_hj0 : 7≤j) (hj1 : j≤11) :
    highScan k R u j=(coefficient k R u j+highScan k R u (j+1))/10 :=
  existingSeamHeadHighSucc (fullRow k R u) (rightFrameAt u).highIn j
    (by rw [existingSeamHeadLength k R hk h]; omega)

private theorem actual_uncropped_step
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (u : Nat)
    (hu : (8≤u ∧ u≤14) ∨ (16≤u ∧ u≤21))
    (j : Nat) (hj0 : 7≤j) (hj1 : j≤11) :
    coefficient k R (u+1) j=
      if u%2=0 then
        (coefficient k R u j+lowScan k R u j)%10+
        (coefficient k R u (j-1)+highScan k R u j)%10
      else
        (coefficient k R u j+lowScan k R u j)%10+
        (coefficient k R u j+highScan k R u (j+1))%10 := by
  have cases : u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨ u=14 ∨
      u=16 ∨ u=17 ∨ u=18 ∨ u=19 ∨ u=20 ∨ u=21 := by omega
  have crop : (rightFrameAt u).targetLeft.length=0 := by
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have edge := right_cap_interior_step u j
    (fullRow k R u) (fullRow k R (u+1))
    (existingSeamHeadEdge k R hk h u)
    (by omega)
    (by rw [existingSeamHeadLength k R hk h]; omega)
    (by rw [crop]; omega)
    (by rw [crop,Nat.sub_zero,existingSeamHeadLength k R hk h]; omega)
  simpa only [coefficient,lowScan,highScan,cell,crop,Nat.sub_zero] using edge

private theorem actual_cropped_step
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (u : Nat) (hu : u=15 ∨ u=22)
    (j : Nat) (hj0 : 7≤j) (hj1 : j≤11) :
    coefficient k R (u+1) (j-1)=
      if u%2=0 then
        (coefficient k R u j+lowScan k R u j)%10+
        (coefficient k R u (j-1)+highScan k R u j)%10
      else
        (coefficient k R u j+lowScan k R u j)%10+
        (coefficient k R u j+highScan k R u (j+1))%10 := by
  have crop : (rightFrameAt u).targetLeft.length=1 := by
    rcases hu with rfl | rfl <;> rfl
  have edge := right_cap_interior_step u j
    (fullRow k R u) (fullRow k R (u+1))
    (existingSeamHeadEdge k R hk h u)
    (by omega)
    (by rw [existingSeamHeadLength k R hk h]; omega)
    (by rw [crop]; omega)
    (by rw [crop,existingSeamHeadLength k R hk h]; omega)
  simpa only [coefficient,lowScan,highScan,cell,crop] using edge

private theorem actual_quad_step
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (u : Nat) (hu0 : 8≤u) (hu1 : u≤14) :
    rowOf (coefficient k R) (u+1)=
      rowStep (u%2) 0 (u%2) (rowOf (coefficient k R) u) (highScan k R u 12) := by
  have cases : u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨ u=14 := by omega
  have inlet : lowScan k R u 8=u%2 := by
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have edge := row_step_transport (coefficient k R) (lowScan k R) (highScan k R)
    u (u%2) (u%2)
    (fun j hj0 hj1 => actual_low_recurrence k R hk h hw u j (by omega) hj1)
    (fun j hj0 hj1 => actual_high_recurrence k R hk h hw u j (by omega) hj1)
    inlet
    (fun j hj0 hj1 => actual_uncropped_step k R hk h hw u
      (Or.inl ⟨hu0,hu1⟩) j (by omega) hj1)
  by_cases hp : u%2=0
  · have evenCases : u=8 ∨ u=10 ∨ u=12 ∨ u=14 := by omega
    have bulk : coefficient k R u 7=0 := by
      rcases evenCases with rfl | rfl | rfl | rfl <;> rfl
    rw [bulk] at edge
    exact edge
  · simpa only [rowStep,hp,ite_false] using edge

private theorem actual_triple_step
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (u : Nat) (hu0 : 16≤u) (hu1 : u≤21) :
    tripleOf (coefficient k R) (u+1)=
      tripleStep (u%2) 16 (1-u%2) (tripleOf (coefficient k R) u)
        (highScan k R u 11) := by
  have cases : u=16 ∨ u=17 ∨ u=18 ∨ u=19 ∨ u=20 ∨ u=21 := by omega
  have inlet : lowScan k R u 8=1-u%2 := by
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have edge := triple_step_transport (coefficient k R) (lowScan k R) (highScan k R)
    u (u%2) (1-u%2)
    (fun j hj0 hj1 => actual_low_recurrence k R hk h hw u j (by omega) (by omega))
    (fun j hj0 hj1 => actual_high_recurrence k R hk h hw u j (by omega) (by omega))
    inlet
    (fun j hj0 hj1 => actual_uncropped_step k R hk h hw u
      (Or.inr ⟨hu0,hu1⟩) j (by omega) (by omega))
  by_cases hp : u%2=0
  · have evenCases : u=16 ∨ u=18 ∨ u=20 := by omega
    have bulk : coefficient k R u 7=16 := by
      rcases evenCases with rfl | rfl | rfl <;> rfl
    rw [bulk] at edge
    exact edge
  · simpa only [tripleStep,hp,ite_false] using edge

private theorem actual_fifteen_step
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) :
    tripleOf (coefficient k R) 16=
      cropThree (rowOf (coefficient k R) 15) 1 (highScan k R 15 12) := by
  have edge := crop_transport (coefficient k R) (lowScan k R) (highScan k R)
    15 1
    (fun j hj0 hj1 => actual_low_recurrence k R hk h hw 15 j (by omega) hj1)
    (fun j hj0 hj1 => actual_high_recurrence k R hk h hw 15 j (by omega) hj1)
    (by rfl)
    (fun j hj0 hj1 => by
      have e := actual_cropped_step k R hk h hw 15 (Or.inl rfl)
        j (by omega) hj1
      simpa only [show ¬15%2=0 by decide,ite_false] using e)
  exact edge

private theorem zero_bulk_scan (r : Nat) (hr : r≤1)
    (he : 0=(10+0)%10+(10+r)%10) : r=0 := by omega

private theorem one_bulk_scan (r : Nat) (hr : r≤1)
    (he : 16=(7+1)%10+(7+r)%10) : r=1 := by omega

private theorem actual_early_guard
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (u : Nat) (hu0 : 8≤u) (hu1 : u≤14) :
    earlyGuard u (rowOf (coefficient k R) u) (highScan k R u 12)=true := by
  simp only [earlyGuard,decide_eq_true_eq]
  by_cases hp : u%2=0
  · exact Or.inl hp
  · have cases : u=9 ∨ u=11 ∨ u=13 := by omega
    have bulk : coefficient k R u 7=10 := by
      rcases cases with rfl | rfl | rfl <;> rfl
    have inlet : lowScan k R u 7=0 := by
      rcases cases with rfl | rfl | rfl <;> rfl
    have target : coefficient k R (u+1) 7=0 := by
      rcases cases with rfl | rfl | rfl <;> rfl
    have edge := actual_uncropped_step k R hk h hw u (Or.inl ⟨hu0,hu1⟩)
      7 (by decide) (by decide)
    rw [if_neg hp,bulk,inlet,target] at edge
    have hz : highScan k R u 8=0 :=
      zero_bulk_scan (highScan k R u 8) (actual_high_bit k R hk h u 8) edge
    have chain := (high_chain (coefficient k R) (highScan k R) u
      (fun j hj0 hj1 => actual_high_recurrence k R hk h hw u j (by omega) hj1)).1
    exact Or.inr (chain.symm.trans hz)

private theorem actual_fifteen_guard
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) :
    cropFifteen (rowOf (coefficient k R) 15) (highScan k R 15 12)=true := by
  have bulk : coefficient k R 15 7=10 := rfl
  have inlet : lowScan k R 15 7=0 := rfl
  have target : coefficient k R 16 6=0 := rfl
  have edge7 := actual_cropped_step k R hk h hw 15 (Or.inl rfl)
    7 (by decide) (by decide)
  change coefficient k R 16 6=
    (coefficient k R 15 7+lowScan k R 15 7)%10+
    (coefficient k R 15 7+highScan k R 15 8)%10 at edge7
  rw [bulk,inlet,target] at edge7
  have hz : highScan k R 15 8=0 :=
    zero_bulk_scan (highScan k R 15 8) (actual_high_bit k R hk h 15 8) edge7
  have chain := high_chain (coefficient k R) (highScan k R) 15
    (fun j hj0 hj1 => actual_high_recurrence k R hk h hw 15 j (by omega) hj1)
  have edge8 := actual_cropped_step k R hk h hw 15 (Or.inl rfl)
    8 (by decide) (by decide)
  change coefficient k R 16 7=
    (coefficient k R 15 8+lowScan k R 15 8)%10+
    (coefficient k R 15 8+highScan k R 15 9)%10 at edge8
  have inlet8 : lowScan k R 15 8=1 := rfl
  have target7 : coefficient k R 16 7=16 := rfl
  rw [inlet8,target7,chain.2.1] at edge8
  simp only [cropFifteen,decide_eq_true_eq]
  exact ⟨chain.1.symm.trans hz,edge8.symm⟩

private theorem actual_late_guard
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (u : Nat) (hu0 : 16≤u) (hu1 : u≤21) :
    lateGuard u (tripleOf (coefficient k R) u) (highScan k R u 11)=true := by
  simp only [lateGuard,decide_eq_true_eq]
  by_cases hp : u%2=0
  · exact Or.inl hp
  · have cases : u=17 ∨ u=19 ∨ u=21 := by omega
    have bulk : coefficient k R u 7=7 := by
      rcases cases with rfl | rfl | rfl <;> rfl
    have inlet : lowScan k R u 7=1 := by
      rcases cases with rfl | rfl | rfl <;> rfl
    have target : coefficient k R (u+1) 7=16 := by
      rcases cases with rfl | rfl | rfl <;> rfl
    have edge := actual_uncropped_step k R hk h hw u (Or.inr ⟨hu0,hu1⟩)
      7 (by decide) (by decide)
    rw [if_neg hp,bulk,inlet,target] at edge
    have ho : highScan k R u 8=1 :=
      one_bulk_scan (highScan k R u 8) (actual_high_bit k R hk h u 8) edge
    have chain := (triple_high_chain (coefficient k R) (highScan k R) u
      (fun j hj0 hj1 => actual_high_recurrence k R hk h hw u j (by omega) (by omega))).1
    exact Or.inr (chain.symm.trans ho)

private theorem actual_twenty_two_guard
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) :
    cropTwentyTwo (tripleOf (coefficient k R) 22) (highScan k R 22 11)=true := by
  have edge := actual_cropped_step k R hk h hw 22 (Or.inr rfl)
    8 (by decide) (by decide)
  change coefficient k R 23 7=
    (coefficient k R 22 8+lowScan k R 22 8)%10+
    (coefficient k R 22 7+highScan k R 22 8)%10 at edge
  have inlet : lowScan k R 22 8=1 := rfl
  have bulk : coefficient k R 22 7=16 := rfl
  have target : coefficient k R 23 7=12 := rfl
  have chain := (triple_high_chain (coefficient k R) (highScan k R) 22
    (fun j hj0 hj1 => actual_high_recurrence k R hk h hw 22 j (by omega) (by omega))).1
  rw [inlet,bulk,target,chain] at edge
  simp only [cropTwentyTwo,decide_eq_true_eq]
  exact edge.symm

private theorem actual_late_survives
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (fuel u : Nat) (hu : 16≤u) (hend : u+fuel=22) :
    lateSurvives fuel u (tripleOf (coefficient k R) u)=true := by
  induction fuel generalizing u with
  | zero =>
    have heq : u=22 := by omega
    subst u
    have guard := actual_twenty_two_guard k R hk h hw
    have bit := actual_high_bit k R hk h 22 11
    have cases : highScan k R 22 11=0 ∨ highScan k R 22 11=1 := by omega
    rcases cases with hz | ho
    · rw [hz] at guard
      simp only [lateSurvives,Bool.or_eq_true]
      exact Or.inl guard
    · rw [ho] at guard
      simp only [lateSurvives,Bool.or_eq_true]
      exact Or.inr guard
  | succ fuel ih =>
    have hu21 : u≤21 := by omega
    have guard := actual_late_guard k R hk h hw u hu hu21
    have edge := actual_triple_step k R hk h hw u hu hu21
    have rest := ih (u+1) (by omega) (by omega)
    rw [edge] at rest
    have bit := actual_high_bit k R hk h u 11
    have cases : highScan k R u 11=0 ∨ highScan k R u 11=1 := by omega
    rcases cases with hz | ho
    · rw [hz] at guard rest
      simp only [lateSurvives,Bool.or_eq_true,Bool.and_eq_true]
      exact Or.inl ⟨guard,rest⟩
    · rw [ho] at guard rest
      simp only [lateSurvives,Bool.or_eq_true,Bool.and_eq_true]
      exact Or.inr ⟨guard,rest⟩

private theorem actual_early_survives
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (fuel u : Nat) (hu : 8≤u) (hend : u+fuel=15) :
    earlySurvives fuel u (rowOf (coefficient k R) u)=true := by
  induction fuel generalizing u with
  | zero =>
    have heq : u=15 := by omega
    subst u
    have guard := actual_fifteen_guard k R hk h hw
    have edge := actual_fifteen_step k R hk h hw
    have rest := actual_late_survives k R hk h hw 6 16 (by decide) (by decide)
    rw [edge] at rest
    have bit := actual_high_bit k R hk h 15 12
    have cases : highScan k R 15 12=0 ∨ highScan k R 15 12=1 := by omega
    rcases cases with hz | ho
    · rw [hz] at guard rest
      simp only [earlySurvives,Bool.or_eq_true,Bool.and_eq_true]
      exact Or.inl ⟨guard,rest⟩
    · rw [ho] at guard rest
      simp only [earlySurvives,Bool.or_eq_true,Bool.and_eq_true]
      exact Or.inr ⟨guard,rest⟩
  | succ fuel ih =>
    have hu14 : u≤14 := by omega
    have guard := actual_early_guard k R hk h hw u hu hu14
    have edge := actual_quad_step k R hk h hw u hu hu14
    have rest := ih (u+1) (by omega) (by omega)
    rw [edge] at rest
    have bit := actual_high_bit k R hk h u 12
    have cases : highScan k R u 12=0 ∨ highScan k R u 12=1 := by omega
    rcases cases with hz | ho
    · rw [hz] at guard rest
      simp only [earlySurvives,Bool.or_eq_true,Bool.and_eq_true]
      exact Or.inl ⟨guard,rest⟩
    · rw [ho] at guard rest
      simp only [earlySurvives,Bool.or_eq_true,Bool.and_eq_true]
      exact Or.inr ⟨guard,rest⟩

private theorem nine_output_zero (l r : Nat) (hl : l≤1) (hr : r≤1)
    (he : 18=(9+l)%10+(9+r)%10) : l=0 ∧ r=0 := by omega

private theorem double_small_output (m e b : Nat) (hsmall : m+e≤9)
    (he : b=(m+e)%10+m%10) : b=2*m+e := by omega

private theorem actual_early_projection
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (hnine : cell (fullRow k R 7) 11=9)
    (hlow : lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 11=0)
    (hnext : cell (fullRow k R 8) 10=18) :
    1≤coefficient k R 7 9 ∧ coefficient k R 7 9≤9 ∧
    coefficient k R 7 10≤9 ∧
    coefficient k R 7 10+(coefficient k R 7 9+1)/10≤9 ∧
    coefficient k R 7 9≤coefficient k R 7 10+1 ∧
    rowOf (coefficient k R) 8=
      entrySeed (coefficient k R 7 9) (coefficient k R 7 10)
        (coefficient k R 8 11) := by
  let A := coefficient k R
  let L := lowScan k R
  let H := highScan k R
  change A 7 11=9 at hnine
  change L 7 11=0 at hlow
  change A 8 10=18 at hnext
  have update11 := existingNineEntrySevenStep k R hk h 11 (by decide) (by omega)
  change A 8 10=(A 7 11+L 7 11)%10+(A 7 11+H 7 12)%10 at update11
  rw [hnine,hlow,hnext] at update11
  have h712 : H 7 12=0 :=
    (nine_output_zero 0 (H 7 12) (by decide)
      (actual_high_bit k R hk h 7 12) update11).2
  have h711 : H 7 11=0 := by
    have step := actual_high_recurrence k R hk h hw 7 11 (by decide) (by decide)
    change H 7 11=(A 7 11+H 7 12)/10 at step
    rw [hnine,h712] at step
    exact step
  have msmallLow : A 7 10+L 7 10≤9 := by
    have step := actual_low_recurrence k R hk h hw 7 10 (by decide) (by decide)
    change L 7 11=(A 7 10+L 7 10)/10 at step
    rw [hlow] at step
    omega
  have msmall : A 7 10≤9 := by omega
  have h710 : H 7 10=0 := by
    have step := actual_high_recurrence k R hk h hw 7 10 (by decide) (by decide)
    change H 7 10=(A 7 10+H 7 11)/10 at step
    rw [h711] at step
    omega
  rcases existingNineEntryHeadEquations k R hk h (by omega) with
    ⟨ypos,yle,_yh,head⟩
  change 1≤A 7 9 at ypos
  change A 7 9≤9 at yle
  change A 8 8=(A 7 9+1)%10+(A 7 9+H 7 10)%10 at head
  have ymod : A 7 9%10=A 7 9 := Nat.mod_eq_of_lt (by omega)
  rw [h710,Nat.add_zero,ymod] at head
  have clamp := returning_phase_six_zero_first_cap k R hk h (by omega)
  change A 6 8=0 ∧ A 7 8=10 ∧ H 7 9=0 at clamp
  have low78 : L 7 8=0 := rfl
  have l79 : L 7 9=1 := by
    have step := actual_low_recurrence k R hk h hw 7 8 (by decide) (by decide)
    change L 7 9=(A 7 8+L 7 8)/10 at step
    rw [clamp.2.1,low78] at step
    exact step
  have l710 : L 7 10=(A 7 9+1)/10 := by
    have step := actual_low_recurrence k R hk h hw 7 9 (by decide) (by decide)
    change L 7 10=(A 7 9+L 7 9)/10 at step
    rw [l79] at step
    exact step
  have msmallEntry : A 7 10+(A 7 9+1)/10≤9 := by
    rw [←l710]
    exact msmallLow
  have update10 := existingNineEntrySevenStep k R hk h 10 (by decide) (by omega)
  change A 8 9=(A 7 10+L 7 10)%10+(A 7 10+H 7 11)%10 at update10
  rw [l710,h711,Nat.add_zero] at update10
  have second : A 8 9=2*A 7 10+(A 7 9+1)/10 :=
    double_small_output (A 7 10) ((A 7 9+1)/10) (A 8 9) msmallEntry update10
  have low68 : L 6 8=1 := rfl
  have l69 : L 6 9=0 := by
    have step := actual_low_recurrence k R hk h hw 6 8 (by decide) (by decide)
    change L 6 9=(A 6 8+L 6 8)/10 at step
    rw [clamp.1,low68] at step
    exact step
  have l610 : L 6 10=A 6 9/10 := by
    have step := actual_low_recurrence k R hk h hw 6 9 (by decide) (by decide)
    change L 6 10=(A 6 9+L 6 9)/10 at step
    rw [l69,Nat.add_zero] at step
    exact step
  have h610 : H 6 10=(A 6 10+H 6 11)/10 :=
    actual_high_recurrence k R hk h hw 6 10 (by decide) (by decide)
  have h69 : H 6 9=(A 6 9+H 6 10)/10 :=
    actual_high_recurrence k R hk h hw 6 9 (by decide) (by decide)
  have update9 := existingNineEntrySecondStep k R hk h (by omega)
    6 (by decide) (by decide)
  change A 7 9=(A 6 9+L 6 9)%10+(A 6 8+H 6 9)%10 at update9
  rw [l69,clamp.1,Nat.add_zero,Nat.zero_add] at update9
  have h69small : H 6 9<10 := by
    have bit := actual_high_bit k R hk h 6 9
    change H 6 9≤1 at bit
    omega
  rw [Nat.mod_eq_of_lt h69small,h69,h610] at update9
  have update6 := right_cap_interior_step 6 10
    (fullRow k R 6) (fullRow k R 7)
    (existingSeamHeadEdge k R hk h 6)
    (by decide)
    (by rw [existingSeamHeadLength k R hk h]; omega)
    (by decide)
    (by change 10<(fullRow k R 7).length
        rw [existingSeamHeadLength k R hk h]
        omega)
  change A 7 10=(A 6 10+L 6 10)%10+(A 6 9+H 6 10)%10 at update6
  rw [l610,h610] at update6
  have gap : A 7 9≤A 7 10+1 :=
    even_six_gap (A 6 9) (A 6 10) (H 6 11) (A 7 9) (A 7 10)
      (actual_coefficient_bound k R hk h 6 9)
      (actual_coefficient_bound k R hk h 6 10)
      (actual_high_bit k R hk h 6 11) yle update9 update6
  refine ⟨ypos,yle,msmall,msmallEntry,gap,?_⟩
  change (A 8 8,A 8 9,A 8 10,A 8 11)=
    ((A 7 9+1)%10+A 7 9,2*A 7 10+(A 7 9+1)/10,18,A 8 11)
  exact Prod.ext head (Prod.ext second (Prod.ext hnext rfl))

theorem returning_phase_seven_nine_zero_low_eighteen_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (hnine : cell (fullRow k R 7) 11=9)
    (hlow : lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 11=0)
    (hnext : cell (fullRow k R 8) 10=18) : False := by
  rcases actual_early_projection k R hk h hw hnine hlow hnext with
    ⟨ypos,yle,msmall,small,gap,seed⟩
  have live := actual_early_survives k R hk h hw 7 8 (by decide) (by decide)
  rw [seed] at live
  have dead := entry_impossible
    (coefficient k R 7 9) (coefficient k R 7 10) (coefficient k R 8 11)
    ypos yle msmall (actual_coefficient_bound k R hk h 8 11) small gap
  rw [dead] at live
  cases live

theorem returning_phase_seven_nine_eighteen_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (hnine : cell (fullRow k R 7) 11=9)
    (hnext : cell (fullRow k R 8) 10=18) : False := by
  have lowbit : lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 11≤1 :=
    existingNineEntryLowBound (fullRow k R 7)
      (existingSeamHeadEdge k R hk h 7).1 (rightFrameAt 7).lowIn 11 (by decide)
  have highbit := actual_high_bit k R hk h 7 12
  change highAt (fullRow k R 7) (rightFrameAt 7).highIn 12≤1 at highbit
  have edge := existingNineEntrySevenStep k R hk h 11 (by decide) (by omega)
  change cell (fullRow k R 8) 10=
    (cell (fullRow k R 7) 11+
      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 11)%10+
    (cell (fullRow k R 7) 11+
      highAt (fullRow k R 7) (rightFrameAt 7).highIn 12)%10 at edge
  rw [hnine,hnext] at edge
  have inlets := nine_output_zero
    (lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 11)
    (highAt (fullRow k R 7) (rightFrameAt 7).highIn 12) lowbit highbit edge
  exact returning_phase_seven_nine_zero_low_eighteen_impossible
    k R hk h hw hnine inlets.1 hnext

#print axioms returning_phase_seven_nine_zero_low_eighteen_impossible
#print axioms returning_phase_seven_nine_eighteen_impossible
end NeutralNineCap.EightBulkPhaseSevenNineEntryExclusion
