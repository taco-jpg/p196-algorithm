import P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions

/-!
SOURCE ONLY, UNCOMPILED.
Two exact phase-eight prefixes are incompatible with one SAME positive
304*k return of width at least four. The proof uses the genuine full-row
crops at15,22,30,37 and actual shared low/high scans throughout.
Only accepted Heads and its accepted import closure are dependencies.
The pending phase-seven-nine profile and composition modules are not imported.
The finite certificates are factored at phases16,23,31; no old full seed
table is enumerated again. Projected states do not assert realizability.
-/
namespace NeutralNineCap.EightBulkPhaseEightCropThirtySevenExclusion

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000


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

private abbrev Pair := Nat × Nat

private def tripleFrontier : List Triple :=
  [(5,1,9),
   (5,2,0),
   (5,2,1),
   (5,2,2),
   (5,2,3),
   (5,2,4),
   (5,2,5),
   (5,2,6),
   (5,6,11),
   (5,6,12),
   (5,6,13),
   (5,6,14),
   (5,6,15),
   (5,6,16),
   (5,7,17),
   (5,7,18),
   (5,7,9),
   (5,8,0),
   (5,8,1),
   (5,8,2),
   (5,4,1),
   (5,4,2),
   (5,4,3),
   (5,4,4),
   (5,4,5),
   (5,4,6),
   (5,4,7),
   (5,4,8)]

private def pairFrontier : List Pair :=
  [(5,0),
   (5,1),
   (5,2),
   (5,3),
   (5,4),
   (5,5),
   (5,6),
   (8,11),
   (8,12),
   (8,13),
   (9,4),
   (9,5),
   (9,6),
   (9,7),
   (9,8),
   (9,9),
   (9,10),
   (9,11),
   (9,12),
   (11,8),
   (11,9),
   (11,10),
   (11,11),
   (11,12),
   (11,13),
   (12,15),
   (12,16),
   (12,17),
   (13,8),
   (13,9),
   (13,10)]

private def cropPairTwentyTwo (q : Triple) (tail : Nat) : Pair :=
  ((q.2.1+triLow1 q 1)%10+(q.1+triHigh1 q tail)%10,
   (q.2.2+triLow2 q 1)%10+(q.2.1+triHigh2 q tail)%10)

private def pairHigh1 (q : Pair) (tail : Nat) : Nat := (q.2+tail)/10
private def pairHigh0 (q : Pair) (tail : Nat) : Nat := (q.1+pairHigh1 q tail)/10
private def pairLow1 (q : Pair) (inlet : Nat) : Nat := (q.1+inlet)/10

private def pairStep (parity bulk inlet : Nat) (q : Pair) (tail : Nat) : Pair :=
  if parity=0 then
    ((q.1+inlet)%10+(bulk+pairHigh0 q tail)%10,
     (q.2+pairLow1 q inlet)%10+(q.1+pairHigh1 q tail)%10)
  else
    ((q.1+inlet)%10+(q.1+pairHigh1 q tail)%10,
     (q.2+pairLow1 q inlet)%10+(q.2+tail)%10)

private def pairGuard (u : Nat) (q : Pair) (tail : Nat) : Bool :=
  decide (u%2=0 ∨ pairHigh0 q tail=1)

private def cropThirty (q : Pair) (tail : Nat) : Bool :=
  decide (q.1%10+(5+pairHigh0 q tail)%10=13)

private def cropSingleThirty (q : Pair) (tail : Nat) : Nat :=
  (q.2+pairLow1 q 0)%10+(q.1+pairHigh1 q tail)%10

private def earlyAllows : Nat → Nat → Row → Bool
  | 0, _, q =>
      ((!cropFifteen q 0) || decide (cropThree q 1 0 ∈ tripleFrontier)) &&
      ((!cropFifteen q 1) || decide (cropThree q 1 1 ∈ tripleFrontier))
  | fuel+1, u, q =>
      ((!earlyGuard u q 0) ||
        earlyAllows fuel (u+1) (rowStep (u%2) 0 (u%2) q 0)) &&
      ((!earlyGuard u q 1) ||
        earlyAllows fuel (u+1) (rowStep (u%2) 0 (u%2) q 1))

private def middleAllows : Nat → Nat → Triple → Bool
  | 0, _, q =>
      ((!cropTwentyTwo q 0) || decide (cropPairTwentyTwo q 0 ∈ pairFrontier)) &&
      ((!cropTwentyTwo q 1) || decide (cropPairTwentyTwo q 1 ∈ pairFrontier))
  | fuel+1, u, q =>
      ((!lateGuard u q 0) ||
        middleAllows fuel (u+1) (tripleStep (u%2) 16 (1-u%2) q 0)) &&
      ((!lateGuard u q 1) ||
        middleAllows fuel (u+1) (tripleStep (u%2) 16 (1-u%2) q 1))

private def pairAllows : Nat → Nat → Pair → Bool
  | 0, _, q =>
      ((!cropThirty q 0) ||
        decide (8≤cropSingleThirty q 0 ∧ cropSingleThirty q 0≤10)) &&
      ((!cropThirty q 1) ||
        decide (8≤cropSingleThirty q 1 ∧ cropSingleThirty q 1≤10))
  | fuel+1, u, q =>
      ((!pairGuard u q 0) ||
        pairAllows fuel (u+1) (pairStep (u%2) 5 (u%2) q 0)) &&
      ((!pairGuard u q 1) ||
        pairAllows fuel (u+1) (pairStep (u%2) 5 (u%2) q 1))

private theorem early_fourteen_certificate :
    earlyAllows 7 8 (14,4,9,10)=true := by decide

private theorem early_three_certificate :
    earlyAllows 7 8 (3,13,9,14)=true := by decide

private theorem middle_certificate :
    tripleFrontier.all (fun q => middleAllows 6 16 q)=true := by decide

private theorem pair_certificate :
    pairFrontier.all (fun q => pairAllows 7 23 q)=true := by decide

private theorem odd_bound_certificate : ∀ x : Fin 11, ∀ t : Fin 2,
    8≤x.val → (x.val+t.val)/10=1 →
    (x.val+1)%10+(x.val+t.val)%10≤2 := by decide

private theorem even_bound_certificate : ∀ y : Fin 3, ∀ t : Fin 2,
    8≤y.val%10+(8+(y.val+t.val)/10)%10 ∧
    y.val%10+(8+(y.val+t.val)/10)%10≤10 := by decide

private theorem crop_thirty_seven_certificate : ∀ x : Fin 11, ∀ t : Fin 2,
    8≤x.val → (x.val+1)%10+(x.val+t.val)%10≠3 := by decide

private theorem implication_true {a b : Bool}
    (hab : ((!a) || b)=true) (ha : a=true) : b=true := by
  rw [ha] at hab
  exact hab

private theorem all_of_mem {α : Type} (f : α → Bool) (xs : List α)
    (a : α) (ha : a ∈ xs) (hall : xs.all f=true) : f a=true :=
  (List.all_eq_true.mp hall) a ha


private theorem actual_later_uncropped_step
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (u : Nat)
    (hu : (23≤u ∧ u≤29) ∨ (31≤u ∧ u≤36))
    (j : Nat) (hj0 : 7≤j) (hj1 : j≤11) :
    coefficient k R (u+1) j=
      if u%2=0 then
        (coefficient k R u j+lowScan k R u j)%10+
        (coefficient k R u (j-1)+highScan k R u j)%10
      else
        (coefficient k R u j+lowScan k R u j)%10+
        (coefficient k R u j+highScan k R u (j+1))%10 := by
  have cases : u=23 ∨ u=24 ∨ u=25 ∨ u=26 ∨ u=27 ∨ u=28 ∨ u=29 ∨
      u=31 ∨ u=32 ∨ u=33 ∨ u=34 ∨ u=35 ∨ u=36 := by omega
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

private theorem actual_later_cropped_step
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (u : Nat) (hu : u=30 ∨ u=37)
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

private def pairOf (A : Nat → Nat → Nat) (u : Nat) : Pair :=
  (A u 8,A u 9)

private theorem actual_twenty_two_step
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) :
    pairOf (coefficient k R) 23=
      cropPairTwentyTwo (tripleOf (coefficient k R) 22) (highScan k R 22 11) := by
  rcases triple_high_chain (coefficient k R) (highScan k R) 22
    (fun j hj0 hj1 => actual_high_recurrence k R hk h hw 22 j
      (by omega) (by omega)) with ⟨_h8,h9,h10⟩
  rcases triple_low_chain (coefficient k R) (lowScan k R) 22 1
    (fun j hj0 hj1 => actual_low_recurrence k R hk h hw 22 j
      (by omega) (by omega)) (by rfl) with ⟨l9,l10⟩
  have e9 := actual_cropped_step k R hk h hw 22 (Or.inr rfl)
    9 (by decide) (by decide)
  have e10 := actual_cropped_step k R hk h hw 22 (Or.inr rfl)
    10 (by decide) (by decide)
  change coefficient k R 23 8=
    (coefficient k R 22 9+lowScan k R 22 9)%10+
    (coefficient k R 22 8+highScan k R 22 9)%10 at e9
  change coefficient k R 23 9=
    (coefficient k R 22 10+lowScan k R 22 10)%10+
    (coefficient k R 22 9+highScan k R 22 10)%10 at e10
  simp only [pairOf,cropPairTwentyTwo,tripleOf]
  exact Prod.ext
    (by simpa only [l9,h9,tripleOf] using e9)
    (by simpa only [l10,h10,tripleOf] using e10)

private theorem pair_high_chain (A H : Nat → Nat → Nat) (u : Nat)
    (hs : ∀ j, 8≤j → j≤9 → H u j=(A u j+H u (j+1))/10) :
    H u 8=pairHigh0 (pairOf A u) (H u 10) ∧
    H u 9=pairHigh1 (pairOf A u) (H u 10) := by
  have h9 : H u 9=pairHigh1 (pairOf A u) (H u 10) :=
    hs 9 (by decide) (by decide)
  have h8 : H u 8=pairHigh0 (pairOf A u) (H u 10) := by
    have e := hs 8 (by decide) (by decide)
    change H u 8=(A u 8+H u 9)/10 at e
    rw [h9] at e
    exact e
  exact ⟨h8,h9⟩

private theorem pair_step_transport
    (A L H : Nat → Nat → Nat) (u parity inlet : Nat)
    (hlow : L u 9=(A u 8+L u 8)/10)
    (hhigh : ∀ j, 8≤j → j≤9 → H u j=(A u j+H u (j+1))/10)
    (hleft : L u 8=inlet)
    (hs : ∀ j, 8≤j → j≤9 →
      A (u+1) j=if parity=0 then
        (A u j+L u j)%10+(A u (j-1)+H u j)%10
      else (A u j+L u j)%10+(A u j+H u (j+1))%10) :
    pairOf A (u+1)=
      pairStep parity (A u 7) inlet (pairOf A u) (H u 10) := by
  rcases pair_high_chain A H u hhigh with ⟨h8,h9⟩
  have l9 : L u 9=pairLow1 (pairOf A u) inlet := by
    rw [hleft] at hlow
    exact hlow
  have s8 := hs 8 (by decide) (by decide)
  have s9 := hs 9 (by decide) (by decide)
  by_cases hp : parity=0
  · simp only [pairStep,hp,ite_true,pairOf]
    exact Prod.ext
      (by simpa only [hp,ite_true,hleft,h8,pairOf] using s8)
      (by simpa only [hp,ite_true,l9,h9,pairOf] using s9)
  · simp only [pairStep,hp,ite_false,pairOf]
    exact Prod.ext
      (by simpa only [hp,ite_false,hleft,h9,pairOf] using s8)
      (by simpa only [hp,ite_false,l9,pairOf] using s9)

private theorem actual_pair_step
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (u : Nat) (hu0 : 23≤u) (hu1 : u≤29) :
    pairOf (coefficient k R) (u+1)=
      pairStep (u%2) 5 (u%2) (pairOf (coefficient k R) u)
        (highScan k R u 10) := by
  have cases : u=23 ∨ u=24 ∨ u=25 ∨ u=26 ∨ u=27 ∨ u=28 ∨ u=29 := by omega
  have inlet : lowScan k R u 8=u%2 := by
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have edge := pair_step_transport (coefficient k R) (lowScan k R) (highScan k R)
    u (u%2) (u%2)
    (actual_low_recurrence k R hk h hw u 8 (by decide) (by decide))
    (fun j hj0 hj1 => actual_high_recurrence k R hk h hw u j
      (by omega) (by omega))
    inlet
    (fun j hj0 hj1 => actual_later_uncropped_step k R hk h hw u
      (Or.inl ⟨hu0,hu1⟩) j (by omega) (by omega))
  by_cases hp : u%2=0
  · have evens : u=24 ∨ u=26 ∨ u=28 := by omega
    have bulk : coefficient k R u 7=5 := by
      rcases evens with rfl | rfl | rfl <;> rfl
    rw [bulk] at edge
    exact edge
  · simpa only [pairStep,hp,ite_false] using edge

private theorem one_pair_bulk_scan (r : Nat) (hr : r≤1)
    (he : 5=(12+0)%10+(12+r)%10) : r=1 := by omega

private theorem actual_pair_guard
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (u : Nat) (hu0 : 23≤u) (hu1 : u≤29) :
    pairGuard u (pairOf (coefficient k R) u) (highScan k R u 10)=true := by
  simp only [pairGuard,decide_eq_true_eq]
  by_cases hp : u%2=0
  · exact Or.inl hp
  · have cases : u=23 ∨ u=25 ∨ u=27 ∨ u=29 := by omega
    have bulk : coefficient k R u 7=12 := by
      rcases cases with rfl | rfl | rfl | rfl <;> rfl
    have inlet : lowScan k R u 7=0 := by
      rcases cases with rfl | rfl | rfl | rfl <;> rfl
    have target : coefficient k R (u+1) 7=5 := by
      rcases cases with rfl | rfl | rfl | rfl <;> rfl
    have edge := actual_later_uncropped_step k R hk h hw u
      (Or.inl ⟨hu0,hu1⟩) 7 (by decide) (by decide)
    rw [if_neg hp,bulk,inlet,target] at edge
    have one := one_pair_bulk_scan (highScan k R u 8)
      (actual_high_bit k R hk h u 8) edge
    have chain := (pair_high_chain (coefficient k R) (highScan k R) u
      (fun j hj0 hj1 => actual_high_recurrence k R hk h hw u j
        (by omega) (by omega))).1
    exact Or.inr (chain.symm.trans one)

private theorem actual_thirty_guard
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) :
    cropThirty (pairOf (coefficient k R) 30) (highScan k R 30 10)=true := by
  have edge := actual_later_cropped_step k R hk h hw 30 (Or.inl rfl)
    8 (by decide) (by decide)
  change coefficient k R 31 7=
    (coefficient k R 30 8+lowScan k R 30 8)%10+
    (coefficient k R 30 7+highScan k R 30 8)%10 at edge
  have inlet : lowScan k R 30 8=0 := rfl
  have bulk : coefficient k R 30 7=5 := rfl
  have target : coefficient k R 31 7=13 := rfl
  have chain := (pair_high_chain (coefficient k R) (highScan k R) 30
    (fun j hj0 hj1 => actual_high_recurrence k R hk h hw 30 j
      (by omega) (by omega))).1
  rw [inlet,bulk,target,chain,Nat.add_zero] at edge
  simp only [cropThirty,decide_eq_true_eq]
  exact edge.symm

private theorem actual_thirty_step
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) :
    coefficient k R 31 8=
      cropSingleThirty (pairOf (coefficient k R) 30) (highScan k R 30 10) := by
  have edge := actual_later_cropped_step k R hk h hw 30 (Or.inl rfl)
    9 (by decide) (by decide)
  change coefficient k R 31 8=
    (coefficient k R 30 9+lowScan k R 30 9)%10+
    (coefficient k R 30 8+highScan k R 30 9)%10 at edge
  have inlet : lowScan k R 30 8=0 := rfl
  have low9 : lowScan k R 30 9=pairLow1 (pairOf (coefficient k R) 30) 0 := by
    have e := actual_low_recurrence k R hk h hw 30 8 (by decide) (by decide)
    rw [inlet] at e
    exact e
  have high9 := (pair_high_chain (coefficient k R) (highScan k R) 30
    (fun j hj0 hj1 => actual_high_recurrence k R hk h hw 30 j
      (by omega) (by omega))).2
  simpa only [cropSingleThirty,pairOf,low9,high9] using edge


private theorem choose_actual (G B : Nat → Bool) (t : Nat) (ht : t≤1)
    (hall : (((!G 0) || B 0) && ((!G 1) || B 1))=true)
    (hg : G t=true) : B t=true := by
  have cases : t=0 ∨ t=1 := by omega
  rcases cases with rfl | rfl
  · exact implication_true (Bool.and_eq_true.mp hall).1 hg
  · exact implication_true (Bool.and_eq_true.mp hall).2 hg

private theorem actual_early_frontier
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (fuel u : Nat) (hu : 8≤u) (hend : u+fuel=15)
    (hall : earlyAllows fuel u (rowOf (coefficient k R) u)=true) :
    tripleOf (coefficient k R) 16 ∈ tripleFrontier := by
  induction fuel generalizing u with
  | zero =>
    have heq : u=15 := by omega
    subst u
    have guard := actual_fifteen_guard k R hk h hw
    have out := choose_actual
      (cropFifteen (rowOf (coefficient k R) 15))
      (fun t => decide (cropThree (rowOf (coefficient k R) 15) 1 t ∈ tripleFrontier))
      (highScan k R 15 12) (actual_high_bit k R hk h 15 12) hall guard
    have member := of_decide_eq_true out
    have edge := actual_fifteen_step k R hk h hw
    simpa only [edge] using member
  | succ fuel ih =>
    have hu14 : u≤14 := by omega
    have guard := actual_early_guard k R hk h hw u hu hu14
    have out := choose_actual
      (earlyGuard u (rowOf (coefficient k R) u))
      (fun t => earlyAllows fuel (u+1)
        (rowStep (u%2) 0 (u%2) (rowOf (coefficient k R) u) t))
      (highScan k R u 12) (actual_high_bit k R hk h u 12) hall guard
    have edge := actual_quad_step k R hk h hw u hu hu14
    apply ih (u+1) (by omega) (by omega)
    simpa only [edge] using out

private theorem actual_middle_frontier
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (fuel u : Nat) (hu : 16≤u) (hend : u+fuel=22)
    (hall : middleAllows fuel u (tripleOf (coefficient k R) u)=true) :
    pairOf (coefficient k R) 23 ∈ pairFrontier := by
  induction fuel generalizing u with
  | zero =>
    have heq : u=22 := by omega
    subst u
    have guard := actual_twenty_two_guard k R hk h hw
    have out := choose_actual
      (cropTwentyTwo (tripleOf (coefficient k R) 22))
      (fun t => decide (cropPairTwentyTwo (tripleOf (coefficient k R) 22) t ∈ pairFrontier))
      (highScan k R 22 11) (actual_high_bit k R hk h 22 11) hall guard
    have member := of_decide_eq_true out
    have edge := actual_twenty_two_step k R hk h hw
    simpa only [edge] using member
  | succ fuel ih =>
    have hu21 : u≤21 := by omega
    have guard := actual_late_guard k R hk h hw u hu hu21
    have out := choose_actual
      (lateGuard u (tripleOf (coefficient k R) u))
      (fun t => middleAllows fuel (u+1)
        (tripleStep (u%2) 16 (1-u%2) (tripleOf (coefficient k R) u) t))
      (highScan k R u 11) (actual_high_bit k R hk h u 11) hall guard
    have edge := actual_triple_step k R hk h hw u hu hu21
    apply ih (u+1) (by omega) (by omega)
    simpa only [edge] using out

private theorem actual_pair_frontier
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (fuel u : Nat) (hu : 23≤u) (hend : u+fuel=30)
    (hall : pairAllows fuel u (pairOf (coefficient k R) u)=true) :
    8≤coefficient k R 31 8 ∧ coefficient k R 31 8≤10 := by
  induction fuel generalizing u with
  | zero =>
    have heq : u=30 := by omega
    subst u
    have guard := actual_thirty_guard k R hk h hw
    have out := choose_actual
      (cropThirty (pairOf (coefficient k R) 30))
      (fun t => decide
        (8≤cropSingleThirty (pairOf (coefficient k R) 30) t ∧
          cropSingleThirty (pairOf (coefficient k R) 30) t≤10))
      (highScan k R 30 10) (actual_high_bit k R hk h 30 10) hall guard
    have bound := of_decide_eq_true out
    have edge := actual_thirty_step k R hk h hw
    simpa only [edge] using bound
  | succ fuel ih =>
    have hu29 : u≤29 := by omega
    have guard := actual_pair_guard k R hk h hw u hu hu29
    have out := choose_actual
      (pairGuard u (pairOf (coefficient k R) u))
      (fun t => pairAllows fuel (u+1)
        (pairStep (u%2) 5 (u%2) (pairOf (coefficient k R) u) t))
      (highScan k R u 10) (actual_high_bit k R hk h u 10) hall guard
    have edge := actual_pair_step k R hk h hw u hu hu29
    apply ih (u+1) (by omega) (by omega)
    simpa only [edge] using out


private theorem one_last_bulk_scan (r : Nat) (hr : r≤1)
    (he : 8=(13+1)%10+(13+r)%10) : r=1 := by omega

private theorem actual_last_pair
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (u : Nat) (hu : u=31 ∨ u=33 ∨ u=35)
    (hx0 : 8≤coefficient k R u 8) (hx1 : coefficient k R u 8≤10) :
    8≤coefficient k R (u+2) 8 ∧ coefficient k R (u+2) 8≤10 := by
  have hu0 : 31≤u := by omega
  have hu1 : u≤36 := by omega
  have hp : ¬u%2=0 := by omega
  have bulk : coefficient k R u 7=13 := by
    rcases hu with rfl | rfl | rfl <;> rfl
  have inlet7 : lowScan k R u 7=1 := by
    rcases hu with rfl | rfl | rfl <;> rfl
  have target7 : coefficient k R (u+1) 7=8 := by
    rcases hu with rfl | rfl | rfl <;> rfl
  have edge7 := actual_later_uncropped_step k R hk h hw u
    (Or.inr ⟨hu0,hu1⟩) 7 (by decide) (by decide)
  rw [if_neg hp,bulk,inlet7,target7] at edge7
  have high8 := one_last_bulk_scan (highScan k R u 8)
    (actual_high_bit k R hk h u 8) edge7
  have carry := actual_high_recurrence k R hk h hw u 8 (by decide) (by decide)
  change highScan k R u 8=
    (coefficient k R u 8+highScan k R u 9)/10 at carry
  rw [high8] at carry
  have inlet8 : lowScan k R u 8=1 := by
    rcases hu with rfl | rfl | rfl <;> rfl
  have edge8 := actual_later_uncropped_step k R hk h hw u
    (Or.inr ⟨hu0,hu1⟩) 8 (by decide) (by decide)
  rw [if_neg hp,inlet8] at edge8
  let X : Fin 11 := ⟨coefficient k R u 8,by omega⟩
  let T : Fin 2 := ⟨highScan k R u 9,by
    have b := actual_high_bit k R hk h u 9
    omega⟩
  have small : coefficient k R (u+1) 8≤2 := by
    have b := odd_bound_certificate X T hx0 carry.symm
    simpa only [X,T,edge8] using b
  have even : (u+1)%2=0 := by omega
  have inletNext : lowScan k R (u+1) 8=0 := by
    rcases hu with rfl | rfl | rfl <;> rfl
  have bulkNext : coefficient k R (u+1) 7=8 := by
    rcases hu with rfl | rfl | rfl <;> rfl
  have highNext := actual_high_recurrence k R hk h hw (u+1)
    8 (by decide) (by decide)
  change highScan k R (u+1) 8=
    (coefficient k R (u+1) 8+highScan k R (u+1) 9)/10 at highNext
  have edgeNext := actual_later_uncropped_step k R hk h hw (u+1)
    (Or.inr ⟨by omega,by omega⟩) 8 (by decide) (by decide)
  rw [if_pos even,inletNext,bulkNext,highNext,Nat.add_zero] at edgeNext
  let Y : Fin 3 := ⟨coefficient k R (u+1) 8,by omega⟩
  let S : Fin 2 := ⟨highScan k R (u+1) 9,by
    have b := actual_high_bit k R hk h (u+1) 9
    omega⟩
  have bound := even_bound_certificate Y S
  simpa only [Y,S,edgeNext] using bound

private theorem actual_last_crop_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (hx0 : 8≤coefficient k R 37 8) (hx1 : coefficient k R 37 8≤10) : False := by
  have edge := actual_later_cropped_step k R hk h hw 37 (Or.inr rfl)
    8 (by decide) (by decide)
  change coefficient k R 38 7=
    (coefficient k R 37 8+lowScan k R 37 8)%10+
    (coefficient k R 37 8+highScan k R 37 9)%10 at edge
  have inlet : lowScan k R 37 8=1 := rfl
  have target : coefficient k R 38 7=3 := rfl
  rw [inlet,target] at edge
  let X : Fin 11 := ⟨coefficient k R 37 8,by omega⟩
  let T : Fin 2 := ⟨highScan k R 37 9,by
    have b := actual_high_bit k R hk h 37 9
    omega⟩
  exact crop_thirty_seven_certificate X T hx0 edge.symm

private theorem actual_exact_seed_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (hseed : rowOf (coefficient k R) 8=(14,4,9,10) ∨
      rowOf (coefficient k R) 8=(3,13,9,14)) : False := by
  have first : earlyAllows 7 8 (rowOf (coefficient k R) 8)=true := by
    rcases hseed with ha | hb
    · simpa only [ha] using early_fourteen_certificate
    · simpa only [hb] using early_three_certificate
  have at16 := actual_early_frontier k R hk h hw 7 8 (by decide) (by decide) first
  have middle := all_of_mem (fun q => middleAllows 6 16 q)
    tripleFrontier (tripleOf (coefficient k R) 16) at16 middle_certificate
  have at23 := actual_middle_frontier k R hk h hw 6 16
    (by decide) (by decide) middle
  have pairs := all_of_mem (fun q => pairAllows 7 23 q)
    pairFrontier (pairOf (coefficient k R) 23) at23 pair_certificate
  have at31 := actual_pair_frontier k R hk h hw 7 23
    (by decide) (by decide) pairs
  have at33 := actual_last_pair k R hk h hw 31 (Or.inl rfl) at31.1 at31.2
  have at35 := actual_last_pair k R hk h hw 33 (Or.inr (Or.inl rfl)) at33.1 at33.2
  have at37 := actual_last_pair k R hk h hw 35 (Or.inr (Or.inr rfl)) at35.1 at35.2
  exact actual_last_crop_impossible k R hk h hw at37.1 at37.2

theorem returning_phase_eight_fourteen_four_nine_ten_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (h0 : cell (fullRow k R 8) 8=14)
    (h1 : cell (fullRow k R 8) 9=4)
    (h2 : cell (fullRow k R 8) 10=9)
    (h3 : cell (fullRow k R 8) 11=10) : False := by
  apply actual_exact_seed_impossible k R hk h hw
  exact Or.inl (Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3)))

theorem returning_phase_eight_three_thirteen_nine_fourteen_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (h0 : cell (fullRow k R 8) 8=3)
    (h1 : cell (fullRow k R 8) 9=13)
    (h2 : cell (fullRow k R 8) 10=9)
    (h3 : cell (fullRow k R 8) 11=14) : False := by
  apply actual_exact_seed_impossible k R hk h hw
  exact Or.inr (Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3)))

#print axioms returning_phase_eight_fourteen_four_nine_ten_impossible
#print axioms returning_phase_eight_three_thirteen_nine_fourteen_impossible
end NeutralNineCap.EightBulkPhaseEightCropThirtySevenExclusion

