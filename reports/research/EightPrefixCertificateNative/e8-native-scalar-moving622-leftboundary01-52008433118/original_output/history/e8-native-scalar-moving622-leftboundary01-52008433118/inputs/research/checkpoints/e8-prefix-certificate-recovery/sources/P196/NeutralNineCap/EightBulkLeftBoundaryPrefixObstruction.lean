import P196.NeutralNineCap.EightBulkLocalColumns

/-!
SOURCE ONLY; uncompiled. A new fixed-LEFT-boundary consequence of the
accepted SAME-history LocalColumns equations. At Phase11, the first three
cap coefficients cannot be [4,5,10] in any positive304*k return.

The proof retains actual edges11,12,13, their zero crops, every actual
forward/reverse carry, and complete-row indices7 through11. It uses no
Phase8 suffix occurrence, no projected Accept witness, no additional
periodicity, and no pending mathematical module. No accepted theorem is
reproved. The original accepted dependency context is reused unchanged.
-/
namespace NeutralNineCap.EightBulkLeftBoundaryPrefixObstruction

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingLeftBoundaryPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))
macro "existingLeftBoundaryWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))
macro "existingLeftBoundaryHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))
macro "existingLeftBoundaryHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))
macro "existingLeftBoundaryLowSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_succ))

private theorem binary_high_one (a b c : Nat)
    (ha : 10<=a) (hA : a<=18) (hb : b<=1)
    (hc : c=(a+b)/10) : c=1 := by omega

/-- All coordinates are absolute complete-row indices. The fixed bulk
ends at7; the displayed Phase11 cap cells are8,9,10. Their actual scan
forces a Phase13 reverse inlet1 at8, contradicting the fixed bulk at
the true odd13 edge. -/
theorem returning_phase_eleven_first_three_not_4_5_10
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 3<=(R 0).length) :
    ¬(cell (fullRow k R 11) 8=4 ∧
      cell (fullRow k R 11) 9=5 ∧
      cell (fullRow k R 11) 10=10) := by
  rintro ⟨h4,h5,h10⟩
  let Q := fun u => fullRow k R u
  let A := fun u j => cell (Q u) j
  let L := fun u j => lowAt (Q u) (rightFrameAt u).lowIn j
  let H := fun u j => highAt (Q u) (rightFrameAt u).highIn j
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingLocalColumnEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=8+(R 0).length := by
    have hp := (existingLeftBoundaryPorts u).1
    have hr := existingLeftBoundaryWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hp,hr]
  have hH (u j : Nat) : H u j<=1 :=
    existingLeftBoundaryHighBound (Q u) (hedge u).1
      (rightFrameAt u).highIn j
      ((table_shape (u%76) (Nat.mod_lt _ (by decide))).highIn)
  have hhigh (u j : Nat) (hj : j<8+(R 0).length) :
      H u j=(A u j+H u (j+1))/10 :=
    existingLeftBoundaryHighSucc (Q u) (rightFrameAt u).highIn j
      (by rw [hlen]; exact hj)
  have hlow (u j : Nat) (hj : j<8+(R 0).length) :
      L u (j+1)=(A u j+L u j)/10 :=
    existingLeftBoundaryLowSucc (Q u) (rightFrameAt u).lowIn j
      (by rw [hlen]; exact hj)
  have a118 : A 11 8=4 := h4
  have a119 : A 11 9=5 := h5
  have a1110 : A 11 10=10 := h10
  have l118 : L 11 8=1 := rfl
  have l128 : L 12 8=0 := rfl
  have a127 : A 12 7=0 := rfl
  have a137 : A 13 7=10 := rfl
  have l137 : L 13 7=0 := rfl
  have a147 : A 14 7=0 := rfl
  have hh1110 : H 11 10=1 :=
    binary_high_one (A 11 10) (H 11 11) (H 11 10)
      (by rw [a1110] <;> decide) (by rw [a1110] <;> decide)
      (hH 11 11) (hhigh 11 10 (by omega))
  have hh119 : H 11 9=0 := by
    simpa only [a119,hh1110] using hhigh 11 9 (by omega)
  have ll119 : L 11 9=0 := by
    simpa only [a118,l118] using hlow 11 8 (by omega)
  have crop11 : (rightFrameAt 11).targetLeft.length=0 := rfl
  have crop12 : (rightFrameAt 12).targetLeft.length=0 := rfl
  have crop13 : (rightFrameAt 13).targetLeft.length=0 := rfl
  have odd11 : ¬11%2=0 := by decide
  have even12 : 12%2=0 := by decide
  have odd13 : ¬13%2=0 := by decide
  have edge118 := right_cap_interior_step 11 8 (Q 11) (Q 12)
    (hedge 11) (by decide) (by rw [hlen]; omega)
    (by rw [crop11]; omega)
    (by rw [crop11,Nat.sub_zero,hlen]; omega)
  have eq118 : A 12 8=(A 11 8+L 11 8)%10+
      (A 11 8+H 11 9)%10 := by
    simpa only [A,L,H,cell,crop11,Nat.sub_zero,odd11,ite_false]
      using edge118
  have a128 : A 12 8=9 := by
    simpa only [a118,l118,hh119] using eq118
  have edge119 := right_cap_interior_step 11 9 (Q 11) (Q 12)
    (hedge 11) (by decide) (by rw [hlen]; omega)
    (by rw [crop11]; omega)
    (by rw [crop11,Nat.sub_zero,hlen]; omega)
  have eq119 : A 12 9=(A 11 9+L 11 9)%10+
      (A 11 9+H 11 10)%10 := by
    simpa only [A,L,H,cell,crop11,Nat.sub_zero,odd11,ite_false]
      using edge119
  have a129 : A 12 9=11 := by
    simpa only [a119,ll119,hh1110] using eq119
  have hh129 : H 12 9=1 :=
    binary_high_one (A 12 9) (H 12 10) (H 12 9)
      (by rw [a129] <;> decide) (by rw [a129] <;> decide)
      (hH 12 10) (hhigh 12 9 (by omega))
  have hh128 : H 12 8=1 := by
    simpa only [a128,hh129] using hhigh 12 8 (by omega)
  have edge128 := right_cap_interior_step 12 8 (Q 12) (Q 13)
    (hedge 12) (by decide) (by rw [hlen]; omega)
    (by rw [crop12]; omega)
    (by rw [crop12,Nat.sub_zero,hlen]; omega)
  have eq128 : A 13 8=(A 12 8+L 12 8)%10+
      (A 12 7+H 12 8)%10 := by
    simpa only [A,L,H,cell,crop12,Nat.sub_zero,even12,ite_true]
      using edge128
  have a138 : A 13 8=10 := by
    simpa only [a128,l128,a127,hh128] using eq128
  have hh138 : H 13 8=1 :=
    binary_high_one (A 13 8) (H 13 9) (H 13 8)
      (by rw [a138] <;> decide) (by rw [a138] <;> decide)
      (hH 13 9) (hhigh 13 8 (by omega))
  have edge137 := right_cap_interior_step 13 7 (Q 13) (Q 14)
    (hedge 13) (by decide) (by rw [hlen]; omega)
    (by rw [crop13]; omega)
    (by rw [crop13,Nat.sub_zero,hlen]; omega)
  have eq137 : A 14 7=(A 13 7+L 13 7)%10+
      (A 13 7+H 13 8)%10 := by
    simpa only [A,L,H,cell,crop13,Nat.sub_zero,odd13,ite_false]
      using edge137
  rw [a147,a137,l137,hh138] at eq137
  omega

/-- The original R11 prefix formulation. Positive304*k return makes
Phase11 an ordinary displayed row; no new clock identification is used. -/
theorem returning_phase_eleven_prefix_4_5_10_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    ¬∃ T : List Nat, R 11=[4,5,10]++T := by
  rintro ⟨T,hprefix⟩
  have htime : 11<304*k := by omega
  have hp : periodicRow (304*k) R 11=[4,5,10]++T := by
    simpa only [periodicRow,Nat.mod_eq_of_lt htime] using hprefix
  have hwidth := existingLeftBoundaryWidth k R hk h 11
  rw [hp] at hwidth
  simp only [List.length_append,List.length_cons,List.length_nil] at hwidth
  have hw : 3<=(R 0).length := by omega
  apply returning_phase_eleven_first_three_not_4_5_10 k R hk h hw
  refine ⟨?_,?_,?_⟩
  · change (word 11++periodicRow (304*k) R 11).getD 8 0=4
    rw [hp] <;> rfl
  · change (word 11++periodicRow (304*k) R 11).getD 9 0=5
    rw [hp] <;> rfl
  · change (word 11++periodicRow (304*k) R 11).getD 10 0=10
    rw [hp] <;> rfl

#print axioms returning_phase_eleven_first_three_not_4_5_10
#print axioms returning_phase_eleven_prefix_4_5_10_impossible
end NeutralNineCap.EightBulkLeftBoundaryPrefixObstruction
