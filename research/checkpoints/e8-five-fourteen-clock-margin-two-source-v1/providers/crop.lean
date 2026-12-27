import P196.NeutralNineCap.EightBulkLocalColumns

/-!
SOURCE ONLY; uncompiled. The true Phase15 crop supplies a fixed-LEFT-
boundary condition absent from the four-row adjacent projection. It
forces the Phase15 first cap coefficient7 and then a correlated backward
first-cell profile through Phase11, on one SAME positive304*k return.

Only accepted LocalColumns and its accepted imports are used. The first
cap cell is complete-row index8; source index8 at odd15 maps through
crop1 to target fixed-bulk index7=16. Width at least1 is enough. Every
carry below is an actual scan; there is no free bit, suffix occurrence,
projected Accept witness, or extra periodicity premise.
-/
namespace NeutralNineCap.EightBulkLeftBoundaryCropClock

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

macro "existingCropClockPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))

macro "existingCropClockWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))

macro "existingCropClockCellBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.cell_bound))

macro "existingCropClockHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))

macro "existingCropClockHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))

private theorem fixed_odd_high_zero
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (u : Nat) (hu : u=9 ∨ u=11 ∨ u=13) :
    highAt (fullRow k R u) (rightFrameAt u).highIn 8=0 := by
  let Q := fun v => fullRow k R v
  have hedge (v : Nat) : Accept (rightFrameAt v) (Q v) (Q (v+1)) :=
    existingLocalColumnEdge k R hk h v
  have hlen (v : Nat) : (Q v).length=8+(R 0).length := by
    have hp := (existingCropClockPorts v).1
    have hr := existingCropClockWidth k R hk h v
    simp only [Q,fullRow,List.length_append,hp,hr]
  have hc : (rightFrameAt u).targetLeft.length=0 := by
    rcases hu with rfl | rfl | rfl <;> rfl
  have ho : ¬u%2=0 := by
    rcases hu with rfl | rfl | rfl <;> decide
  have ha : cell (Q u) 7=10 := by
    rcases hu with rfl | rfl | rfl <;> rfl
  have hl : lowAt (Q u) (rightFrameAt u).lowIn 7=0 := by
    rcases hu with rfl | rfl | rfl <;> rfl
  have hz : cell (Q (u+1)) 7=0 := by
    rcases hu with rfl | rfl | rfl <;> rfl
  have hb := existingCropClockHighBound (Q u) (hedge u).1
    (rightFrameAt u).highIn 8
    ((table_shape (u%76) (Nat.mod_lt _ (by decide))).highIn)
  have edge := right_cap_interior_step u 7 (Q u) (Q (u+1))
    (hedge u) (by decide) (by rw [hlen]; omega)
    (by rw [hc]; omega)
    (by rw [hc,Nat.sub_zero,hlen]; omega)
  have eq : cell (Q (u+1)) 7=
      (cell (Q u) 7+lowAt (Q u) (rightFrameAt u).lowIn 7)%10+
      (cell (Q u) 7+highAt (Q u) (rightFrameAt u).highIn 8)%10 := by
    simpa only [cell,hc,Nat.sub_zero,ho,ite_false] using edge
  rw [ha,hl,hz] at eq
  change highAt (Q u) (rightFrameAt u).highIn 8=0
  omega


private theorem cropped_first_scalar (a h : Nat)
    (ha : a<=18) (hh : h<=1)
    (heq : 16=(a+1)%10+(a+h)%10) :
    (a=7 ∨ a=17) ∧ h=1 := by
  have hb : h=0 ∨ h=1 := by omega
  rcases hb with h0 | h1 <;> omega

private theorem repair02_ten_quotient_one (n : Nat)
    (hlo : 10<=n) (hhi : n<20) : n/10=1 := by
  have hrem : n%10<10 := Nat.mod_lt n (by decide)
  have hsplit := Nat.mod_add_div n 10
  omega

private theorem repair02_even_first_cases (a r x : Nat)
    (ha : a<=18) (hr : r<=1)
    (hx : x=a%10+(a+r)/10) :
    (a<=9 ∧ x=a) ∨
    (a=9 ∧ r=1 ∧ x=10) ∨
    (10<=a ∧ x+9=a) := by
  by_cases hsmall : a<10
  · have hmod : a%10=a := Nat.mod_eq_of_lt hsmall
    by_cases hsum : a+r<10
    · have hdiv : (a+r)/10=0 := Nat.div_eq_of_lt hsum
      rw [hmod,hdiv,Nat.add_zero] at hx
      exact Or.inl ⟨by omega,hx⟩
    · have ha9 : a=9 := by omega
      have hr1 : r=1 := by omega
      have hx10 : x=10 := by
        rw [ha9,hr1] at hx
        exact hx
      exact Or.inr (Or.inl ⟨ha9,hr1,hx10⟩)
  · have ha10 : 10<=a := by omega
    have hdiv : a/10=1 :=
      repair02_ten_quotient_one a ha10 (by omega)
    have hsumdiv : (a+r)/10=1 :=
      repair02_ten_quotient_one (a+r) (by omega) (by omega)
    have hmod : a%10+10=a := by
      simpa only [hdiv,Nat.mul_one,Nat.one_mul] using Nat.mod_add_div a 10
    rw [hsumdiv] at hx
    exact Or.inr (Or.inr ⟨ha10,by omega⟩)

private theorem even_first_seven_preimage (a r x : Nat)
    (ha : a<=18) (hr : r<=1)
    (hx : x=a%10+(a+r)/10) (hseven : x=7) :
    a=7 ∨ a=16 := by
  have hc := repair02_even_first_cases a r x ha hr hx
  rcases hc with hsmall | hcorner | hlarge <;> omega

private theorem odd_first_seven_sixteen_preimage (a r x : Nat)
    (hr : r<=1) (hcut : a+r<=9)
    (hx : x=(a+1)%10+(a+r)%10)
    (hout : x=7 ∨ x=16) :
    (a=3 ∧ r=0) ∨ (a=7 ∧ r=1) := by
  rcases hout with h7 | h16 <;> omega

private theorem even_first_three_seven_preimage (a r x : Nat)
    (ha : a<=18) (hr : r<=1)
    (hx : x=a%10+(a+r)/10) (hout : x=3 ∨ x=7) :
    a=3 ∨ a=7 ∨ a=12 ∨ a=16 := by
  have hc := repair02_even_first_cases a r x ha hr hx
  rcases hc with hsmall | hcorner | hlarge <;>
    rcases hout with h3 | h7 <;> omega

private theorem odd_first_four_preimages (a r x : Nat)
    (hr : r<=1) (hcut : a+r<=9)
    (hx : x=(a+1)%10+(a+r)%10)
    (hout : x=3 ∨ x=7 ∨ x=12 ∨ x=16) :
    (a=1 ∧ r=0) ∨ (a=3 ∧ r=0) ∨
    (a=5 ∧ r=1) ∨ (a=7 ∧ r=1) := by
  rcases hout with h3 | h7 | h12 | h16 <;> omega

/-- All cells are the FIRST cap coefficient, complete-row index8.
The associated H bits enter its reverse scan from index9 on that SAME
row. The result records the true crop15 constraint and every correlated
backward stage; it is a necessary condition, not a return witness. -/
theorem returning_first_cap_before_crop_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 1<=(R 0).length) :
    cell (fullRow k R 15) 8=7 ∧
    highAt (fullRow k R 15) (rightFrameAt 15).highIn 9=1 ∧
    (cell (fullRow k R 14) 8=7 ∨ cell (fullRow k R 14) 8=16) ∧
    ((cell (fullRow k R 13) 8=3 ∧
      highAt (fullRow k R 13) (rightFrameAt 13).highIn 9=0) ∨
     (cell (fullRow k R 13) 8=7 ∧
      highAt (fullRow k R 13) (rightFrameAt 13).highIn 9=1)) ∧
    (cell (fullRow k R 12) 8=3 ∨ cell (fullRow k R 12) 8=7 ∨
      cell (fullRow k R 12) 8=12 ∨ cell (fullRow k R 12) 8=16) ∧
    ((cell (fullRow k R 11) 8=1 ∧
      highAt (fullRow k R 11) (rightFrameAt 11).highIn 9=0) ∨
     (cell (fullRow k R 11) 8=3 ∧
      highAt (fullRow k R 11) (rightFrameAt 11).highIn 9=0) ∨
     (cell (fullRow k R 11) 8=5 ∧
      highAt (fullRow k R 11) (rightFrameAt 11).highIn 9=1) ∨
     (cell (fullRow k R 11) 8=7 ∧
      highAt (fullRow k R 11) (rightFrameAt 11).highIn 9=1)) := by
  let Q := fun u => fullRow k R u
  let A := fun u => cell (Q u) 8
  let H := fun u => highAt (Q u) (rightFrameAt u).highIn 9
  let G := fun u => highAt (Q u) (rightFrameAt u).highIn 8
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingLocalColumnEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=8+(R 0).length := by
    have hp := (existingCropClockPorts u).1
    have hr := existingCropClockWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hp,hr]
  have hA (u : Nat) : A u<=18 :=
    existingCropClockCellBound (Q u) (hedge u).1 8
  have hH (u : Nat) : H u<=1 :=
    existingCropClockHighBound (Q u) (hedge u).1
      (rightFrameAt u).highIn 9
      ((table_shape (u%76) (Nat.mod_lt _ (by decide))).highIn)
  have hG (u : Nat) : G u<=1 :=
    existingCropClockHighBound (Q u) (hedge u).1
      (rightFrameAt u).highIn 8
      ((table_shape (u%76) (Nat.mod_lt _ (by decide))).highIn)
  have hhigh (u : Nat) : G u=(A u+H u)/10 :=
    existingCropClockHighSucc (Q u) (rightFrameAt u).highIn 8
      (by rw [hlen]; omega)
  have hcut (u : Nat) (hu : u=11 ∨ u=13) : A u+H u<=9 := by
    have hz : G u=0 := fixed_odd_high_zero k R hk h u (Or.inr hu)
    have hh := hhigh u
    rw [hz] at hh
    omega
  have heven (u : Nat) (hu : u=12 ∨ u=14) :
      A (u+1)=A u%10+G u := by
    have hc : (rightFrameAt u).targetLeft.length=0 := by
      rcases hu with rfl | rfl <;> rfl
    have hp : u%2=0 := by rcases hu with rfl | rfl <;> decide
    have hl : lowAt (Q u) (rightFrameAt u).lowIn 8=0 := by
      rcases hu with rfl | rfl <;> rfl
    have hb : cell (Q u) 7=0 := by
      rcases hu with rfl | rfl <;> rfl
    have hs := right_cap_interior_step u 8 (Q u) (Q (u+1))
      (hedge u) (by decide) (by rw [hlen]; omega)
      (by rw [hc]; omega)
      (by rw [hc,Nat.sub_zero,hlen]; omega)
    have gg : G u<10 := by have ht := hG u; omega
    have hn : A (u+1)=
        (A u+lowAt (Q u) (rightFrameAt u).lowIn 8)%10+
        (cell (Q u) 7+G u)%10 := by
      simpa only [hc,Nat.sub_zero,hp,ite_true] using hs
    rw [hl,hb] at hn
    simpa only [Nat.add_zero,Nat.zero_add,Nat.mod_eq_of_lt gg] using hn
  have hodd (u : Nat) (hu : u=11 ∨ u=13) :
      A (u+1)=(A u+1)%10+(A u+H u)%10 := by
    have hc : (rightFrameAt u).targetLeft.length=0 := by
      rcases hu with rfl | rfl <;> rfl
    have hp : ¬u%2=0 := by rcases hu with rfl | rfl <;> decide
    have hl : lowAt (Q u) (rightFrameAt u).lowIn 8=1 := by
      rcases hu with rfl | rfl <;> rfl
    have hs := right_cap_interior_step u 8 (Q u) (Q (u+1))
      (hedge u) (by decide) (by rw [hlen]; omega)
      (by rw [hc]; omega)
      (by rw [hc,Nat.sub_zero,hlen]; omega)
    simpa only [A,H,cell,hc,Nat.sub_zero,hp,ite_false,hl] using hs
  have crop15 : (rightFrameAt 15).targetLeft.length=1 := rfl
  have odd15 : ¬15%2=0 := by decide
  have low15 : lowAt (Q 15) (rightFrameAt 15).lowIn 8=1 := rfl
  have target16 : cell (Q 16) 7=16 := rfl
  have edge15 := right_cap_interior_step 15 8 (Q 15) (Q 16)
    (hedge 15) (by decide) (by rw [hlen]; omega)
    (by rw [crop15]; omega)
    (by rw [crop15,hlen]; omega)
  have crop_eq : 16=(A 15+1)%10+(A 15+H 15)%10 := by
    simpa only [A,H,cell,crop15,odd15,ite_false,low15,target16] using edge15
  obtain ⟨a15cover,h15⟩ :=
    cropped_first_scalar (A 15) (H 15) (hA 15) (hH 15) crop_eq
  have eq14 : A 15=A 14%10+G 14 := heven 14 (Or.inr rfl)
  have a15small : A 15<=10 := by
    have hg := hG 14
    have hm := Nat.mod_lt (A 14) (by decide : 0<10)
    omega
  have a15 : A 15=7 := by omega
  have eq14scan : A 15=A 14%10+(A 14+H 14)/10 := by
    rw [hhigh 14] at eq14
    exact eq14
  have a14 := even_first_seven_preimage (A 14) (H 14) (A 15)
    (hA 14) (hH 14) eq14scan a15
  have a13 := odd_first_seven_sixteen_preimage (A 13) (H 13) (A 14)
    (hH 13) (hcut 13 (Or.inr rfl)) (hodd 13 (Or.inr rfl)) a14
  have a13values : A 13=3 ∨ A 13=7 := by
    rcases a13 with ha | ha
    · exact Or.inl ha.1
    · exact Or.inr ha.1
  have eq12 : A 13=A 12%10+G 12 := heven 12 (Or.inl rfl)
  have eq12scan : A 13=A 12%10+(A 12+H 12)/10 := by
    rw [hhigh 12] at eq12
    exact eq12
  have a12 := even_first_three_seven_preimage (A 12) (H 12) (A 13)
    (hA 12) (hH 12) eq12scan a13values
  have a11 := odd_first_four_preimages (A 11) (H 11) (A 12)
    (hH 11) (hcut 11 (Or.inl rfl)) (hodd 11 (Or.inl rfl)) a12
  exact ⟨a15,h15,a14,a13,a12,a11⟩

/-- No second or third cap cell is assumed. The single explicit leading4
already contradicts the same true crop15 boundary clock. -/
theorem returning_phase_eleven_leading_four_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    ¬∃ T : List Nat, R 11=4::T := by
  rintro ⟨T,hprefix⟩
  have htime : 11<304*k := by omega
  have hp : periodicRow (304*k) R 11=4::T := by
    simpa only [periodicRow,Nat.mod_eq_of_lt htime] using hprefix
  have hwidth := existingCropClockWidth k R hk h 11
  rw [hp] at hwidth
  simp only [List.length_cons] at hwidth
  have hw : 1<=(R 0).length := by omega
  have ha : cell (fullRow k R 11) 8=4 := by
    change (word 11++periodicRow (304*k) R 11).getD 8 0=4
    rw [hp] <;> rfl
  have hc := (returning_first_cap_before_crop_profile k R hk h hw).2.2.2.2.2
  rcases hc with h1 | h3 | h5 | h7 <;> omega

#print axioms returning_first_cap_before_crop_profile
#print axioms returning_phase_eleven_leading_four_impossible

/-- The displayed projected entry already fails at its first two Phase8
cap cells. No third cap cell or later all18 block is assumed. -/
theorem returning_phase_eight_ten_eighteen_prefix_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    ¬∃ T : List Nat, R 8=10::18::T := by
  rintro ⟨T,hprefix⟩
  have htime : 8<304*k := by omega
  have hp : periodicRow (304*k) R 8=10::18::T := by
    simpa only [periodicRow,Nat.mod_eq_of_lt htime] using hprefix
  have hwidth := existingCropClockWidth k R hk h 8
  rw [hp] at hwidth
  simp only [List.length_cons] at hwidth
  have hw : 2<=(R 0).length := by omega
  let Q := fun u => fullRow k R u
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingLocalColumnEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=8+(R 0).length := by
    have hports := (existingCropClockPorts u).1
    have hperiod := existingCropClockWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hports,hperiod]
  have hbound (u j : Nat) :
      highAt (Q u) (rightFrameAt u).highIn j<=1 :=
    existingCropClockHighBound (Q u) (hedge u).1
      (rightFrameAt u).highIn j
      ((table_shape (u%76) (Nat.mod_lt _ (by decide))).highIn)
  have a8 : cell (Q 8) 8=10 := by
    change (word 8++periodicRow (304*k) R 8).getD 8 0=10
    rw [hp] <;> rfl
  have b8 : cell (Q 8) 9=18 := by
    change (word 8++periodicRow (304*k) R 8).getD 9 0=18
    rw [hp] <;> rfl
  have low88 : lowAt (Q 8) (rightFrameAt 8).lowIn 8=0 := rfl
  have low89 : lowAt (Q 8) (rightFrameAt 8).lowIn 9=1 := by
    change exitCarry ((word 8++periodicRow (304*k) R 8).take 9)
      (rightFrameAt 8).lowIn=1
    rw [hp] <;> rfl
  have high89 : highAt (Q 8) (rightFrameAt 8).highIn 9=1 := by
    have hs : highAt (Q 8) (rightFrameAt 8).highIn 9=
        (cell (Q 8) 9+highAt (Q 8) (rightFrameAt 8).highIn 10)/10 :=
      existingCropClockHighSucc (Q 8) (rightFrameAt 8).highIn 9
        (by rw [hlen]; omega)
    have hb := hbound 8 10
    rw [b8] at hs
    exact hs.trans (repair02_ten_quotient_one
      (18+highAt (Q 8) (rightFrameAt 8).highIn 10) (by omega) (by omega))
  have high88 : highAt (Q 8) (rightFrameAt 8).highIn 8=1 := by
    have hs := existingCropClockHighSucc (Q 8) (rightFrameAt 8).highIn 8
      (by rw [hlen]; omega)
    rw [a8,high89] at hs
    omega
  have crop8 : (rightFrameAt 8).targetLeft.length=0 := rfl
  have even8 : 8%2=0 := by decide
  have bulk8 : cell (Q 8) 7=0 := rfl
  have edge88 := right_cap_interior_step 8 8 (Q 8) (Q 9)
    (hedge 8) (by decide) (by rw [hlen]; omega)
    (by rw [crop8]; omega)
    (by rw [crop8,Nat.sub_zero,hlen]; omega)
  have a9 : cell (Q 9) 8=1 := by
    have hn : cell (Q 9) 8=
        (cell (Q 8) 8+lowAt (Q 8) (rightFrameAt 8).lowIn 8)%10+
        (cell (Q 8) 7+highAt (Q 8) (rightFrameAt 8).highIn 8)%10 := by
      simpa only [crop8,Nat.sub_zero,even8,ite_true] using edge88
    rw [a8,low88,bulk8,high88] at hn
    exact hn
  have edge89 := right_cap_interior_step 8 9 (Q 8) (Q 9)
    (hedge 8) (by decide) (by rw [hlen]; omega)
    (by rw [crop8]; omega)
    (by rw [crop8,Nat.sub_zero,hlen]; omega)
  have b9 : cell (Q 9) 9=10 := by
    have hn : cell (Q 9) 9=
        (cell (Q 8) 9+lowAt (Q 8) (rightFrameAt 8).lowIn 9)%10+
        (cell (Q 8) 8+highAt (Q 8) (rightFrameAt 8).highIn 9)%10 := by
      simpa only [crop8,Nat.sub_zero,even8,ite_true] using edge89
    rw [b8,low89,a8,high89] at hn
    exact hn
  have high99 : highAt (Q 9) (rightFrameAt 9).highIn 9=1 := by
    have hs : highAt (Q 9) (rightFrameAt 9).highIn 9=
        (cell (Q 9) 9+highAt (Q 9) (rightFrameAt 9).highIn 10)/10 :=
      existingCropClockHighSucc (Q 9) (rightFrameAt 9).highIn 9
        (by rw [hlen]; omega)
    have hb := hbound 9 10
    rw [b9] at hs
    exact hs.trans (repair02_ten_quotient_one
      (10+highAt (Q 9) (rightFrameAt 9).highIn 10) (by omega) (by omega))
  have crop9 : (rightFrameAt 9).targetLeft.length=0 := rfl
  have odd9 : ¬9%2=0 := by decide
  have low98 : lowAt (Q 9) (rightFrameAt 9).lowIn 8=1 := rfl
  have edge98 := right_cap_interior_step 9 8 (Q 9) (Q 10)
    (hedge 9) (by decide) (by rw [hlen]; omega)
    (by rw [crop9]; omega)
    (by rw [crop9,Nat.sub_zero,hlen]; omega)
  have a10 : cell (Q 10) 8=4 := by
    have hn : cell (Q 10) 8=
        (cell (Q 9) 8+lowAt (Q 9) (rightFrameAt 9).lowIn 8)%10+
        (cell (Q 9) 8+highAt (Q 9) (rightFrameAt 9).highIn 9)%10 := by
      simpa only [crop9,Nat.sub_zero,odd9,ite_false] using edge98
    rw [a9,low98,high99] at hn
    exact hn
  have high108 : highAt (Q 10) (rightFrameAt 10).highIn 8=0 := by
    have hs : highAt (Q 10) (rightFrameAt 10).highIn 8=
        (cell (Q 10) 8+highAt (Q 10) (rightFrameAt 10).highIn 9)/10 :=
      existingCropClockHighSucc (Q 10) (rightFrameAt 10).highIn 8
        (by rw [hlen]; omega)
    have hb := hbound 10 9
    rw [a10] at hs
    exact hs.trans (Nat.div_eq_of_lt (by omega))
  have crop10 : (rightFrameAt 10).targetLeft.length=0 := rfl
  have even10 : 10%2=0 := by decide
  have low108 : lowAt (Q 10) (rightFrameAt 10).lowIn 8=0 := rfl
  have bulk10 : cell (Q 10) 7=0 := rfl
  have edge108 := right_cap_interior_step 10 8 (Q 10) (Q 11)
    (hedge 10) (by decide) (by rw [hlen]; omega)
    (by rw [crop10]; omega)
    (by rw [crop10,Nat.sub_zero,hlen]; omega)
  have a11 : cell (Q 11) 8=4 := by
    have hn : cell (Q 11) 8=
        (cell (Q 10) 8+lowAt (Q 10) (rightFrameAt 10).lowIn 8)%10+
        (cell (Q 10) 7+highAt (Q 10) (rightFrameAt 10).highIn 8)%10 := by
      simpa only [crop10,Nat.sub_zero,even10,ite_true] using edge108
    rw [a10,low108,bulk10,high108] at hn
    exact hn
  have hfirst11 : cell (fullRow k R 11) 8=4 := a11
  have hc := (returning_first_cap_before_crop_profile k R hk h
    (by omega)).2.2.2.2.2
  rcases hc with h1 | h3 | h5 | h7 <;> omega

#print axioms returning_phase_eight_ten_eighteen_prefix_impossible

/-- Scalar backward transport from the crop15 profile through even10
and odd9. The reverse inlet is retained in the alternatives. -/
private theorem phase9_first_from_crop_scalar
    (a r b s c : Nat)
    (hr : r<=1) (hcut : a+r<=9) (hb : b<=18) (hs : s<=1)
    (heq9 : b=(a+1)%10+(a+r)%10)
    (heq10 : c=b%10+(b+s)/10)
    (hout : c=1 ∨ c=3 ∨ c=5 ∨ c=7) :
    (a<=3 ∧ r=0) ∨ (4<=a ∧ a<=7 ∧ r=1) := by
  have hc := repair02_even_first_cases b s c hb hs heq10
  have ha9 : a<=9 := by omega
  by_cases h9 : a=9
  · have hr0 : r=0 := by omega
    have hb9 : b=9 := by
      rw [h9,hr0] at heq9
      exact heq9
    rcases hc with hsmall | hcorner | hlarge <;>
      rcases hout with c1 | c3 | c5 | c7 <;> omega
  · have ha8 : a<=8 := by omega
    have hleft : a+1<10 := by omega
    have hright : a+r<10 := by omega
    rw [Nat.mod_eq_of_lt hleft,Nat.mod_eq_of_lt hright] at heq9
    rcases hc with hsmall | hcorner | hlarge <;>
      rcases hout with c1 | c3 | c5 | c7 <;> omega

private theorem phase8_first_from_crop_scalar
    (a r b : Nat) (ha : a<=18) (hr : r<=1)
    (hb : b<=7) (heq : b=a%10+(a+r)/10) :
    a<=7 ∨ (10<=a ∧ a<=16) := by omega

/-- A necessary first-cell restriction on one SAME physical return.
The associated phase9 reverse inlet is the actual scan at index9.
No second cap coefficient, projected path, or spatial repetition is
assumed. This additive endpoint is source-only until strict checking. -/
theorem returning_phase_eight_first_cap_range
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 1<=(R 0).length) :
    (cell (fullRow k R 8) 8<=7 ∨
      (10<=cell (fullRow k R 8) 8 ∧ cell (fullRow k R 8) 8<=16)) ∧
    ((cell (fullRow k R 9) 8<=3 ∧
        highAt (fullRow k R 9) (rightFrameAt 9).highIn 9=0) ∨
      (4<=cell (fullRow k R 9) 8 ∧ cell (fullRow k R 9) 8<=7 ∧
        highAt (fullRow k R 9) (rightFrameAt 9).highIn 9=1)) := by
  let Q := fun u => fullRow k R u
  let A := fun u => cell (Q u) 8
  let H := fun u => highAt (Q u) (rightFrameAt u).highIn 9
  let G := fun u => highAt (Q u) (rightFrameAt u).highIn 8
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingLocalColumnEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=8+(R 0).length := by
    have hp := (existingCropClockPorts u).1
    have hr := existingCropClockWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hp,hr]
  have hA (u : Nat) : A u<=18 :=
    existingCropClockCellBound (Q u) (hedge u).1 8
  have hH (u : Nat) : H u<=1 :=
    existingCropClockHighBound (Q u) (hedge u).1
      (rightFrameAt u).highIn 9
      ((table_shape (u%76) (Nat.mod_lt _ (by decide))).highIn)
  have hG (u : Nat) : G u<=1 :=
    existingCropClockHighBound (Q u) (hedge u).1
      (rightFrameAt u).highIn 8
      ((table_shape (u%76) (Nat.mod_lt _ (by decide))).highIn)
  have hhigh (u : Nat) : G u=(A u+H u)/10 :=
    existingCropClockHighSucc (Q u) (rightFrameAt u).highIn 8
      (by rw [hlen]; omega)
  have hcut9 : A 9+H 9<=9 := by
    have hz : G 9=0 := fixed_odd_high_zero k R hk h 9 (Or.inl rfl)
    have hh := hhigh 9
    rw [hz] at hh
    omega
  have heven (u : Nat) (hu : u=8 ∨ u=10) :
      A (u+1)=A u%10+G u := by
    have hc : (rightFrameAt u).targetLeft.length=0 := by
      rcases hu with rfl | rfl <;> rfl
    have hp : u%2=0 := by rcases hu with rfl | rfl <;> decide
    have hl : lowAt (Q u) (rightFrameAt u).lowIn 8=0 := by
      rcases hu with rfl | rfl <;> rfl
    have hb : cell (Q u) 7=0 := by
      rcases hu with rfl | rfl <;> rfl
    have hs := right_cap_interior_step u 8 (Q u) (Q (u+1))
      (hedge u) (by decide) (by rw [hlen]; omega)
      (by rw [hc]; omega)
      (by rw [hc,Nat.sub_zero,hlen]; omega)
    have gg : G u<10 := by have ht := hG u; omega
    have hn : A (u+1)=
        (A u+lowAt (Q u) (rightFrameAt u).lowIn 8)%10+
        (cell (Q u) 7+G u)%10 := by
      simpa only [hc,Nat.sub_zero,hp,ite_true] using hs
    rw [hl,hb] at hn
    simpa only [Nat.add_zero,Nat.zero_add,Nat.mod_eq_of_lt gg] using hn
  have crop9 : (rightFrameAt 9).targetLeft.length=0 := rfl
  have odd9 : ¬9%2=0 := by decide
  have low9 : lowAt (Q 9) (rightFrameAt 9).lowIn 8=1 := rfl
  have edge9 := right_cap_interior_step 9 8 (Q 9) (Q 10)
    (hedge 9) (by decide) (by rw [hlen]; omega)
    (by rw [crop9]; omega)
    (by rw [crop9,Nat.sub_zero,hlen]; omega)
  have eq9 : A 10=(A 9+1)%10+(A 9+H 9)%10 := by
    simpa only [A,H,cell,crop9,Nat.sub_zero,odd9,ite_false,low9] using edge9
  have eq10 : A 11=A 10%10+G 10 := heven 10 (Or.inr rfl)
  have eq10scan : A 11=A 10%10+(A 10+H 10)/10 := by
    rw [hhigh 10] at eq10
    exact eq10
  have cropProfile :=
    (returning_first_cap_before_crop_profile k R hk h hw).2.2.2.2.2
  have out11 : A 11=1 ∨ A 11=3 ∨ A 11=5 ∨ A 11=7 := by
    rcases cropProfile with h1 | h3 | h5 | h7
    · exact Or.inl h1.1
    · exact Or.inr (Or.inl h3.1)
    · exact Or.inr (Or.inr (Or.inl h5.1))
    · exact Or.inr (Or.inr (Or.inr h7.1))
  have profile9 := phase9_first_from_crop_scalar
    (A 9) (H 9) (A 10) (H 10) (A 11)
    (hH 9) hcut9 (hA 10) (hH 10) eq9 eq10scan out11
  have bound9 : A 9<=7 := by
    rcases profile9 with h0 | h1 <;> omega
  have eq8 : A 9=A 8%10+G 8 := heven 8 (Or.inl rfl)
  have eq8scan : A 9=A 8%10+(A 8+H 8)/10 := by
    rw [hhigh 8] at eq8
    exact eq8
  have range8 := phase8_first_from_crop_scalar
    (A 8) (H 8) (A 9) (hA 8) (hH 8) bound9 eq8scan
  exact ⟨range8,profile9⟩

/-- The four excluded initial coefficients need no second cap cell. -/
theorem returning_phase_eight_forbidden_first_cap
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (a : Nat) (ha : a=8 ∨ a=9 ∨ a=17 ∨ a=18) :
    ¬∃ T : List Nat, R 8=a::T := by
  rintro ⟨T,hprefix⟩
  have htime : 8<304*k := by omega
  have hp : periodicRow (304*k) R 8=a::T := by
    simpa only [periodicRow,Nat.mod_eq_of_lt htime] using hprefix
  have hwidth := existingCropClockWidth k R hk h 8
  rw [hp] at hwidth
  simp only [List.length_cons] at hwidth
  have hw : 1<=(R 0).length := by omega
  have hcell : cell (fullRow k R 8) 8=a := by
    change (word 8++periodicRow (304*k) R 8).getD 8 0=a
    rw [hp] <;> rfl
  have hpossible := (returning_phase_eight_first_cap_range k R hk h hw).1
  rw [hcell] at hpossible
  rcases ha with rfl | rfl | rfl | rfl <;> omega

#print axioms returning_phase_eight_first_cap_range
#print axioms returning_phase_eight_forbidden_first_cap
end NeutralNineCap.EightBulkLeftBoundaryCropClock
