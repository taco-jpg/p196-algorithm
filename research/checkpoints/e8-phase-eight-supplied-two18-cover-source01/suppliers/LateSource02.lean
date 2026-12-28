import P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions

/-!
SOURCE ONLY, UNCOMPILED.
The same physical rows and scans are followed through the crops at15 and22.
The odd entering reverse ports at17,19,21 are derived from their actual
bulk outputs. No exterior carry is assigned and no returning cap is built.
Width three permits exactly current indices through ten and successor
scans through eleven; the phase-eight prefix corollary retains width four.
-/
namespace NeutralNineCap.EightBulkFifteenPrefixExclusion

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPostSevenPrefixRestrictions

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingFifteenLatePorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))

macro "existingFifteenLateWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))

macro "existingFifteenLateFrameHigh" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.frame_high_bound))

macro "existingFifteenLateHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))

macro "existingFifteenLateLowSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_succ))

macro "existingFifteenLateHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))

private structure LateTrace (A L H : Nat → Nat → Nat) : Prop where
  high_bits : ∀ u j, H u j≤1
  low : ∀ u j, 8≤j → j≤10 → L u (j+1)=(A u j+L u j)/10
  high : ∀ u j, 8≤j → j≤10 → H u j=(A u j+H u (j+1))/10
  zero_step : ∀ u, (u=13 ∨ u=14 ∨ u=16 ∨ u=17 ∨
      u=18 ∨ u=19 ∨ u=20 ∨ u=21) → ∀ j, 8≤j → j≤10 →
    A (u+1) j=if u%2=0 then
      (A u j+L u j)%10+(A u (j-1)+H u j)%10
    else (A u j+L u j)%10+(A u j+H u (j+1))%10
  cropped15 : ∀ j, 9≤j → j≤10 →
    A 16 (j-1)=(A 15 j+L 15 j)%10+(A 15 j+H 15 (j+1))%10
  crop22 : 12=(A 22 8+1)%10+(16+H 22 8)%10
  low_pre : L 13 8=1 ∧ L 14 8=0 ∧ L 15 8=1
  low_late : ∀ u, 16≤u → u≤22 → L u 8=if u%2=0 then 1 else 0
  bulk14 : A 14 7=0
  bulk_late : ∀ u, 16≤u → u≤22 → u%2=0 → A u 7=16
  odd_ports : ∀ u, (u=17 ∨ u=19 ∨ u=21) → H u 8=1

private theorem actual_late_trace
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 3≤(R 0).length) :
    LateTrace
      (fun u j => cell (fullRow k R u) j)
      (fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j)
      (fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j) := by
  have length (u : Nat) : (fullRow k R u).length=8+(R 0).length := by
    have bulk := (existingFifteenLatePorts u).1
    have cap := existingFifteenLateWidth k R hk h u
    simp only [fullRow,List.length_append,bulk,cap]
  have bits (u j : Nat) :
      highAt (fullRow k R u) (rightFrameAt u).highIn j≤1 :=
    existingFifteenLateHighBound (fullRow k R u)
      (existingLocalColumnEdge k R hk h u).1
      (rightFrameAt u).highIn j (existingFifteenLateFrameHigh u)
  refine { high_bits := bits, low := ?_, high := ?_, zero_step := ?_, cropped15 := ?_, crop22 := ?_, low_pre := ?_, low_late := ?_, bulk14 := ?_, bulk_late := ?_, odd_ports := ?_ }
  · intro u j _hj0 hj1
    exact existingFifteenLateLowSucc (fullRow k R u)
      (rightFrameAt u).lowIn j (by rw [length]; omega)
  · intro u j _hj0 hj1
    exact existingFifteenLateHighSucc (fullRow k R u)
      (rightFrameAt u).highIn j (by rw [length]; omega)
  · intro u hu j hj0 hj1
    have crop : (rightFrameAt u).targetLeft.length=0 := by
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have edge := right_cap_interior_step u j
      (fullRow k R u) (fullRow k R (u+1))
      (existingLocalColumnEdge k R hk h u)
      (by omega) (by rw [length]; omega)
      (by rw [crop]; omega)
      (by rw [crop,Nat.sub_zero,length]; omega)
    simpa only [cell,crop,Nat.sub_zero] using edge
  · intro j hj0 hj1
    have crop : (rightFrameAt 15).targetLeft.length=1 := rfl
    have odd : ¬15%2=0 := by decide
    have edge := right_cap_interior_step 15 j
      (fullRow k R 15) (fullRow k R 16)
      (existingLocalColumnEdge k R hk h 15)
      (by omega) (by rw [length]; omega)
      (by rw [crop]; omega) (by rw [crop,length]; omega)
    simpa only [cell,crop,odd,ite_false] using edge
  · have crop : (rightFrameAt 22).targetLeft.length=1 := rfl
    have even : 22%2=0 := by decide
    have low : lowAt (fullRow k R 22) (rightFrameAt 22).lowIn 8=1 := rfl
    have bulk : cell (fullRow k R 22) 7=16 := rfl
    have target : cell (fullRow k R 23) 7=12 := rfl
    have edge := right_cap_interior_step 22 8
      (fullRow k R 22) (fullRow k R 23)
      (existingLocalColumnEdge k R hk h 22)
      (by decide) (by rw [length]; omega)
      (by rw [crop]; omega) (by rw [crop,length]; omega)
    have raw : cell (fullRow k R 23) 7=
        (cell (fullRow k R 22) 8+
          lowAt (fullRow k R 22) (rightFrameAt 22).lowIn 8)%10+
        (cell (fullRow k R 22) 7+
          highAt (fullRow k R 22) (rightFrameAt 22).highIn 8)%10 := by
      simpa only [cell,crop,even,ite_true] using edge
    rw [target,low,bulk] at raw
    exact raw
  · exact ⟨rfl,rfl,rfl⟩
  · intro u hu0 hu1
    have clocks : u=16 ∨ u=17 ∨ u=18 ∨ u=19 ∨ u=20 ∨ u=21 ∨ u=22 := by omega
    rcases clocks with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rfl
  · intro u hu0 hu1 heven
    have clocks : u=16 ∨ u=18 ∨ u=20 ∨ u=22 := by omega
    rcases clocks with rfl | rfl | rfl | rfl <;> rfl
  · intro u hu
    have crop : (rightFrameAt u).targetLeft.length=0 := by
      rcases hu with rfl | rfl | rfl <;> rfl
    have odd : ¬u%2=0 := by rcases hu with rfl | rfl | rfl <;> decide
    have low7 : lowAt (fullRow k R u) (rightFrameAt u).lowIn 7=1 := by
      rcases hu with rfl | rfl | rfl <;> rfl
    have source7 : cell (fullRow k R u) 7=7 := by
      rcases hu with rfl | rfl | rfl <;> rfl
    have target7 : cell (fullRow k R (u+1)) 7=16 := by
      rcases hu with rfl | rfl | rfl <;> rfl
    have edge := right_cap_interior_step u 7
      (fullRow k R u) (fullRow k R (u+1))
      (existingLocalColumnEdge k R hk h u)
      (by decide) (by rw [length]; omega)
      (by rw [crop]; omega)
      (by rw [crop,Nat.sub_zero,length]; omega)
    have raw : cell (fullRow k R (u+1)) 7=
        (cell (fullRow k R u) 7+
          lowAt (fullRow k R u) (rightFrameAt u).lowIn 7)%10+
        (cell (fullRow k R u) 7+
          highAt (fullRow k R u) (rightFrameAt u).highIn 8)%10 := by
      simpa only [cell,crop,Nat.sub_zero,odd,ite_false] using edge
    rw [target7,source7,low7] at raw
    have bit := bits u 8
    omega

private theorem late_even_first
    (A L H : Nat → Nat → Nat) (tr : LateTrace A L H)
    (u : Nat) (hu : u=16 ∨ u=18 ∨ u=20) :
    A (u+1) 8=(A u 8+1)%10+(16+(A u 8+H u 9)/10)%10 := by
  have even : u%2=0 := by rcases hu with rfl | rfl | rfl <;> decide
  have low : L u 8=1 := by
    simpa only [even,ite_true] using tr.low_late u (by omega) (by omega)
  have bulk := tr.bulk_late u (by omega) (by omega) even
  have step := tr.zero_step u (by omega) 8 (by decide) (by decide)
  have raw : A (u+1) 8=(A u 8+L u 8)%10+(A u 7+H u 8)%10 := by
    simpa only [even,ite_true] using step
  rw [low,bulk,tr.high u 8 (by decide) (by decide)] at raw
  exact raw

private theorem late_odd_first
    (A L H : Nat → Nat → Nat) (tr : LateTrace A L H)
    (u : Nat) (hu : u=17 ∨ u=19 ∨ u=21) :
    A (u+1) 8=A u 8%10+(A u 8+H u 9)%10 := by
  have odd : ¬u%2=0 := by rcases hu with rfl | rfl | rfl <;> decide
  have low : L u 8=0 := by
    simpa only [odd,ite_false] using tr.low_late u (by omega) (by omega)
  have step := tr.zero_step u (by omega) 8 (by decide) (by decide)
  simpa only [odd,ite_false,low,Nat.add_zero] using step

private theorem late_odd_first_lower
    (A L H : Nat → Nat → Nat) (tr : LateTrace A L H)
    (u : Nat) (hu : u=17 ∨ u=19 ∨ u=21) : 9≤A u 8 := by
  have port := tr.odd_ports u hu
  have scan := tr.high u 8 (by decide) (by decide)
  change H u 8=(A u 8+H u 9)/10 at scan
  have bit := tr.high_bits u 9
  omega

private theorem even_nine_first_small
    (A L H : Nat → Nat → Nat) (tr : LateTrace A L H)
    (u : Nat) (hu : u=16 ∨ u=18 ∨ u=20)
    (ha : A u 8=9) : A (u+1) 8≤7 := by
  have eqn := late_even_first A L H tr u hu
  have bit := tr.high_bits u 9
  rw [ha] at eqn
  omega

private theorem seven_nine_clock_impossible
    (A L H : Nat → Nat → Nat) (tr : LateTrace A L H)
    (hfirst : A 16 8=7 ∨ A 16 8=9) : False := by
  have lower17 := late_odd_first_lower A L H tr 17 (by omega)
  have lower19 := late_odd_first_lower A L H tr 19 (by omega)
  have lower21 := late_odd_first_lower A L H tr 21 (by omega)
  rcases hfirst with first7 | first9
  · have eq16 := late_even_first A L H tr 16 (by omega)
    have bit16 := tr.high_bits 16 9
    have g16 : (7+H 16 9)/10=0 := by omega
    have a17 : A 17 8=14 := by rw [first7,g16] at eq16; exact eq16
    have eq17 := late_odd_first A L H tr 17 (by omega)
    change A 18 8=A 17 8%10+(A 17 8+H 17 9)%10 at eq17
    have bit17 := tr.high_bits 17 9
    have a18cover : A 18 8=8 ∨ A 18 8=9 := by rw [a17] at eq17; omega
    have a18 : A 18 8=8 := by
      rcases a18cover with eight | nine
      · exact eight
      · have small := even_nine_first_small A L H tr 18 (by omega) nine
        change A 19 8 ≤ 7 at small
        omega
    have eq18 := late_even_first A L H tr 18 (by omega)
    have bit18 := tr.high_bits 18 9
    have g18 : (8+H 18 9)/10=0 := by omega
    have a19 : A 19 8=15 := by rw [a18,g18] at eq18; exact eq18
    have eq19 := late_odd_first A L H tr 19 (by omega)
    change A 20 8=A 19 8%10+(A 19 8+H 19 9)%10 at eq19
    have bit19 := tr.high_bits 19 9
    have a20range : 10≤A 20 8 ∧ A 20 8≤11 := by rw [a19] at eq19; omega
    have eq20 := late_even_first A L H tr 20 (by omega)
    change A 21 8=(A 20 8+1)%10+(16+(A 20 8+H 20 9)/10)%10 at eq20
    have bit20 := tr.high_bits 20 9
    have g20 : (A 20 8+H 20 9)/10=1 := by omega
    rw [g20] at eq20
    have a21 : A 21 8=9 := by omega
    have port21 := tr.odd_ports 21 (by omega)
    have scan21 := tr.high 21 8 (by decide) (by decide)
    change H 21 8=(A 21 8+H 21 9)/10 at scan21
    have bit21 := tr.high_bits 21 9
    have h21 : H 21 9=1 := by omega
    have eq21 := late_odd_first A L H tr 21 (by omega)
    have a22 : A 22 8=9 := by rw [a21,h21] at eq21; exact eq21
    have scan22 := tr.high 22 8 (by decide) (by decide)
    change H 22 8=(A 22 8+H 22 9)/10 at scan22
    have bit22 := tr.high_bits 22 9
    have cut := tr.crop22
    rw [a22] at scan22 cut
    omega
  · have small := even_nine_first_small A L H tr 16 (by omega) first9
    change A 17 8 ≤ 7 at small
    omega

private theorem phase_thirteen_step
    (A L H : Nat → Nat → Nat) (tr : LateTrace A L H)
    (ha : A 13 8=3) (hb : A 13 9≤8) :
    A 14 8=7 ∧ A 14 9=2*A 13 9+H 13 10 ∧
    A 14 10=A 13 10%10+(A 13 10+H 13 11)%10 := by
  have l8 : L 13 8=1 := tr.low_pre.1
  have l9 : L 13 9=0 := by
    have eqn := tr.low 13 8 (by decide) (by decide)
    rw [ha,l8] at eqn
    exact eqn
  have l10 : L 13 10=0 := by
    have eqn := tr.low 13 9 (by decide) (by decide)
    change L 13 10=(A 13 9+L 13 9)/10 at eqn
    rw [l9] at eqn
    omega
  have h9 : H 13 9=0 := by
    have eqn := tr.high 13 9 (by decide) (by decide)
    change H 13 9=(A 13 9+H 13 10)/10 at eqn
    have bit := tr.high_bits 13 10
    omega
  refine ⟨?_,?_,?_⟩
  · have eqn := tr.zero_step 13 (by omega) 8 (by decide) (by decide)
    change A 14 8=(A 13 8+L 13 8)%10+(A 13 8+H 13 9)%10 at eqn
    rw [ha,l8,h9] at eqn
    exact eqn
  · have eqn := tr.zero_step 13 (by omega) 9 (by decide) (by decide)
    change A 14 9=(A 13 9+L 13 9)%10+(A 13 9+H 13 10)%10 at eqn
    have bit := tr.high_bits 13 10
    rw [l9] at eqn
    omega
  · have eqn := tr.zero_step 13 (by omega) 10 (by decide) (by decide)
    change A 14 10=(A 13 10+L 13 10)%10+(A 13 10+H 13 11)%10 at eqn
    simpa only [l10,Nat.add_zero] using eqn

private theorem phase_fourteen_first
    (A L H : Nat → Nat → Nat) (tr : LateTrace A L H)
    (ha : A 14 8=7) : A 15 8=7 := by
  have h8 : H 14 8=0 := by
    have eqn := tr.high 14 8 (by decide) (by decide)
    change H 14 8=(A 14 8+H 14 9)/10 at eqn
    have bit := tr.high_bits 14 9
    rw [ha] at eqn
    omega
  have eqn := tr.zero_step 14 (by omega) 8 (by decide) (by decide)
  change A 15 8=(A 14 8+L 14 8)%10+(A 14 7+H 14 8)%10 at eqn
  rw [ha,tr.low_pre.2.1,tr.bulk14,h8] at eqn
  exact eqn

private theorem first_after_crop15
    (A L H : Nat → Nat → Nat) (tr : LateTrace A L H)
    (ha : A 15 8=7) :
    A 16 8=A 15 9%10+(A 15 9+H 15 10)%10 := by
  have l9 : L 15 9=0 := by
    have eqn := tr.low 15 8 (by decide) (by decide)
    rw [ha,tr.low_pre.2.2] at eqn
    exact eqn
  have eqn := tr.cropped15 9 (by decide) (by decide)
  simpa only [l9,Nat.add_zero] using eqn

private theorem three_three_nine_to_seven_nine
    (A L H : Nat → Nat → Nat) (tr : LateTrace A L H)
    (ha : A 13 8=3) (hb : A 13 9=3) (hc : A 13 10=9) :
    A 16 8=7 ∨ A 16 8=9 := by
  have first := phase_thirteen_step A L H tr ha (by omega)
  have b13 := tr.high_bits 13 11
  have scan13 := tr.high 13 10 (by decide) (by decide)
  change H 13 10=(A 13 10+H 13 11)/10 at scan13
  have h13 : H 13 10=H 13 11 := by rw [hc] at scan13; omega
  have a14 : A 14 8=7 := first.1
  have b14 : A 14 9=6+H 13 11 := by
    have eqn := first.2.1
    rw [hb,h13] at eqn
    exact eqn
  have c14 := first.2.2
  rw [hc] at c14
  have l149 : L 14 9=0 := by
    have eqn := tr.low 14 8 (by decide) (by decide)
    rw [a14,tr.low_pre.2.1] at eqn
    exact eqn
  have l1410 : L 14 10=0 := by
    have eqn := tr.low 14 9 (by decide) (by decide)
    change L 14 10=(A 14 9+L 14 9)/10 at eqn
    rw [l149] at eqn
    omega
  have h149 : H 14 9=0 := by
    have eqn := tr.high 14 9 (by decide) (by decide)
    change H 14 9=(A 14 9+H 14 10)/10 at eqn
    have bit := tr.high_bits 14 10
    omega
  have b15 : A 15 9=13+H 13 11 := by
    have eqn := tr.zero_step 14 (by omega) 9 (by decide) (by decide)
    change A 15 9=(A 14 9+L 14 9)%10+(A 14 8+H 14 9)%10 at eqn
    rw [l149,a14,h149,b14] at eqn
    omega
  have c15eq := tr.zero_step 14 (by omega) 10 (by decide) (by decide)
  change A 15 10=(A 14 10+L 14 10)%10+(A 14 9+H 14 10)%10 at c15eq
  rw [l1410,b14] at c15eq
  have c15range : 15≤A 15 10 ∧ A 15 10≤17 := by
    have cases : H 13 11=0 ∨ H 13 11=1 := by omega
    rcases cases with zero | one
    · have c14value : A 14 10=18 := by rw [zero] at c14; exact c14
      have h1410 : H 14 10=1 := by
        have eqn := tr.high 14 10 (by decide) (by decide)
        change H 14 10=(A 14 10+H 14 11)/10 at eqn
        have bit := tr.high_bits 14 11
        rw [c14value] at eqn
        omega
      rw [c14value,zero,h1410] at c15eq
      constructor <;> omega
    · have c14value : A 14 10=9 := by rw [one] at c14; exact c14
      have bit := tr.high_bits 14 10
      rw [c14value,one] at c15eq
      constructor <;> omega
  have h1510 : H 15 10=1 := by
    have eqn := tr.high 15 10 (by decide) (by decide)
    change H 15 10=(A 15 10+H 15 11)/10 at eqn
    have bit := tr.high_bits 15 11
    omega
  have a15 := phase_fourteen_first A L H tr a14
  have out := first_after_crop15 A L H tr a15
  rw [b15,h1510] at out
  have cases : H 13 11=0 ∨ H 13 11=1 := by omega
  rcases cases with zero | one
  · rw [zero] at out
    exact Or.inl out
  · rw [one] at out
    exact Or.inr out

private theorem three_eight_eleven_to_small_pair
    (A L H : Nat → Nat → Nat) (tr : LateTrace A L H)
    (ha : A 13 8=3) (hb : A 13 9=8) (hc : A 13 10=11) :
    A 16 8=11 ∧ A 16 9≤4 := by
  have first := phase_thirteen_step A L H tr ha (by omega)
  have bit13 := tr.high_bits 13 11
  have h1310 : H 13 10=1 := by
    have eqn := tr.high 13 10 (by decide) (by decide)
    change H 13 10=(A 13 10+H 13 11)/10 at eqn
    rw [hc] at eqn
    omega
  have a14 : A 14 8=7 := first.1
  have b14 : A 14 9=17 := by
    have eqn := first.2.1
    rw [hb,h1310] at eqn
    exact eqn
  have c14range : 2≤A 14 10 ∧ A 14 10≤3 := by
    have eqn := first.2.2
    rw [hc] at eqn
    constructor <;> omega
  have l149 : L 14 9=0 := by
    have eqn := tr.low 14 8 (by decide) (by decide)
    rw [a14,tr.low_pre.2.1] at eqn
    exact eqn
  have l1410 : L 14 10=1 := by
    have eqn := tr.low 14 9 (by decide) (by decide)
    rw [b14,l149] at eqn
    exact eqn
  have h1410 : H 14 10=0 := by
    have eqn := tr.high 14 10 (by decide) (by decide)
    change H 14 10=(A 14 10+H 14 11)/10 at eqn
    have bit := tr.high_bits 14 11
    omega
  have h149 : H 14 9=1 := by
    have eqn := tr.high 14 9 (by decide) (by decide)
    rw [b14,h1410] at eqn
    exact eqn
  have a15 := phase_fourteen_first A L H tr a14
  have b15 : A 15 9=15 := by
    have eqn := tr.zero_step 14 (by omega) 9 (by decide) (by decide)
    change A 15 9=(A 14 9+L 14 9)%10+(A 14 8+H 14 9)%10 at eqn
    rw [b14,l149,a14,h149] at eqn
    exact eqn
  have c15range : 10≤A 15 10 ∧ A 15 10≤11 := by
    have eqn := tr.zero_step 14 (by omega) 10 (by decide) (by decide)
    change A 15 10=(A 14 10+L 14 10)%10+(A 14 9+H 14 10)%10 at eqn
    rw [l1410,b14,h1410] at eqn
    constructor <;> omega
  have h1510 : H 15 10=1 := by
    have eqn := tr.high 15 10 (by decide) (by decide)
    change H 15 10=(A 15 10+H 15 11)/10 at eqn
    have bit := tr.high_bits 15 11
    omega
  have out := first_after_crop15 A L H tr a15
  have a16 : A 16 8=11 := by rw [b15,h1510] at out; exact out
  have l159 : L 15 9=0 := by
    have eqn := tr.low 15 8 (by decide) (by decide)
    rw [a15,tr.low_pre.2.2] at eqn
    exact eqn
  have l1510 : L 15 10=1 := by
    have eqn := tr.low 15 9 (by decide) (by decide)
    rw [b15,l159] at eqn
    exact eqn
  have out2 := tr.cropped15 10 (by decide) (by decide)
  change A 16 9=(A 15 10+L 15 10)%10+(A 15 10+H 15 11)%10 at out2
  have bit15 := tr.high_bits 15 11
  rw [l1510] at out2
  exact ⟨a16,by omega⟩

private theorem eleven_small_pair_impossible
    (A L H : Nat → Nat → Nat) (tr : LateTrace A L H)
    (ha : A 16 8=11) (hb : A 16 9≤4) : False := by
  have h169 : H 16 9=0 := by
    have eqn := tr.high 16 9 (by decide) (by decide)
    change H 16 9=(A 16 9+H 16 10)/10 at eqn
    have bit := tr.high_bits 16 10
    omega
  have low : L 16 8=1 := tr.low_late 16 (by decide) (by decide)
  have l169 : L 16 9=1 := by
    have eqn := tr.low 16 8 (by decide) (by decide)
    rw [ha,low] at eqn
    exact eqn
  have out := late_even_first A L H tr 16 (by omega)
  have a17 : A 17 8=9 := by rw [ha,h169] at out; exact out
  have b17 : A 17 9≤6 := by
    have eqn := tr.zero_step 16 (by omega) 9 (by decide) (by decide)
    change A 17 9=(A 16 9+L 16 9)%10+(A 16 8+H 16 9)%10 at eqn
    rw [l169,ha,h169] at eqn
    omega
  have h179 : H 17 9=0 := by
    have eqn := tr.high 17 9 (by decide) (by decide)
    change H 17 9=(A 17 9+H 17 10)/10 at eqn
    have bit := tr.high_bits 17 10
    omega
  have scan := tr.high 17 8 (by decide) (by decide)
  have port := tr.odd_ports 17 (by omega)
  rw [a17,h179,port] at scan
  omega

theorem returning_phase_thirteen_two_fifteen_profiles_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 3≤(R 0).length)
    (hprofile :
      (cell (fullRow k R 13) 8=3 ∧
        cell (fullRow k R 13) 9=3 ∧ cell (fullRow k R 13) 10=9) ∨
      (cell (fullRow k R 13) 8=3 ∧
        cell (fullRow k R 13) 9=8 ∧ cell (fullRow k R 13) 10=11)) : False := by
  let A := fun u j => cell (fullRow k R u) j
  let L := fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j
  let H := fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j
  have tr : LateTrace A L H := actual_late_trace k R hk h hw
  change (A 13 8=3 ∧ A 13 9=3 ∧ A 13 10=9) ∨
    (A 13 8=3 ∧ A 13 9=8 ∧ A 13 10=11) at hprofile
  rcases hprofile with ⟨a,b,c⟩ | ⟨a,b,c⟩
  · exact seven_nine_clock_impossible A L H tr
      (three_three_nine_to_seven_nine A L H tr a b c)
  · have pair := three_eight_eleven_to_small_pair A L H tr a b c
    exact eleven_small_pair_impossible A L H tr pair.1 pair.2

theorem returning_phase_eight_fifteen_six_sixteen_eighteen_pair_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (ha : cell (fullRow k R 8) 8=15)
    (hb : cell (fullRow k R 8) 9=6 ∨ cell (fullRow k R 8) 9=16)
    (hc : cell (fullRow k R 8) 10=18)
    (hd : cell (fullRow k R 8) 11=18) : False := by
  have profile := returning_phase_eight_fifteen_prefix_late_profile
    k R hk h hw ha hb hc hd
  apply returning_phase_thirteen_two_fifteen_profiles_impossible k R hk h (by omega)
  rcases profile with ⟨_head,_a11,_b11,a,b,c,_port⟩ |
    ⟨_head,_a11,_b11,a,b,c,_port⟩
  · exact Or.inl ⟨a,b,c⟩
  · exact Or.inr ⟨a,b,c⟩

#print axioms returning_phase_thirteen_two_fifteen_profiles_impossible
#print axioms returning_phase_eight_fifteen_six_sixteen_eighteen_pair_impossible
end NeutralNineCap.EightBulkFifteenPrefixExclusion
