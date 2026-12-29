import P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement

/-! Actual late terminal constraints for the SAME positive 304*k return.
The six-cell trace includes the genuine crops15 and22, their padded last
outputs, exits21/23 and terminal24. All imported project providers are
accepted; their historical source-only comments remain unchanged.
Every entering low carry is the actual scan and stays binary, with no
unlisted left-prefix coefficient fixed.

SOURCE_ONLY_UNCOMPILED. No compiler, kernel or runtime claim is made.
-/
namespace NeutralNineCap.EightBulkLateTerminalBoundary

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkEvenTerminalBoundary
open NeutralNineCap.EightBulkWidthTwoScalarObstruction
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/-- The r-th cap coefficient from the right on the SAME periodic row. -/
abbrev capCell (k : Nat) (R : Nat → List Nat) (u r : Nat) : Nat :=
  (periodicRow (304*k) R u).getD ((R 0).length-r) 0

structure TailTrace (A L H : Nat → Nat → Nat) : Prop where
  low_bound : ∀ u i, L u i≤1
  low : ∀ u i, i≤5 → L u (i+1)=(A u i+L u i)/10
  high : ∀ u i, i≤5 → H u i=(A u i+H u (i+1))/10
  high_end : ∀ u, H u 6=(rightFrameAt u).highIn
  odd : ∀ u, u=11 ∨ u=13 ∨ u=17 ∨ u=19 ∨ u=21 ∨ u=23 →
    ∀ i, i≤5 →
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10
  even : ∀ u, u=12 ∨ u=14 ∨ u=16 ∨ u=18 ∨ u=20 →
    ∀ i, 1≤i → i≤5 →
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10
  crop15 : ∀ i, i≤4 →
    A 16 i=(A 15 (i+1)+L 15 (i+1))%10+
      (A 15 (i+1)+H 15 (i+2))%10
  crop22 : ∀ i, i≤4 →
    A 23 i=(A 22 (i+1)+L 22 (i+1))%10+
      (A 22 i+H 22 (i+1))%10
  pad15 : A 16 5=10+L 15 6
  pad22 : A 23 5=L 22 6+(A 22 5+1)%10
  exit21 : L 21 6=0
  exit23 : L 23 6=0
  terminal24 : 5=L 24 6+(A 24 5+1)%10

private theorem bit_cases (a : Nat) (h : a≤1) : a=0 ∨ a=1 := by
  omega

private theorem zero_quotient_bounded (a l : Nat)
    (h : (a+l)/10=0) : a≤18 := by
  omega

private theorem eight_ten_odd (a l b : Nat)
    (ha : 8≤a) (hb : a≤10) (hl : l≤1)
    (hz : (a+l)/10=0) (hnext : b=(a+l)%10+a%10) :
    16≤b ∧ b≤18 := by
  omega

private theorem crop_twenty_two_arithmetic (a l b : Nat)
    (ha : 16≤a) (hb : a≤18) (hl : l≤1)
    (hnext : b=(a+l)/10+(a+1)%10) : 8≤b ∧ b≤10 := by
  omega

private theorem terminal_twenty_four_impossible (a l : Nat)
    (ha : 16≤a) (hb : a≤18) (hl : l≤1)
    (ht : 5=(a+l)/10+(a+1)%10) : False := by
  have hcandidates : a=16 ∨ a=17 ∨ a=18 := by omega
  rcases hcandidates with rfl | rfl | rfl <;>
    rcases bit_cases l hl with rfl | rfl <;> simp_all

private theorem large_scan (a l : Nat) (ha : 10≤a) (hb : a≤18)
    (hl : l≤1) : (a+l)/10=1 := by
  omega

private theorem scan_zero_le_nine (a l : Nat)
    (hz : (a+l)/10=0) : a≤9 := by
  omega

private theorem scan_nine_zero (l : Nat) (hl : l≤1)
    (hz : (9+l)/10=0) : l=0 := by
  omega

private theorem below_nine_of_ne (a : Nat) (ha : a≤9) (hn : a≠9) :
    a≤8 := by
  omega

private theorem terminal_classification_arithmetic
    (a b c d x y z w : Nat)
    (ha : a ≤ 18)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) (hw : w ≤ 1)
    (h21 : (a + x) / 10 = 0)
    (hb : b = (a + x) % 10 + a % 10)
    (hc : c = (b + y) / 10 + (b + 1) % 10)
    (h23 : (c + z) / 10 = 0)
    (hd : d = (c + z) % 10 + c % 10)
    (h24 : (d + w) / 10 + (d + 1) % 10 = 5) :
    (a = 0 ∧ x = 1 ∧ b = 1 ∧ c = 2 ∧ z = 0 ∧ d = 4) ∨
    (a = 2 ∧ x = 1 ∧ b = 5 ∧ c = 6 ∧ z = 1 ∧ d = 13) ∨
    (a = 5 ∧ x = 0 ∧ b = 10 ∧ c = 2 ∧ z = 0 ∧ d = 4) ∨
    (a = 7 ∧ x = 0 ∧ b = 14 ∧ c = 6 ∧ z = 1 ∧ d = 13) := by
  have ha9 : a≤9 := scan_zero_le_nine a x h21
  have hcandidates : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨
      a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases hcandidates with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bit_cases x hx with rfl | rfl <;>
    rcases bit_cases y hy with rfl | rfl <;>
    rcases bit_cases z hz with rfl | rfl <;>
    rcases bit_cases w hw with rfl | rfl <;> simp_all

theorem late_eight_ten_impossible
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (start : 8≤A 21 5 ∧ A 21 5≤10) : False := by
  have h216 : H 21 6=0 := tr.high_end 21
  have z21 : (A 21 5+L 21 5)/10=0 :=
    (tr.low 21 5 (by decide)).symm.trans tr.exit21
  have r22 : 16≤A 22 5 ∧ A 22 5≤18 :=
    eight_ten_odd (A 21 5) (L 21 5) (A 22 5) start.1 start.2
      (tr.low_bound 21 5) z21
      (by simpa only [h216,Nat.add_zero] using tr.odd 21 (by decide) 5 (by decide))
  have r23 : 8≤A 23 5 ∧ A 23 5≤10 :=
    crop_twenty_two_arithmetic (A 22 5) (L 22 5) (A 23 5)
      r22.1 r22.2 (tr.low_bound 22 5)
      (by simpa only [tr.low 22 5 (by decide)] using tr.pad22)
  have h236 : H 23 6=0 := tr.high_end 23
  have z23 : (A 23 5+L 23 5)/10=0 :=
    (tr.low 23 5 (by decide)).symm.trans tr.exit23
  have r24 : 16≤A 24 5 ∧ A 24 5≤18 :=
    eight_ten_odd (A 23 5) (L 23 5) (A 24 5) r23.1 r23.2
      (tr.low_bound 23 5) z23
      (by simpa only [h236,Nat.add_zero] using tr.odd 23 (by decide) 5 (by decide))
  exact terminal_twenty_four_impossible (A 24 5) (L 24 5)
    r24.1 r24.2 (tr.low_bound 24 5)
    (by simpa only [tr.low 24 5 (by decide)] using tr.terminal24)

theorem tail_terminal_classification
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H) :
    (A 21 5=0 ∧ L 21 5=1 ∧ A 22 5=1 ∧ A 23 5=2 ∧ L 23 5=0 ∧ A 24 5=4) ∨
    (A 21 5=2 ∧ L 21 5=1 ∧ A 22 5=5 ∧ A 23 5=6 ∧ L 23 5=1 ∧ A 24 5=13) ∨
    (A 21 5=5 ∧ L 21 5=0 ∧ A 22 5=10 ∧ A 23 5=2 ∧ L 23 5=0 ∧ A 24 5=4) ∨
    (A 21 5=7 ∧ L 21 5=0 ∧ A 22 5=14 ∧ A 23 5=6 ∧ L 23 5=1 ∧ A 24 5=13) := by
  have h216 : H 21 6=0 := tr.high_end 21
  have h236 : H 23 6=0 := tr.high_end 23
  have h21 : (A 21 5+L 21 5)/10=0 :=
    (tr.low 21 5 (by decide)).symm.trans tr.exit21
  have h23 : (A 23 5+L 23 5)/10=0 :=
    (tr.low 23 5 (by decide)).symm.trans tr.exit23
  exact terminal_classification_arithmetic
    (A 21 5) (A 22 5) (A 23 5) (A 24 5)
    (L 21 5) (L 22 5) (L 23 5) (L 24 5)
    (zero_quotient_bounded _ _ h21)
    (tr.low_bound 21 5) (tr.low_bound 22 5)
    (tr.low_bound 23 5) (tr.low_bound 24 5) h21
    (by simpa only [h216,Nat.add_zero] using tr.odd 21 (by decide) 5 (by decide))
    (by simpa only [tr.low 22 5 (by decide)] using tr.pad22) h23
    (by simpa only [h236,Nat.add_zero] using tr.odd 23 (by decide) 5 (by decide))
    (by simpa only [tr.low 24 5 (by decide)] using tr.terminal24.symm)

private theorem tail_last_five_lows
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (last : A 21 5=5) : L 21 5=0 ∧ L 23 5=0 := by
  have cls := tail_terminal_classification A L H tr
  rcases cls with h0 | h2 | h5 | h7
  · have bad : (5 : Nat)=0 := last.symm.trans h0.1
    cases bad
  · have bad : (5 : Nat)=2 := last.symm.trans h2.1
    cases bad
  · exact ⟨h5.2.1,h5.2.2.2.2.1⟩
  · have bad : (5 : Nat)=7 := last.symm.trans h7.1
    cases bad

private theorem tail_last_seven_low
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (last : A 21 5=7) : L 21 5=0 := by
  have cls := tail_terminal_classification A L H tr
  rcases cls with h0 | h2 | h5 | h7
  · have bad : (7 : Nat)=0 := last.symm.trans h0.1
    cases bad
  · have bad : (7 : Nat)=2 := last.symm.trans h2.1
    cases bad
  · have bad : (7 : Nat)=5 := last.symm.trans h5.1
    cases bad
  · exact h7.2.1

theorem tail_last_five_penult_le_eight
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (last : A 21 5=5) : A 21 4≤8 := by
  have lows := tail_last_five_lows A L H tr last
  have scan21 : (A 21 4+L 21 4)/10=0 :=
    (tr.low 21 4 (by decide)).symm.trans lows.1
  have bound : A 21 4≤9 := scan_zero_le_nine _ _ scan21
  have notNine : A 21 4≠9 := by
    intro nine
    have l214 : L 21 4=0 :=
      scan_nine_zero (L 21 4) (tr.low_bound 21 4)
        (by simpa only [nine] using scan21)
    have h216 : H 21 6=0 := tr.high_end 21
    have h215 : H 21 5=0 := by
      simpa only [last,h216] using tr.high 21 5 (by decide)
    have a224 : A 22 4=18 := by
      simpa only [nine,l214,h215] using tr.odd 21 (by decide) 4 (by decide)
    have a225 : A 22 5=10 := by
      simpa only [last,lows.1,h216] using tr.odd 21 (by decide) 5 (by decide)
    have h226 : H 22 6=1 := tr.high_end 22
    have h225 : H 22 5=1 := by
      simpa only [a225,h226] using tr.high 22 5 (by decide)
    have l225raw : L 22 5=(18+L 22 4)/10 := by
      simpa only [a224] using tr.low 22 4 (by decide)
    have l225 : L 22 5=1 := l225raw.trans
      (large_scan 18 (L 22 4) (by decide) (by decide) (tr.low_bound 22 4))
    have a234 : A 23 4=10 := by
      simpa only [a225,l225,a224,h225] using tr.crop22 4 (by decide)
    have l235raw : L 23 5=(10+L 23 4)/10 := by
      simpa only [a234] using tr.low 23 4 (by decide)
    have l235 : L 23 5=1 := l235raw.trans
      (large_scan 10 (L 23 4) (by decide) (by decide) (tr.low_bound 23 4))
    have bad : (0 : Nat)=1 := lows.2.symm.trans l235
    cases bad
  exact below_nine_of_ne (A 21 4) bound notNine

theorem tail_last_seven_penult_le_nine
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (last : A 21 5=7) : A 21 4≤9 := by
  have low := tail_last_seven_low A L H tr last
  exact scan_zero_le_nine (A 21 4) (L 21 4)
    ((tr.low 21 4 (by decide)).symm.trans low)

macro "q18LateEvenRaw" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkEvenTerminalBoundary
    `NeutralNineCap.EightBulkEvenTerminalBoundary.window_terminal_head))

private theorem drop_head_get (Q : List Nat) (j : Nat) :
    (Q.drop j).headD 0=Q.getD j 0 := by
  induction Q generalizing j with
  | nil => cases j <;> rfl
  | cons a Q ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

def tailCell (k : Nat) (R : Nat → List Nat) (u i : Nat) : Nat :=
  cell (fullRow k R u) (2+(R 0).length+i)

def tailLow (k : Nat) (R : Nat → List Nat) (u i : Nat) : Nat :=
  lowAt (fullRow k R u) (rightFrameAt u).lowIn (2+(R 0).length+i)

def tailHigh (k : Nat) (R : Nat → List Nat) (u i : Nat) : Nat :=
  highAt (fullRow k R u) (rightFrameAt u).highIn (2+(R 0).length+i)

private theorem length_six_nonempty (Q : List Nat) (j : Nat)
    (hlen : Q.length=j+6) : Q≠[] := by
  intro hn
  have hzero : Q.length=0 := congrArg List.length hn
  omega

theorem actual_tail_trace
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length) :
    TailTrace (tailCell k R) (tailLow k R) (tailHigh k R) := by
  let Q := fun u => fullRow k R u
  let j := 2+(R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+6 := by
    have hb0 := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simpa only [Q,fullRow,List.length_append,hb0,hr,j] using
      (existingCarry06AnchorLength 2 (R 0).length 6 (by decide))
  have hL (u i : Nat) : L u i≤1 :=
    existingPhaseElevenLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hlow (u i : Nat) (hi : i≤5) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
      (by rw [hlen] <;> exact existingCarry06TailLt j 5 i hi)
    simpa only [A,L,Nat.add_assoc] using hh
  have hhigh (u i : Nat) (hi : i≤5) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn (j+i)
      (by rw [hlen] <;> exact existingCarry06TailLt j 5 i hi)
    simpa only [A,H,Nat.add_assoc] using hh
  have hhighEnd (u : Nat) : H u 6=(rightFrameAt u).highIn := by
    change exitCarry ((Q u).drop (j+6)).reverse (rightFrameAt u).highIn=_
    rw [←hlen u,List.drop_length] <;> rfl
  have hlowEnd (u : Nat) : L u 6=exitCarry (Q u) (rightFrameAt u).lowIn := by
    change exitCarry ((Q u).take (j+6)) (rightFrameAt u).lowIn=_
    rw [←hlen u,List.take_length]
  have hlast (u : Nat) : (Q u).reverse.headD 0=A u 5 :=
    existingPhaseNineRefinementReverseHead (Q u) (j+5) (by rw [hlen])
  have hodd (u : Nat) (hu : u=11 ∨ u=13 ∨ u=17 ∨ u=19 ∨ u=21 ∨ u=23)
      (i : Nat) (hi : i≤5) :
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10 := by
    have crop : (rightFrameAt u).targetLeft.length=0 := by
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have parity : ¬u%2=0 := by
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
      (hedge u) (existingCarry06AnchorPositive 2 (R 0).length i (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 5 i hi)
      (by rw [crop] <;> exact Nat.zero_le _)
      (by rw [crop,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 5 i hi)
    simpa only [A,L,H,cell,crop,Nat.sub_zero,parity,ite_false,Nat.add_assoc] using hs
  have heven (u : Nat) (hu : u=12 ∨ u=14 ∨ u=16 ∨ u=18 ∨ u=20)
      (i : Nat) (hi : 1≤i) (hi5 : i≤5) :
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10 := by
    have crop : (rightFrameAt u).targetLeft.length=0 := by
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> rfl
    have parity : u%2=0 := by
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> decide
    have hj : j+i-1=j+(i-1) := existingCarry06PredecessorIndex j i hi
    have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
      (hedge u) (existingCarry06AnchorPositive 2 (R 0).length i (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 5 i hi5)
      (by rw [crop] <;> exact Nat.zero_le _)
      (by rw [crop,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 5 i hi5)
    simpa only [A,L,H,cell,crop,Nat.sub_zero,parity,ite_true,hj] using hs
  have crop15 (i : Nat) (hi : i≤4) :
      A 16 i=(A 15 (i+1)+L 15 (i+1))%10+
        (A 15 (i+1)+H 15 (i+2))%10 := by
    have crop : (rightFrameAt 15).targetLeft.length=1 := rfl
    have parity : ¬15%2=0 := by decide
    have hj : j+(i+1)-1=j+i :=
      existingCarry06PredecessorIndex j (i+1) (Nat.succ_pos i)
    have hs := right_cap_interior_step 15 (j+(i+1)) (Q 15) (Q 16)
      (hedge 15) (existingCarry06AnchorPositive 2 (R 0).length (i+1) (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 5 (i+1) (Nat.succ_le_succ hi))
      (by
        rw [crop]
        exact existingCarry06AnchorPositive 2 (R 0).length (i+1) (by decide))
      (by rw [crop,hj,hlen] <;> exact existingCarry06TailLt j 5 i (Nat.le_trans hi (by decide : 4≤5)))
    simpa only [A,L,H,cell,crop,hj,parity,ite_false,Nat.add_assoc] using hs
  have crop22 (i : Nat) (hi : i≤4) :
      A 23 i=(A 22 (i+1)+L 22 (i+1))%10+
        (A 22 i+H 22 (i+1))%10 := by
    have crop : (rightFrameAt 22).targetLeft.length=1 := rfl
    have parity : 22%2=0 := by decide
    have hj : j+(i+1)-1=j+i :=
      existingCarry06PredecessorIndex j (i+1) (Nat.succ_pos i)
    have hs := right_cap_interior_step 22 (j+(i+1)) (Q 22) (Q 23)
      (hedge 22) (existingCarry06AnchorPositive 2 (R 0).length (i+1) (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 5 (i+1) (Nat.succ_le_succ hi))
      (by
        rw [crop]
        exact existingCarry06AnchorPositive 2 (R 0).length (i+1) (by decide))
      (by rw [crop,hj,hlen] <;> exact existingCarry06TailLt j 5 i (Nat.le_trans hi (by decide : 4≤5)))
    simpa only [A,L,H,cell,crop,hj,parity,ite_true,Nat.add_assoc] using hs
  have raw16 : A 16 5=10+L 15 6 := by
    have he : exitCarry (Q 15) (rightFrameAt 15).lowIn≤1 :=
      exit_bound (Q 15) (rightFrameAt 15).lowIn (low_in_le 15) (hedge 15).1
    have fhi : (rightFrameAt 15).highIn=0 := rfl
    have fl0 : (rightFrameAt 15).lowHead0=[5] := rfl
    have fl1 : (rightFrameAt 15).lowHead1=[6] := rfl
    have fh0 : (rightFrameAt 15).highLeft0=[] := rfl
    have fh1 : (rightFrameAt 15).highLeft1=[] := rfl
    have fr0 : (rightFrameAt 15).highRight0=[5] := rfl
    have fr1 : (rightFrameAt 15).highRight1=[5] := rfl
    have hpad : (if exitCarry (Q 15) (rightFrameAt 15).lowIn=0
        then (rightFrameAt 15).lowHead0 else (rightFrameAt 15).lowHead1)=
        [5+exitCarry (Q 15) (rightFrameAt 15).lowIn] := by
      rcases bit_cases _ he with hb | hb
      · simpa only [hb,ite_true,Nat.add_zero] using fl0
      · simpa only [hb,Nat.one_ne_zero,ite_false] using fl1
    have hwin : frameWindow (rightFrameAt 15) (Q 15)=
        window (Q 15) (rightFrameAt 15).lowIn 0
          [5+exitCarry (Q 15) (rightFrameAt 15).lowIn] [] [5] := by
      simp only [frameWindow,hpad,fh0,fh1,fr0,fr1,fhi,ite_self]
    have hraw : (frameWindow (rightFrameAt 15) (Q 15)).getD (Q 15).length 0=
        10+exitCarry (Q 15) (rightFrameAt 15).lowIn := by
      rw [hwin]
      have hh := existingPhaseNineRefinementOddRaw (Q 15) (rightFrameAt 15).lowIn 0
        (5+exitCarry (Q 15) (rightFrameAt 15).lowIn) 5
      exact hh.trans (existingCarry06RawFive (exitCarry (Q 15) (rightFrameAt 15).lowIn))
    have hout := (hedge 15).2.2.1
    change frameWindow (rightFrameAt 15) (Q 15)=
      (rightFrameAt 15).targetLeft++Q 16++[] at hout
    have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
    have hj : (rightFrameAt 15).targetLeft.length+(j+5)=(Q 15).length := by
      rw [hc,hlen]
      exact existingCarry06CropLength j 5
    have hm := existingPhaseElevenMiddleGet (rightFrameAt 15).targetLeft (Q 16) []
      (j+5) (by rw [hlen] <;> exact existingCarry06TailLt j 5 5 (by decide))
    rw [hj] at hm
    have hh := congrArg (fun W : List Nat => W.getD (Q 15).length 0) hout
    have ht : (frameWindow (rightFrameAt 15) (Q 15)).getD (Q 15).length 0=A 16 5 :=
      hh.trans hm
    rw [hlowEnd]
    exact ht.symm.trans hraw
  have raw23 : A 23 5=L 22 6+(A 22 5+1)%10 := by
    have he : exitCarry (Q 22) (rightFrameAt 22).lowIn≤1 :=
      exit_bound (Q 22) (rightFrameAt 22).lowIn (low_in_le 22) (hedge 22).1
    have hQ : Q 22≠[] := length_six_nonempty (Q 22) j (hlen 22)
    have fhi : (rightFrameAt 22).highIn=1 := rfl
    have fl0 : (rightFrameAt 22).lowHead0=[0] := rfl
    have fl1 : (rightFrameAt 22).lowHead1=[1] := rfl
    have fh0 : (rightFrameAt 22).highLeft0=[highA 22] := rfl
    have fh1 : (rightFrameAt 22).highLeft1=[highA 22] := rfl
    have fr0 : (rightFrameAt 22).highRight0=[] := rfl
    have fr1 : (rightFrameAt 22).highRight1=[] := rfl
    have hpad : (if exitCarry (Q 22) (rightFrameAt 22).lowIn=0
        then (rightFrameAt 22).lowHead0 else (rightFrameAt 22).lowHead1)=
        [exitCarry (Q 22) (rightFrameAt 22).lowIn] := by
      rcases bit_cases _ he with hb | hb
      · simpa only [hb,ite_true] using fl0
      · simpa only [hb,Nat.one_ne_zero,ite_false] using fl1
    have hwin : frameWindow (rightFrameAt 22) (Q 22)=
        window (Q 22) (rightFrameAt 22).lowIn 1
          [exitCarry (Q 22) (rightFrameAt 22).lowIn] [highA 22] [] := by
      simp only [frameWindow,hpad,fh0,fh1,fr0,fr1,fhi,ite_self]
    have hraw : (frameWindow (rightFrameAt 22) (Q 22)).getD (Q 22).length 0=
        exitCarry (Q 22) (rightFrameAt 22).lowIn+(A 22 5+1)%10 := by
      rw [hwin]
      have hh := q18LateEvenRaw (Q 22)
        [exitCarry (Q 22) (rightFrameAt 22).lowIn] []
        (rightFrameAt 22).lowIn 1 (highA 22) hQ
        (by intro hn; cases hn)
      simpa only [drop_head_get,hlast 22] using hh
    have hout := (hedge 22).2.2.1
    change frameWindow (rightFrameAt 22) (Q 22)=
      (rightFrameAt 22).targetLeft++Q 23++[] at hout
    have hc : (rightFrameAt 22).targetLeft.length=1 := rfl
    have hj : (rightFrameAt 22).targetLeft.length+(j+5)=(Q 22).length := by
      rw [hc,hlen]
      exact existingCarry06CropLength j 5
    have hm := existingPhaseElevenMiddleGet (rightFrameAt 22).targetLeft (Q 23) []
      (j+5) (by rw [hlen] <;> exact existingCarry06TailLt j 5 5 (by decide))
    rw [hj] at hm
    have hh := congrArg (fun W : List Nat => W.getD (Q 22).length 0) hout
    have ht : (frameWindow (rightFrameAt 22) (Q 22)).getD (Q 22).length 0=A 23 5 :=
      hh.trans hm
    rw [hlowEnd]
    exact ht.symm.trans hraw
  have exit21 : L 21 6=0 := by
    rw [hlowEnd]
    exact existingPhaseNineRefinementOddExit (rightFrameAt 21) (Q 21) (Q 22) 5
      (low_in_le 21) (hedge 21) (by rw [hlen,hlen])
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have exit23 : L 23 6=0 := by
    rw [hlowEnd]
    exact existingPhaseNineRefinementOddExit (rightFrameAt 23) (Q 23) (Q 24) 5
      (low_in_le 23) (hedge 23) (by rw [hlen,hlen])
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have term24 : 5=L 24 6+(A 24 5+1)%10 := by
    have ht := NeutralNineCap.EightBulkEvenTerminalBoundary.even_edge_last_output
      24 (periodicRow (304*k) R 24) (Q 25)
      (by rw [existingPhaseElevenWidth k R hk h 24]
          exact Nat.lt_of_lt_of_le (by decide : 0<6) hw)
      (hedge 24) (by rfl) (by rfl)
      (by change (Q 24).length=(Q 25).length; rw [hlen,hlen])
    change 5=0+exitCarry (Q 24) (rightFrameAt 24).lowIn+
      ((Q 24).reverse.headD 0+1)%10 at ht
    simpa only [Nat.zero_add,←hlowEnd 24,hlast 24] using ht
  change TailTrace A L H
  exact ⟨hL,hlow,hhigh,hhighEnd,hodd,heven,crop15,crop22,raw16,raw23,exit21,exit23,term24⟩

theorem actual_tail_cap
    (k : Nat) (R : Nat → List Nat) (hw : 6≤(R 0).length)
    (u i : Nat) (hi : i≤5) :
    tailCell k R u i=capCell k R u (6-i) := by
  have hb : (word u).length=8 := (existingPhaseElevenPorts u).1
  have hj : 2+(R 0).length+i=(word u).length+((R 0).length-(6-i)) := by
    rw [hb]
    exact existingCarry06CapIndex 2 (R 0).length 6 i (by decide)
      hw (Nat.le_trans hi (by decide : 5≤6))
  change (word u++periodicRow (304*k) R u).getD (2+(R 0).length+i) 0=
    (periodicRow (304*k) R u).getD ((R 0).length-(6-i)) 0
  rw [hj]
  exact existingPhaseElevenAppendGet (word u) (periodicRow (304*k) R u)
    ((R 0).length-(6-i))

/-- Full actual terminal classification for this SAME returning row.
The entering low carries at phases22 and24 remain arbitrary binary
actual scans. This is a necessary profile, not an occurrence assertion. -/
theorem returning_phase_twenty_one_terminal_classification
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length) :
    (capCell k R 21 1=0 ∧
      lowAt (fullRow k R 21) (rightFrameAt 21).lowIn (2+(R 0).length+5)=1 ∧
      capCell k R 22 1=1 ∧ capCell k R 23 1=2 ∧
      lowAt (fullRow k R 23) (rightFrameAt 23).lowIn (2+(R 0).length+5)=0 ∧
      capCell k R 24 1=4) ∨
    (capCell k R 21 1=2 ∧
      lowAt (fullRow k R 21) (rightFrameAt 21).lowIn (2+(R 0).length+5)=1 ∧
      capCell k R 22 1=5 ∧ capCell k R 23 1=6 ∧
      lowAt (fullRow k R 23) (rightFrameAt 23).lowIn (2+(R 0).length+5)=1 ∧
      capCell k R 24 1=13) ∨
    (capCell k R 21 1=5 ∧
      lowAt (fullRow k R 21) (rightFrameAt 21).lowIn (2+(R 0).length+5)=0 ∧
      capCell k R 22 1=10 ∧ capCell k R 23 1=2 ∧
      lowAt (fullRow k R 23) (rightFrameAt 23).lowIn (2+(R 0).length+5)=0 ∧
      capCell k R 24 1=4) ∨
    (capCell k R 21 1=7 ∧
      lowAt (fullRow k R 21) (rightFrameAt 21).lowIn (2+(R 0).length+5)=0 ∧
      capCell k R 22 1=14 ∧ capCell k R 23 1=6 ∧
      lowAt (fullRow k R 23) (rightFrameAt 23).lowIn (2+(R 0).length+5)=1 ∧
      capCell k R 24 1=13) := by
  have tr := actual_tail_trace k R hk h hw
  have result := tail_terminal_classification
    (tailCell k R) (tailLow k R) (tailHigh k R) tr
  simpa only [actual_tail_cap k R hw 21 5 (by decide),
    actual_tail_cap k R hw 22 5 (by decide),
    actual_tail_cap k R hw 23 5 (by decide),
    actual_tail_cap k R hw 24 5 (by decide),tailLow] using result

/-- Shared actual terminal obstruction. The last coefficient at phase21
is bounded on this SAME return; every subsequent entering low carry stays
free subject to its actual binary scan. The proof uses exits21/23, the
padded crop22 output, and terminal24. -/
theorem returning_phase_twenty_one_last_eight_to_ten_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (h8 : 8≤capCell k R 21 1)
    (h10 : capCell k R 21 1≤10) : False := by
  have last : tailCell k R 21 5=capCell k R 21 1 :=
    actual_tail_cap k R hw 21 5 (by decide)
  exact late_eight_ten_impossible (tailCell k R) (tailLow k R) (tailHigh k R)
    (actual_tail_trace k R hk h hw)
    ⟨(by rw [last]; exact h8),(by rw [last]; exact h10)⟩

/-- The terminal constraints bound the actual penultimate coefficient;
no coefficient farther left is prescribed. -/
theorem returning_phase_twenty_one_last_five_penult_le_eight
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length) (last : capCell k R 21 1=5) :
    capCell k R 21 2≤8 := by
  have tr := actual_tail_trace k R hk h hw
  have lastT : tailCell k R 21 5=5 :=
    (actual_tail_cap k R hw 21 5 (by decide)).trans last
  have result := tail_last_five_penult_le_eight
    (tailCell k R) (tailLow k R) (tailHigh k R) tr lastT
  simpa only [actual_tail_cap k R hw 21 4 (by decide)] using result

/-- The terminal constraints bound the actual penultimate coefficient;
no coefficient farther left is prescribed. -/
theorem returning_phase_twenty_one_last_seven_penult_le_nine
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length) (last : capCell k R 21 1=7) :
    capCell k R 21 2≤9 := by
  have tr := actual_tail_trace k R hk h hw
  have lastT : tailCell k R 21 5=7 :=
    (actual_tail_cap k R hw 21 5 (by decide)).trans last
  have result := tail_last_seven_penult_le_nine
    (tailCell k R) (tailLow k R) (tailHigh k R) tr lastT
  simpa only [actual_tail_cap k R hw 21 4 (by decide)] using result

#print axioms late_eight_ten_impossible
#print axioms tail_terminal_classification
#print axioms tail_last_five_penult_le_eight
#print axioms tail_last_seven_penult_le_nine
#print axioms actual_tail_trace
#print axioms actual_tail_cap
#print axioms returning_phase_twenty_one_terminal_classification
#print axioms returning_phase_twenty_one_last_eight_to_ten_impossible
#print axioms returning_phase_twenty_one_last_five_penult_le_eight
#print axioms returning_phase_twenty_one_last_seven_penult_le_nine
end NeutralNineCap.EightBulkLateTerminalBoundary
