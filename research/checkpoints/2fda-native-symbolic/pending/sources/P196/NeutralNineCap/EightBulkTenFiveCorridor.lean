import Lean.PrivateName
import P196.NeutralNineCap.EightBulkFiveTailCorridor
import P196.NeutralNineCap.EightBulkTenSuffixTransport

/-! Extend the established positive suffix corridor to an actual
phase1 entry. The later rows remain in the original returned family.
The ten-root adapter uses only the accepted auxiliary OpeningWindows
transport, and never declares the modified first row to be a return. -/
namespace NeutralNineCap.EightBulkTenFiveCorridor
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry
open N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkFiveTailCorridor
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingPhaseOneTenPositive1" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFiveTailCorridor
    `NeutralNineCap.EightBulkFiveTailCorridor.positive1))
macro "existingPhaseOneTenPositive2" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFiveTailCorridor
    `NeutralNineCap.EightBulkFiveTailCorridor.positive2))
macro "existingPhaseOneTenPositive3" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFiveTailCorridor
    `NeutralNineCap.EightBulkFiveTailCorridor.positive3))
macro "existingPhaseOneTenPositive4" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFiveTailCorridor
    `NeutralNineCap.EightBulkFiveTailCorridor.positive4))
macro "existingTenFiveOpening" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTenSuffixTransport
    `NeutralNineCap.EightBulkTenSuffixTransport.one_opening_windows))

/-- The known actual corridor, entered at a specified phase1 prefix.
Each exit belongs to its displayed row and no root coefficient is assumed. -/
def PhaseOneRoute (R : Nat → List Nat) (P1 : List Nat) : Prop :=
  ∃ P2 P3 P4 P5 P6 P7 : List Nat,
    word 2++R 2=P2++[0,3,4,10] ∧
    word 3++R 3=P3++[3,7,5] ∧
    word 4++R 4=P4++[6,14,10] ∧
    word 5++R 5=P5++[11,6] ∧
    word 6++R 6=P6++[3,13] ∧
    word 7++R 7=P7++[7] ∧
    exitCarry P1 0=0 ∧ exitCarry P3 0=0 ∧
    exitCarry P5 0=1 ∧ exitCarry P7 0=0

/-- The actual phase1 image is enough for the entire existing corridor.
The proof reuses the four exact private suffix identities and unchanged
CapFive certificate from FiveTailCorridor, then its actual PreCropCarry
composition. It assumes no replacement of the root row. -/
theorem phase_one_ten_corridor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P1 : List Nat) (hsource : word 1++R 1=P1++[10,1,2,5]) :
    PhaseOneRoute R P1 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have h1 : X 1=P1++[10,1,2,5] := hsource
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro x hx
    apply hW.source_bounded 1 (by decide) x
    rw [h1]
    exact List.mem_append_left [10,1,2,5] hx)

  have hw1 := hW.window1
  rw [h1] at hw1
  obtain ⟨P2,hP2⟩ := odd_window_split P1 [10,1,2,5] (C 1) 5
  have h2 : X 2=P2++[c1,3,4,10] := by
    have he := hP2.symm.trans hw1
    change P2++oddTail [10,1,2,5] c1 5=X 2++[10] at he
    rw [existingPhaseOneTenPositive1 c1 hc1] at he
    have hh : (P2++[c1,3,4,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro x hx
    apply hW.source_bounded 2 (by decide) x
    rw [h2]
    exact List.mem_append_left [c1,3,4,10] hx)
  let p := c1+3
  have hp : p≤4 := by omega

  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨P3,hP3⟩ := even_window_split P2 [3,4,10] c1 (C 2) 1 0 9
  have h3 : X 3=P3++[p,7,5] := by
    have he := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change P3++evenTail [c1,3,4,10] c2 1 0=X 3++[2] at he
    rw [existingPhaseOneTenPositive2 c1 c2 hc1 hc2] at he
    have hh : (P3++[p,7,5])++[2]=X 3++[2] := by
      simpa only [p,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := exit_bound P3 (C 3) (hW.low_binary 3 (by decide)) (by
    intro x hx
    apply hW.source_bounded 3 (by decide) x
    rw [h3]
    exact List.mem_append_left [p,7,5] hx)
  let q := 2*p+c3
  have hqlo : 6≤q := by dsimp only [q,p]; omega
  have hqhi : q≤9 := by omega

  have hw3 := hW.window3
  rw [h3] at hw3
  obtain ⟨P4,hP4⟩ := odd_window_split P3 [p,7,5] (C 3) 2
  have h4 : X 4=P4++[q,14,10] := by
    have he := hP4.symm.trans hw3
    change P4++oddTail [p,7,5] c3 2=X 4++[4] at he
    rw [existingPhaseOneTenPositive3 p c3 hp hc3] at he
    have hh : (P4++[q,14,10])++[4]=X 4++[4] := by
      simpa only [q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := exit_bound P4 (C 4) (hW.low_binary 4 (by decide)) (by
    intro x hx
    apply hW.source_bounded 4 (by decide) x
    rw [h4]
    exact List.mem_append_left [q,14,10] hx)
  let b := (q+1)%10+4+(q+c4)/10

  have hw4 := hW.window4
  rw [h4] at hw4
  obtain ⟨P5,hP5⟩ := even_window_split P4 [14,10] q (C 4) 0 4 9
  have h5 : X 5=P5++[b,6] := by
    have he := hP5.symm.trans hw4
    change P5++evenTail [q,14,10] c4 0 4=X 5++[5] at he
    rw [existingPhaseOneTenPositive4 q c4 hqhi hc4] at he
    have hh : (P5++[b,6])++[5]=X 5++[5] := by
      simpa only [b,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm

  have hqmem : [q,14,10]∈CapFive.ctails4 := by
    have hh : q=6 ∨ q=7 ∨ q=8 ∨ q=9 := by omega
    rcases hh with hq6|hq7|hq8|hq9
    · rw [hq6]; simp [CapFive.ctails4]
    · rw [hq7]; simp [CapFive.ctails4]
    · rw [hq8]; simp [CapFive.ctails4]
    · rw [hq9]; simp [CapFive.ctails4]
  have hgood := (CapFive.check4 [q,14,10] hqmem).2 ⟨c4,by omega⟩
  change Good CapFive.ctails5 5 (evenTail [q,14,10] c4 0 4) at hgood
  rw [existingPhaseOneTenPositive4 q c4 hqhi hc4] at hgood
  have hmem : [b,6]∈CapFive.ctails5 := by
    have hh := hgood.2 (by rfl)
    exact hh
  have hb : b∈[4,5,11,12,13] := by
    simpa [CapFive.ctails5] using hmem

  have e5 := existingCorridorActualEdge k R hk h 5 (by decide)
  have e6 := existingCorridorActualEdge k R hk h 6 (by decide)
  have e7 := existingCorridorActualEdge k R hk h 7 (by decide)
  have e8 := existingCorridorActualEdge k R hk h 8 (by decide)
  have e9 := existingCorridorActualEdge k R hk h 9 (by decide)
  have e10 := existingCorridorActualEdge k R hk h 10 (by decide)
  have hroot5 : wordAt 0 5++R 5=P5++[b,6] := h5
  have hf := EightBulkPreCropCarry.first_crop_precrop_carry 0
    (R 5) (R 6) (R 7) (R 8) (R 9) (R 10) (R 11) P5 b hb hroot5
    e5
    e6
    e7
    e8
    e9
    e10
  have hq6 : q=6 := by
    have hh : (q+1)%10+4+(q+c4)/10=11 := hf.1
    by_cases hq9 : q=9
    · have hd : (q+c4)/10≤1 := by omega
      have hm : (q+1)%10=0 := by omega
      omega
    · have hm : (q+1)%10=q+1 := Nat.mod_eq_of_lt (by omega)
      have hd : (q+c4)/10=0 := Nat.div_eq_of_lt (by omega)
      omega
  have hc10 : c1=0 := by
    dsimp only [q,p] at hq6
    omega
  have hc30 : c3=0 := by
    dsimp only [q,p] at hq6
    omega
  have hc5 : exitCarry P5 (C 5)=1 := by
    have he : lowInAt 0 5=C 5 := rfl
    simpa only [he] using hf.2.1
  have h5' : X 5=P5++[11,6] := by
    simpa only [hf.1] using h5

  have hw5 := hW.window5
  rw [h5'] at hw5
  obtain ⟨P6,hP6⟩ := odd_window_split P5 [11,6] (C 5) 5
  have h6 : X 6=P6++[3,13] := by
    have he := hP6.symm.trans hw5
    rw [hc5] at he
    change P6++[3,13,10]=X 6++[10] at he
    have hh : (P6++[3,13])++[10]=X 6++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  obtain ⟨P7,h7,hc7⟩ := hf.2.2
  have h7' : X 7=P7++[7] := h7
  have hc7' : exitCarry P7 (C 7)=0 := by
    have he : lowInAt 0 7=C 7 := rfl
    simpa only [he] using hc7
  refine ⟨P2,P3,P4,P5,P6,P7,?_,?_,?_,h5',h6,h7',hc10,hc30,hc5,hc7'⟩
  · simpa only [hc10] using h2
  · simpa only [p,hc10,Nat.zero_add] using h3
  · simpa only [hq6] using h4
/-- The accepted one/ten equality transports only the auxiliary
opening windows. All route rows and all carries remain actual rows of R. -/
theorem returning_full_ten_five_corridor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat)
    (hroot : word 0++R 0=P++[a,0,1,10,4]) :
    Corridor (fun t => word t++R t)
      (fun t => if t%2=0 then 1 else 0) P a := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hgate := EightBulkTenSuffixTransport.returning_full_ten_five_tail_gate
    k R hk h P a hroot
  have hp : X 0=(P++[a,0])++[1,10,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hOne := existingTenFiveOpening X C (fun _ => 9) hW (P++[a,0]) hp
  have hw0 : window (P++[9,0,1,1,4]) (C 0) 1
      [exitCarry (P++[9,0,1,1,4]) (C 0)] [9] []=X 1++[5] := by
    simpa [hgate.1,List.append_assoc] using hOne.window0
  have hc0 : exitCarry P (C 0)=1 := hgate.2
  obtain ⟨P1,hP1⟩ := even_window_split P [0,1,1,4] 9 (C 0) 1 0 9
  have h1 : word 1++R 1=P1++[10,1,2,5] := by
    have he := hP1.symm.trans (by simpa only [Nat.zero_add] using hw0)
    rw [hc0] at he
    change P1++[10,1,2,5,5]=X 1++[5] at he
    have hh : (P1++[10,1,2,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  obtain ⟨P2,P3,P4,P5,P6,P7,h2,h3,h4,h5,h6,h7,hc1,hc3,hc5,hc7⟩ :=
    phase_one_ten_corridor k R hk h P1 h1
  exact ⟨hgate,P1,P2,P3,P4,P5,P6,P7,h1,h2,h3,h4,h5,h6,h7,hc1,hc3,hc5,hc7⟩

/-- The free-cap form retains the actual complete collar in its prefix. -/
theorem returning_cap_ten_five_corridor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat) (hroot : R 0=P++[a,0,1,10,4]) :
    Corridor (fun t => word t++R t)
      (fun t => if t%2=0 then 1 else 0) (word 0++P) a := by
  apply returning_full_ten_five_corridor k R hk h (word 0++P) a
  simp only [hroot,List.append_assoc]

#print axioms phase_one_ten_corridor
#print axioms returning_full_ten_five_corridor
#print axioms returning_cap_ten_five_corridor
end NeutralNineCap.EightBulkTenFiveCorridor
