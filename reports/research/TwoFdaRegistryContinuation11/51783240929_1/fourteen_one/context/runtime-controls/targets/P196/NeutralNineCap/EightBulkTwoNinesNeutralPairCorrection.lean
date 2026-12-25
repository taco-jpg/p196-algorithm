import P196.NeutralNineCap.EightBulkTwoNinesFirstCarry
import P196.NeutralNineCap.EightBulkFourThirteenCorridor
import P196.NeutralNineCap.EightBulkRootCharge

/-! A charge-preserving boundary correction that fails the actual clock.
Removing the interior pair [9,9] from [0,7,9,9,5,5,1,4] preserves its
alternating sum and length parity. The shared actual opening prefixes
nevertheless force phase5 suffix [9,9,4] in the proposed corrected family,
whose phase6 terminal is inadmissible. Both returned families below are
hypotheses: no shortened return or exclusion of the original is claimed. -/
namespace NeutralNineCap.EightBulkTwoNinesNeutralPairCorrection
open Agent2Exterior PaperMod11
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "correctionSixTerminalOptions" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenCorridor
    `NeutralNineCap.EightBulkFourThirteenCorridor.phase_six_terminal_options))
macro "correctionSixImage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenCorridor
    `NeutralNineCap.EightBulkFourThirteenCorridor.image6))

/- Expose the exact witness used in Bridge.even_window_split, so two
different suffixes can retain the same actual prefix ports. -/
private theorem even_prefix_window (P A : List Nat) (a l h k j : Nat) :
    window (P++a::A) l h [k+exitCarry (P++a::A) l] [j] [] =
      window P l (exitCarry (a::A).reverse h)
        [(a+exitCarry P l)%10] [j] []++
      evenTail (a::A) (exitCarry P l) h k := by
  unfold window evenTail
  rw [digits_append,List.reverse_append,digits_append,List.reverse_append,
    exit_append]
  simp only [digits,List.drop_succ_cons,List.drop_zero,List.append_nil]
  have hz := List.zipWith_append (f := fun x y : Nat => x+y)
    (l₁ := digits P l++[(a+exitCarry P l)%10])
    (l₂ := [j]++(digits P.reverse (exitCarry (a::A).reverse h)).reverse)
    (l₁' := digits A ((a+exitCarry P l)/10)++[k+exitCarry (a::A) (exitCarry P l)])
    (l₂' := (digits (a::A).reverse h).reverse) (by simp [digits_length])
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using hz

private theorem odd_prefix_window (P T : List Nat) (l k : Nat) :
    window (P++T) l 0 [k+exitCarry (P++T) l] [] [k] =
      NeutralRunInverse.aligned P l (exitCarry T.reverse 0)++
        oddTail T (exitCarry P l) k := by
  rw [odd_window,aligned_append,exit_append]
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left]
  simp only [oddTail,List.append_assoc,Nat.two_mul,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem old_zero (c : Nat) (hc : c≤1) :
    evenTail [0,7,9,9,5,5,1,4] c 1 0=
      [7,16,18,14,10,6,5,5] := by
  have hd : c/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd]

private theorem new_zero (c : Nat) (hc : c≤1) :
    evenTail [0,7,5,5,1,4] c 1 0=[7,12,10,6,5,5] := by
  have hd : c/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd]

private theorem old_one :
    oddTail [7,16,18,14,10,6,5] 0 5=
      [15,13,18,10,1,13,10,10] := by rfl

private theorem new_one :
    oddTail [7,12,10,6,5] 0 5=[15,5,2,13,10,10] := by rfl

private theorem old_two (c : Nat) (hc : c≤1) :
    evenTail [15,13,18,10,1,13,10] c 1 0=
      [10,13,10,2,5,5,2] := by
  have hd : (15+c)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hd]

private theorem new_two (c : Nat) (hc : c≤1) :
    evenTail [15,5,2,13,10] c 1 0=[11,7,6,5,2] := by
  have hd : (15+c)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hd]

private theorem new_three :
    oddTail [11,7,6,5] 1 2=[3,15,12,10,4] := by rfl

private theorem new_four (c : Nat) (hc : c≤1) :
    evenTail [3,15,12,10] c 0 4=[9,9,4,5] := by
  have hd : (3+c)/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd]

private theorem sixth_terminal_options
    (Y : Nat → List Nat) (C J : Nat → Nat) (hY : OpeningWindows Y C J)
    (P : List Nat) (a : Nat) (hy : Y 6=P++[a]) : a=4 ∨ a=13 := by
  have ha : a≤18 := hY.source_bounded 6 (by decide) a (by rw [hy]; simp)
  let c := exitCarry P (C 6)
  have hc : c≤1 := existingTwoNinesEntryPrefixBound
    Y C J hY 6 (by decide) P [a] hy
  obtain ⟨Q,hw⟩ := even_window_split P [] a (C 6) 1 0 (J 6)
  have hh : Q++[(a+c)/10+(a+1)%10]=Y 7++[5] := by
    have he := hw.symm.trans (by simpa only [hy,Nat.zero_add] using hY.window6)
    change Q++evenTail [a] c 1 0=Y 7++[5] at he
    rw [correctionSixImage a c] at he
    exact he
  have ht : (a+c)/10+(a+1)%10=5 := by
    simpa only [List.getLastD_concat] using
      congrArg (fun L : List Nat => L.getLastD 0) hh
  exact correctionSixTerminalOptions a c ha hc ht

/-- The complete actual windows5/6 retain the phase5 border10 and
phase6 border5. No choice of the actual prefix carry repairs this tail. -/
theorem opening_phase_five_nines_four_impossible
    (Y : Nat → List Nat) (C J : Nat → Nat) (hY : OpeningWindows Y C J)
    (P : List Nat) (hy : Y 5=P++[9,9,4]) : False := by
  let c := exitCarry P (C 5)
  have hc : c≤1 := existingTwoNinesEntryPrefixBound
    Y C J hY 5 (by decide) P [9,9,4] hy
  obtain ⟨Q,hw⟩ := odd_window_split P [9,9,4] (C 5) 5
  have he : Q++oddTail [9,9,4] c 5=Y 6++[10] := by
    exact hw.symm.trans (by simpa only [hy] using hY.window5)
  have hbits : c=0 ∨ c=1 := by omega
  rcases hbits with hc0|hc1
  · have ht : oddTail [9,9,4] c 5=[18,18,8,10] := by
      rw [hc0]
      rfl
    have hh : ((Q++[18,18])++[8])++[10]=Y 6++[10] := by
      simpa only [ht,List.append_assoc,List.cons_append,List.nil_append] using he
    have hy6 : Y 6=(Q++[18,18])++[8] := (List.append_cancel_right hh).symm
    have ho := sixth_terminal_options Y C J hY (Q++[18,18]) 8 hy6
    rcases ho with h4|h13 <;> omega
  · have ht : oddTail [9,9,4] c 5=[9,9,9,10] := by
      rw [hc1]
      rfl
    have hh : ((Q++[9,9])++[9])++[10]=Y 6++[10] := by
      simpa only [ht,List.append_assoc,List.cons_append,List.nil_append] using he
    have hy6 : Y 6=(Q++[9,9])++[9] := (List.append_cancel_right hh).symm
    have ho := sixth_terminal_options Y C J hY (Q++[9,9]) 9 hy6
    rcases ho with h4|h13 <;> omega

private theorem paired_opening_impossible
    (X Y : Nat → List Nat) (C J : Nat → Nat)
    (hX : OpeningWindows X C J) (hY : OpeningWindows Y C J)
    (P A1 A3 : List Nat)
    (hx0 : X 0=P++[0,7,9,9,5,5,1,4])
    (hy0 : Y 0=P++[0,7,5,5,1,4])
    (hx1 : X 1=A1++[7,16,18,14,10,6,5])
    (hc1 : exitCarry A1 (C 1)=0)
    (hx3 : X 3=A3++[10,13,10,2,5,5])
    (hc3 : exitCarry A3 (C 3)=1) : False := by
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := existingTwoNinesEntryPrefixBound
    X C J hX 0 (by decide) P _ hx0
  let P1 := window P (C 0) 0 [c0%10] [J 0] []
  have hx1' : X 1=P1++[7,16,18,14,10,6,5] := by
    have hw := even_prefix_window P [7,9,9,5,5,1,4] 0 (C 0) 1 0 (J 0)
    have he := hw.symm.trans (by simpa only [hx0,Nat.zero_add] using hX.window0)
    have hh : P1++evenTail [0,7,9,9,5,5,1,4] c0 1 0=X 1++[5] := by
      simpa only [P1,c0,Nat.zero_add,
        show exitCarry [0,7,9,9,5,5,1,4].reverse 1=0 from rfl] using he
    rw [old_zero c0 hc0] at hh
    have ht : (P1++[7,16,18,14,10,6,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right ht).symm
  have hy1 : Y 1=P1++[7,12,10,6,5] := by
    have hw := even_prefix_window P [7,5,5,1,4] 0 (C 0) 1 0 (J 0)
    have he := hw.symm.trans (by simpa only [hy0,Nat.zero_add] using hY.window0)
    have hh : P1++evenTail [0,7,5,5,1,4] c0 1 0=Y 1++[5] := by
      simpa only [P1,c0,Nat.zero_add,
        show exitCarry [0,7,5,5,1,4].reverse 1=0 from rfl] using he
    rw [new_zero c0 hc0] at hh
    have ht : (P1++[7,12,10,6,5])++[5]=Y 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right ht).symm
  have hP1eq : P1=A1 := List.append_cancel_right (hx1'.symm.trans hx1)
  have hP1 : exitCarry P1 (C 1)=0 := by
    rw [hP1eq]
    exact hc1
  let P2 := NeutralRunInverse.aligned P1 (C 1) 0
  have hx2 : X 2=P2++[15,13,18,10,1,13,10] := by
    have hw := odd_prefix_window P1 [7,16,18,14,10,6,5] (C 1) 5
    have he := hw.symm.trans (by simpa only [hx1'] using hX.window1)
    have hh : P2++oddTail [7,16,18,14,10,6,5] 0 5=X 2++[10] := by
      simpa only [P2,hP1,
        show exitCarry [7,16,18,14,10,6,5].reverse 0=0 from rfl] using he
    rw [old_one] at hh
    have ht : (P2++[15,13,18,10,1,13,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right ht).symm
  have hy2 : Y 2=P2++[15,5,2,13,10] := by
    have hw := odd_prefix_window P1 [7,12,10,6,5] (C 1) 5
    have he := hw.symm.trans (by simpa only [hy1] using hY.window1)
    have hh : P2++oddTail [7,12,10,6,5] 0 5=Y 2++[10] := by
      simpa only [P2,hP1,
        show exitCarry [7,12,10,6,5].reverse 0=0 from rfl] using he
    rw [new_one] at hh
    have ht : (P2++[15,5,2,13,10])++[10]=Y 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right ht).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := existingTwoNinesEntryPrefixBound
    X C J hX 2 (by decide) P2 _ hx2
  let P3 := window P2 (C 2) 1 [(15+c2)%10] [J 2] []
  have hx3' : X 3=P3++[10,13,10,2,5,5] := by
    have hw := even_prefix_window P2 [13,18,10,1,13,10] 15 (C 2) 1 0 (J 2)
    have he := hw.symm.trans (by simpa only [hx2,Nat.zero_add] using hX.window2)
    have hh : P3++evenTail [15,13,18,10,1,13,10] c2 1 0=X 3++[2] := by
      simpa only [P3,c2,
        show exitCarry [15,13,18,10,1,13,10].reverse 1=1 from rfl] using he
    rw [old_two c2 hc2] at hh
    have ht : (P3++[10,13,10,2,5,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right ht).symm
  have hy3 : Y 3=P3++[11,7,6,5] := by
    have hw := even_prefix_window P2 [5,2,13,10] 15 (C 2) 1 0 (J 2)
    have he := hw.symm.trans (by simpa only [hy2,Nat.zero_add] using hY.window2)
    have hh : P3++evenTail [15,5,2,13,10] c2 1 0=Y 3++[2] := by
      simpa only [P3,c2,
        show exitCarry [15,5,2,13,10].reverse 1=1 from rfl] using he
    rw [new_two c2 hc2] at hh
    have ht : (P3++[11,7,6,5])++[2]=Y 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right ht).symm
  have hP3eq : P3=A3 := List.append_cancel_right (hx3'.symm.trans hx3)
  have hP3 : exitCarry P3 (C 3)=1 := by
    rw [hP3eq]
    exact hc3
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [11,7,6,5] (C 3) 2
  have hy4 : Y 4=P4++[3,15,12,10] := by
    have he := hw3.symm.trans (by simpa only [hy3] using hY.window3)
    rw [hP3,new_three] at he
    have ht : (P4++[3,15,12,10])++[4]=Y 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right ht).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := existingTwoNinesEntryPrefixBound
    Y C J hY 4 (by decide) P4 _ hy4
  obtain ⟨P5,hw4⟩ := even_window_split P4 [15,12,10] 3 (C 4) 0 4 (J 4)
  have hy5 : Y 5=P5++[9,9,4] := by
    have he := hw4.symm.trans (by simpa only [hy4] using hY.window4)
    change P5++evenTail [3,15,12,10] c4 0 4=Y 5++[5] at he
    rw [new_four c4 hc4] at he
    have ht : (P5++[9,9,4])++[5]=Y 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right ht).symm
  exact opening_phase_five_nines_four_impossible Y C J hY P5 hy5

/-- This correction passes the exact alternating-sum test and preserves
parity, before any actual transition is considered. -/
theorem neutral_pair_correction_preserves_charge (P : List Nat) :
    alternatingSum (P++[0,7,9,9,5,5,1,4])=
      alternatingSum (P++[0,7,5,5,1,4]) ∧
    (P++[0,7,9,9,5,5,1,4]).length=(P++[0,7,5,5,1,4]).length+2 := by
  have ha : alternatingSum [0,7,9,9,5,5,1,4]=(-10:Int) := by rfl
  have hb : alternatingSum [0,7,5,5,1,4]=(-10:Int) := by rfl
  constructor
  · simp only [alternatingSum_append,ha,hb]
  · simp only [List.length_append,List.length_cons,List.length_nil]
    omega

/-- Removing the interior neutral pair cannot give another complete
return in the unchanged physical frames, even though root charge agrees. -/
theorem no_returning_full_neutral_pair_correction
    (k : Nat) (R S : Nat → List Nat) (hk : 0<k)
    (hR : EightBulkMass.ReturningRightCaps (304*k) R)
    (hS : EightBulkMass.ReturningRightCaps (304*k) S)
    (P : List Nat)
    (hR0 : word 0++R 0=P++[0,7,9,9,5,5,1,4])
    (hS0 : word 0++S 0=P++[0,7,5,5,1,4]) : False := by
  obtain ⟨P1,P3,h1,hc1,h3,hc3⟩ :=
    EightBulkTwoNinesFirstCarry.returning_full_zero_seven_first_carry
      k R hk hR P hR0
  let X : Nat → List Nat := fun t => word t++R t
  let Y : Nat → List Nat := fun t => word t++S t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hX : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk hR
  have hY : OpeningWindows Y C (fun _ => 9) :=
    existingSevenTailOpeningWindows k S hk hS
  exact paired_opening_impossible X Y C (fun _ => 9) hX hY
    P P1 P3 hR0 hS0 h1 hc1 h3 hc3

/-- In the cap-only form the complete fixed bulk remains inside the
shared prefix, including when that free prefix is empty. -/
theorem no_returning_cap_neutral_pair_correction
    (k : Nat) (R S : Nat → List Nat) (hk : 0<k)
    (hR : EightBulkMass.ReturningRightCaps (304*k) R)
    (hS : EightBulkMass.ReturningRightCaps (304*k) S)
    (P : List Nat)
    (hR0 : R 0=P++[0,7,9,9,5,5,1,4])
    (hS0 : S 0=P++[0,7,5,5,1,4]) : False := by
  apply no_returning_full_neutral_pair_correction k R S hk hR hS (word 0++P)
  · simp only [hR0,List.append_assoc]
  · simp only [hS0,List.append_assoc]

#print axioms opening_phase_five_nines_four_impossible
#print axioms neutral_pair_correction_preserves_charge
#print axioms no_returning_full_neutral_pair_correction
#print axioms no_returning_cap_neutral_pair_correction
end NeutralNineCap.EightBulkTwoNinesNeutralPairCorrection
