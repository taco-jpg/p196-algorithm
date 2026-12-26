import P196.NeutralNineCap.EightBulkElevenTenThreeFivesPredecessors

/-! Necessary restrictions on the genuine coefficient immediately before6
in the surviving original w11/v6 suffix. The actual phase1 prefix exits1,
while the actual phase3 prefix exits0. Three consecutive physical rows
therefore leave eight predecessor values, with an extra carry condition
when the predecessor is9. This is not an exclusion of the w11/v6 family. -/
namespace NeutralNineCap.EightBulkSixElevenTenThreeFivesOpeningPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkFirstCropFivePrefixAlphabet
open NeutralNineCap.EightBulkFirstCropTenFourPrefix
open NeutralNineCap.EightBulkElevenTenThreeFivesPredecessors

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def PredecessorOptions (u c : Nat) : Prop :=
  u=3 ∨ u=4 ∨ u=8 ∨ (u=9 ∧ c=0) ∨ u=12 ∨ u=13 ∨ u=17 ∨ u=18

private theorem prefix_bound (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J) (t : Nat) (ht : t<7)
    (P S : List Nat) (hs : X t=P++S) : exitCarry P (C t)≤1 :=
  exit_bound P (C t) (h.low_binary t ht) (fun a ha => by
    apply h.source_bounded t ht a
    rw [hs]
    exact List.mem_append_left S ha)

private theorem root_image (u c : Nat) (hu : u≤18) (hc : c≤1) :
    evenTail [u,6,11,10,5,5,5,1,4] c 1 0=
      [6+(u+c)/10+u%10,8,3,6,10,10,6,5,5] := by
  have hq : (u+c)/10≤1 := by omega
  have hd : (6+(u+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (6+(u+c)/10)%10=6+(u+c)/10 :=
    Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem second_image (b c : Nat) (hreset : (b+c)/10=1) :
    oddTail [b,8,3,6,10,10,6,5] c 5=
      [(b+c)%10+b%10,17,6,13,1,1,13,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hreset]

private theorem third_image (a c : Nat) (ha : a≤18) (hc : c≤1) :
    evenTail [a,17,6,13,1,1,13,10] c 1 0=
      [7+(a+c)/10+(a+1)%10,14,10,5,2,5,5,2] := by
  have hq : (a+c)/10≤1 := by omega
  have hd : (17+(a+c)/10)/10=1 := by omega
  have hm : (17+(a+c)/10)%10=7+(a+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem eight_carry_one (c : Nat)
    (h : (8=4 ∧ c=0) ∨ (8=8 ∧ c=1)) : c=1 := by
  rcases h with h4|h8
  · exact False.elim ((by decide : (8 : Nat) ≠ 4) h4.1)
  · exact h8.2

private theorem third_small_options (a c : Nat) (ha : a≤18) (hc : c≤1)
    (h : 7+(a+c)/10+(a+1)%10≤9) :
    a=0 ∨ a=1 ∨ a=9 ∨ a=10 := by
  omega

private theorem scalar_select (u c0 b c1 a c2 : Nat)
    (hu : u≤18) (h0 : c0≤1) (h1 : c1≤1) (ha : a≤18) (h2 : c2≤1)
    (hb : b=6+(u+c0)/10+u%10)
    (hreset : (b+c1)/10=1)
    (he : a=(b+c1)%10+b%10)
    (hsmall : 7+(a+c2)/10+(a+1)%10≤9) :
    PredecessorOptions u c0 := by
  have hopts := third_small_options a c2 ha h2 hsmall
  dsimp only [PredecessorOptions]
  omega

theorem returning_full_six_eleven_opening_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (u : Nat)
    (hroot : word 0++R 0=P++[u,6,11,10,5,5,5,1,4]) :
    PredecessorOptions u (exitCarry P 1) := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[u,6,11,10,5,5,5,1,4] at hroot
  have hu : u≤18 := hW.source_bounded 0 (by decide) u (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := prefix_bound X C _ hW 0 (by decide) P _ hroot
  let B := 6+(u+c0)/10+u%10
  obtain ⟨P1,hw0⟩ := even_window_split P [6,11,10,5,5,5,1,4] u (C 0) 1 0 9
  have h1 : X 1=P1++[B,8,3,6,10,10,6,5] := by
    have he := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
    change P1++evenTail [u,6,11,10,5,5,5,1,4] c0 1 0=X 1++[5] at he
    rw [root_image u c0 hu hc0] at he
    have hh : (P1++[B,8,3,6,10,10,6,5])++[5]=X 1++[5] := by
      simpa only [B,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have h1short : word 1++R 1=(P1++[B])++[8,3,6,10,10,6,5] := by
    simpa only [X,List.append_assoc,List.singleton_append] using h1
  have hprofile := returning_full_phase_one_three_six_predecessor
    k R hk h (P1++[B]) 8 h1short
  have hprefix1 : exitCarry (P1++[B]) 0=1 :=
    eight_carry_one _ hprofile.1
  obtain ⟨Q3,hQ3,hQ30⟩ := hprofile.2
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := prefix_bound X C _ hW 1 (by decide) P1 _ h1
  have hBreset : (B+c1)/10=1 := by
    rw [exit_append] at hprefix1
    change (B+exitCarry P1 0)/10=1 at hprefix1
    exact hprefix1
  let A := (B+c1)%10+B%10
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [B,8,3,6,10,10,6,5] (C 1) 5
  have h2 : X 2=P2++[A,17,6,13,1,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [B,8,3,6,10,10,6,5] c1 5=X 2++[10] at he
    rw [second_image B c1 hBreset] at he
    have hh : (P2++[A,17,6,13,1,1,13,10])++[10]=X 2++[10] := by
      simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hA : A≤18 := hW.source_bounded 2 (by decide) A (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_bound X C _ hW 2 (by decide) P2 _ h2
  let D := 7+(A+c2)/10+(A+1)%10
  obtain ⟨P3,hw2⟩ := even_window_split P2 [17,6,13,1,1,13,10] A (C 2) 1 0 9
  have h3 : X 3=P3++[D,14,10,5,2,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [A,17,6,13,1,1,13,10] c2 1 0=X 3++[2] at he
    rw [third_image A c2 hA hc2] at he
    have hh : (P3++[D,14,10,5,2,5,5])++[2]=X 3++[2] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsame3 : Q3=P3++[D] := by
    have hh : Q3++[14,10,5,2,5,5]=(P3++[D])++[14,10,5,2,5,5] := by
      simpa only [X,List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
    exact List.append_cancel_right hh
  have hDreset : (D+exitCarry P3 0)/10=0 := by
    have hh := hQ30
    rw [hsame3,exit_append] at hh
    change (D+exitCarry P3 0)/10=0 at hh
    exact hh
  have hDsmall : D≤9 := by omega
  change PredecessorOptions u c0
  exact scalar_select u c0 B c1 A c2 hu hc0 hc1 hA hc2 rfl hBreset rfl hDsmall

theorem returning_cap_six_eleven_opening_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (u : Nat)
    (hroot : R 0=P++[u,6,11,10,5,5,5,1,4]) :
    PredecessorOptions u (exitCarry (word 0++P) 1) := by
  have hfull : word 0++R 0=(word 0++P)++[u,6,11,10,5,5,5,1,4] := by
    calc
      word 0++R 0=word 0++(P++[u,6,11,10,5,5,5,1,4]) :=
        congrArg (fun Q : List Nat => word 0++Q) hroot
      _=(word 0++P)++[u,6,11,10,5,5,5,1,4] :=
        (List.append_assoc (word 0) P [u,6,11,10,5,5,5,1,4]).symm
  exact returning_full_six_eleven_opening_predecessor k R hk h (word 0++P) u hfull

#print axioms returning_full_six_eleven_opening_predecessor
#print axioms returning_cap_six_eleven_opening_predecessor
end NeutralNineCap.EightBulkSixElevenTenThreeFivesOpeningPredecessors
