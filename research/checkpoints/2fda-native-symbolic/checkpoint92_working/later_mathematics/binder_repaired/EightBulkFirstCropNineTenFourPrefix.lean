import Lean.PrivateName
import P196.NeutralNineCap.EightBulkPhaseNineTwoTensObstruction
import P196.NeutralNineCap.EightBulkFirstCropTenFourPrefix

/-! A correlated predecessor restriction one cell before the actual
phase7 [9,10,4,5] suffix. The genuine crop7 and subsequent phase8
prefixes are retained, including their separate zero carries. -/
namespace NeutralNineCap.EightBulkFirstCropNineTenFourPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth
open NeutralNineCap.EightBulkFirstCropTenFourPrefix

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem bit_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem prefix_bound (r t : Nat) (P S X : List Nat)
    (h : Accept (rightFrameAtCut r t) (P++S) X) :
    exitCarry P (lowInAt r t)≤1 :=
  exit_bound P (lowInAt r t) (lowInAt_le r t)
    (fun a ha => h.1 a (List.mem_append_left S ha))

private theorem aligned_seven (P : List Nat) (l n : Nat)
    (hq : (n+exitCarry P l)/10=0) :
    aligned (P++[n,9,10,4,5]) l 0=
      aligned P l ((n+1)/10)++
        [(n+exitCarry P l)%10+(n+1)%10,9,0,9,10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem nine_carry_zero (c : Nat) (h : TenFourOptions 9 c) : c=0 := by
  rcases h with h4|h8|h9|h13|h14|h18
  · exact False.elim ((by decide : (9 : Nat)≠4) h4.1)
  · exact False.elim ((by decide : (9 : Nat)≠8) h8.1)
  · exact h9.2
  · exact False.elim ((by decide : (9 : Nat)≠13) h13.1)
  · exact False.elim ((by decide : (9 : Nat)≠14) h14.1)
  · exact False.elim ((by decide : (9 : Nat)≠18) h18)

private theorem crop_length_impossible (n : Nat) (h : 6=1+(8+n)) : False := by omega

private theorem quotient_bound (a c : Nat) (ha : a≤18) (hc : c≤1) :
    (a+c)/10≤1 := by omega

private theorem image8_zero (a c : Nat) (hq : (a+c)/10=0) :
    evenTail [a,9,0,9,10,10] c 0 4=[9+a%10,9,10,0,2,5] := by
  simp [evenTail,digits,exitCarry,hq]

private theorem image8_one (a c : Nat) (hq : (a+c)/10=1) :
    evenTail [a,9,0,9,10,10] c 0 4=[a%10,10,10,0,2,5] := by
  simp [evenTail,digits,exitCarry,hq]

private theorem preceding_selection (n c d e : Nat)
    (hn : 4≤n)
    (hq : (n+c)/10=0)
    (hd : d=(n+c)%10+(n+1)%10)
    (hreset : (d+e)/10=0) :
    (n=4 ∨ n=9) ∧ c=0 ∧ d=9 ∧ e=0 := by
  have hn9 : n≤9 := by omega
  by_cases h9 : n=9
  · have hc0 : c=0 := by omega
    have hd9 : d=9 := by simpa only [h9,hc0] using hd
    have he0 : e=0 := by omega
    exact ⟨Or.inr h9,hc0,hd9,he0⟩
  · have hn8 : n≤8 := by omega
    have hm : (n+c)%10=n+c := Nat.mod_eq_of_lt (by omega)
    have hr : (n+1)%10=n+1 := Nat.mod_eq_of_lt (by omega)
    rw [hm,hr] at hd
    have hn4 : n=4 := by omega
    have hc0 : c=0 := by omega
    have hd9 : d=9 := by omega
    have he0 : e=0 := by omega
    exact ⟨Or.inl hn4,hc0,hd9,he0⟩

private theorem actual_eighth_prefix (r : Nat) (R7 R8 R9 P : List Nat) (n : Nat)
    (hroot : wordAt r 7++R7=P++[n,9,10,4,5])
    (hq : (n+exitCarry P (lowInAt r 7))/10=0)
    (h7 : Accept (rightFrameAtCut r 7) (wordAt r 7++R7) (wordAt r 8++R8))
    (h8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R8) (wordAt r 9++R9)) :
    ∃ P8, wordAt r 8++R8=P8++
      [(n+exitCarry P (lowInAt r 7))%10+(n+1)%10,9,0,9,10,10] := by
  have hcrop := (EightBulkOuterTail.first_crop_outer_tail r R7 R8 R9 h7 h8).2.2.2
  rw [hroot,aligned_seven P (lowInAt r 7) n hq] at hcrop
  cases hp : aligned P (lowInAt r 7) ((n+1)/10) with
  | nil =>
    rw [hp] at hcrop
    have hl := congrArg List.length hcrop
    have hbad : 6=1+(8+R8.length) := by
      simpa only [List.length_append,List.length_cons,List.length_nil,
        wordAt_length,Nat.zero_add,Nat.add_zero,Nat.reduceAdd] using hl
    exact False.elim (crop_length_impossible R8.length hbad)
  | cons v P8 =>
    rw [hp] at hcrop
    refine ⟨P8,?_⟩
    have hh := congrArg List.tail hcrop
    simpa only [List.cons_append,List.tail_cons,List.append_assoc,List.nil_append] using hh.symm

/-- The true phase7 prefix before [n,9,10,4,5] and the true phase8
prefix both reset. The two surviving predecessors share the same
following rows; the phase9 prefix is not replaced by an arbitrary carry. -/
theorem phase7_nine_ten_four_prefix_options
    (r : Nat) (R : Nat → List Nat) (P : List Nat) (n : Nat) (hn : 4≤n)
    (hroot : wordAt r 7++R 7=P++[n,9,10,4,5])
    (hsteps : ∀ t, 7≤t → t<19 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    (n=4 ∨ n=9) ∧ exitCarry P (lowInAt r 7)=0 ∧
    ∃ P8 P9,
      wordAt r 8++R 8=P8++[9,9,0,9,10,10] ∧
      exitCarry P8 (lowInAt r 8)=0 ∧
      wordAt r 9++R 9=P9++[18,9,10,0,2] := by
  have h7 := hsteps 7 (by decide) (by decide)
  have h8 := hsteps 8 (by decide) (by decide)
  have h9 := hsteps 9 (by decide) (by decide)
  have hshort7 : wordAt r 7++R 7=(P++[n])++[9,10,4,5] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hoptions := phase7_ten_four_prefix_options r
    (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13) (R 14) (R 15)
    (P++[n]) 9 hshort7 h7 h8 h9
    (hsteps 10 (by decide) (by decide))
    (hsteps 11 (by decide) (by decide))
    (hsteps 12 (by decide) (by decide))
    (hsteps 13 (by decide) (by decide))
    (hsteps 14 (by decide) (by decide))
  have hafter := nine_carry_zero (exitCarry (P++[n]) (lowInAt r 7)) hoptions
  let c7 := exitCarry P (lowInAt r 7)
  have hq7 : (n+c7)/10=0 := by
    simpa only [exit_append,exitCarry,c7] using hafter
  let D := (n+c7)%10+(n+1)%10
  obtain ⟨P8,hX8⟩ := actual_eighth_prefix r (R 7) (R 8) (R 9) P n hroot hq7 h7 h8
  change wordAt r 8++R 8=P8++[D,9,0,9,10,10] at hX8
  have h8' : Accept (rightFrameAtCut r 8) (P8++[D,9,0,9,10,10])
      (wordAt r 9++R 9) := by
    rw [←hX8]
    exact h8
  have hD : D≤18 := h8'.1 D (by simp)
  let c8 := exitCarry P8 (lowInAt r 8)
  have hc8 : c8≤1 := prefix_bound r 8 P8 [D,9,0,9,10,10] (wordAt r 9++R 9) h8'
  have hw8 := existingCorridorAdvanceWindow8 r (P8++[D,9,0,9,10,10])
    (wordAt r 9++R 9) h8'
  obtain ⟨P9,hP9⟩ := even_window_split P8 [9,0,9,10,10] D
    (lowInAt r 8) 0 4 (highAAt r 8)
  have hq8 : (D+c8)/10=0 := by
    rcases bit_options ((D+c8)/10) (quotient_bound D c8 hD hc8) with hzero|hone
    · exact hzero
    · have hX9 : wordAt r 9++R 9=P9++[D%10,10,10,0,2] := by
        have hh := hP9.symm.trans hw8
        change P9++evenTail [D,9,0,9,10,10] c8 0 4=(wordAt r 9++R 9)++[5] at hh
        rw [image8_one D c8 hone] at hh
        have he : (P9++[D%10,10,10,0,2])++[5]=(wordAt r 9++R 9)++[5] := by
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
        exact (List.append_cancel_right he).symm
      have hshort9 : wordAt r 9++R 9=(P9++[D%10])++[10,10,0,2] := by
        simpa only [List.append_assoc,List.singleton_append] using hX9
      exact False.elim
        (EightBulkPhaseNineTwoTensObstruction.phase9_double_ten_zero_two_impossible r
          (R 9) (R 10) (R 11) (R 12) (R 13) (R 14) (R 15) (R 16) (R 17) (R 18) (R 19)
          (P9++[D%10]) hshort9 h9
          (hsteps 10 (by decide) (by decide))
          (hsteps 11 (by decide) (by decide))
          (hsteps 12 (by decide) (by decide))
          (hsteps 13 (by decide) (by decide))
          (hsteps 14 (by decide) (by decide))
          (hsteps 15 (by decide) (by decide))
          (hsteps 16 (by decide) (by decide))
          (hsteps 17 (by decide) (by decide))
          (hsteps 18 (by decide) (by decide)))
  have hselect := preceding_selection n c7 D c8 hn hq7 rfl hq8
  have hD9 : D=9 := hselect.2.2.1
  have hX9 : wordAt r 9++R 9=P9++[18,9,10,0,2] := by
    have hh := hP9.symm.trans hw8
    change P9++evenTail [D,9,0,9,10,10] c8 0 4=(wordAt r 9++R 9)++[5] at hh
    rw [image8_zero D c8 hq8,hD9] at hh
    have he : (P9++[18,9,10,0,2])++[5]=(wordAt r 9++R 9)++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hX8final : wordAt r 8++R 8=P8++[9,9,0,9,10,10] := by
    rw [hD9] at hX8
    exact hX8
  exact ⟨hselect.1,hselect.2.1,P8,P9,hX8final,hselect.2.2.2,hX9⟩

#print axioms phase7_nine_ten_four_prefix_options
end NeutralNineCap.EightBulkFirstCropNineTenFourPrefix
