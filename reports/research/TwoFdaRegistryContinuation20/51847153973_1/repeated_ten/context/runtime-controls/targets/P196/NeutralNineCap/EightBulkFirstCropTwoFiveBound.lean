import Lean.PrivateName
import P196.NeutralNineCap.EightBulkFirstCropFive

/-! A uniform bound at the actual first crop.
The complete phase7 through12 edges retain the same prefixes and the
true deletion of the first aligned cell. No carry stream is chosen. -/
namespace NeutralNineCap.EightBulkFirstCropTwoFiveBound
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingTwoFiveBoundWindowEight" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkOuterTail
    `NeutralNineCap.EightBulkOuterTail.after8_window))

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private theorem not_small (a : Nat) (h : ¬ a<8) : 8≤a := by omega

private theorem reset_facts (a c : Nat) (h : (a+c)/10=0) :
    a/10=0 ∧ (a+c)%10=a+c ∧ a%10=a := by
  have hac : a+c<10 := by omega
  have ha : a<10 := by omega
  exact ⟨Nat.div_eq_of_lt ha,Nat.mod_eq_of_lt hac,Nat.mod_eq_of_lt ha⟩

private theorem twice_lower (a c : Nat) (h : 8≤a) : 16≤2*a+c := by omega

private theorem crop_length_impossible (n : Nat)
    (h : 4=1+(8+n)) : False := by omega

private theorem large_reset_impossible (a c : Nat) (ha : 16≤a)
    (h : (a-5+c)/10=0) : False := by omega

private theorem aligned_two_five (P : List Nat) (l a : Nat)
    (h : (a+exitCarry P l)/10=0) :
    aligned (P++[a,2,5]) l 0=
      aligned P l 0++[2*a+exitCarry P l,4,10] := by
  obtain ⟨hd,hm,hm'⟩ := reset_facts a (exitCarry P l) h
  have hr : exitCarry [a,2,5].reverse 0=0 := by
    simp [exitCarry,hd]
  have hs : aligned [a,2,5] (exitCarry P l) 0=
      [2*a+exitCarry P l,4,10] := by
    have he : a+exitCarry P l+a=2*a+exitCarry P l := by omega
    simp [NeutralRunInverse.aligned,digits,exitCarry,h,hm,hm',he]
  rw [aligned_append,hr,hs]

private theorem image8 (a c : Nat) (ha : 16≤a) (hb : a≤18) (hc : c≤1) :
    evenTail [a,4,10,10] c 0 4=[a-5,5,2,5] := by
  have hq : (a+c)/10=1 := by omega
  have hm : a%10=a-10 := by omega
  have he : 5+(a-10)=a-5 := by omega
  simp [evenTail,digits,exitCarry,hq,hm,he]

/-- In an actual phase7 tail ending in2,5, the immediately preceding
coefficient is strictly below8. All six original crop edges are required. -/
theorem phase7_two_five_predecessor_lt_eight (r : Nat)
    (R7 R8 R9 R10 R11 R12 R13 P : List Nat) (a : Nat)
    (hroot : wordAt r 7++R7=P++[a,2,5])
    (h7 : Accept (rightFrameAtCut r 7) (wordAt r 7++R7) (wordAt r 8++R8))
    (h8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R8) (wordAt r 9++R9))
    (h9 : Accept (rightFrameAtCut r 9) (wordAt r 9++R9) (wordAt r 10++R10))
    (h10 : Accept (rightFrameAtCut r 10) (wordAt r 10++R10) (wordAt r 11++R11))
    (h11 : Accept (rightFrameAtCut r 11) (wordAt r 11++R11) (wordAt r 12++R12))
    (h12 : Accept (rightFrameAtCut r 12) (wordAt r 12++R12) (wordAt r 13++R13)) :
    a<8 := by
  by_cases hsmall : a<8
  · exact hsmall
  · apply False.elim
    have ha8 : 8≤a := not_small a hsmall
    have hshort : wordAt r 7++R7=(P++[a,2])++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
    obtain ⟨Q,b,_,Q9,_,z,_,hs,ho,_,hQ9,_,hr⟩ :=
      EightBulkFirstCropFive.first_crop_five_extension r
        R7 R8 R9 R10 R11 R12 R13 (P++[a,2]) hshort h7 h8 h9 h10 h11 h12
    have hlast : (P++[a])++[2]=Q++[b] := by
      have hh : ((P++[a])++[2])++[5]=(Q++[b])++[5] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using
          hroot.symm.trans hs
      exact List.append_cancel_right hh
    have hb2 : b=2 := (last_cell_eq (P++[a]) Q 2 b hlast).symm
    subst b
    have hQ : Q=P++[a] := (List.append_cancel_right hlast).symm
    have hcQ : exitCarry Q (lowInAt r 7)=0 := by
      rcases ho with h2|h4|h6
      · exact h2.2
      · exact False.elim ((by decide : (2 : Nat) ≠ 4) h4.1)
      · exact False.elim ((by decide : (2 : Nat) ≠ 6) h6.1)
    have hz : z=5 ∧ exitCarry Q9 (lowInAt r 9)=0 := by
      rcases hr with h4|h26
      · exact False.elim ((by decide : (2 : Nat) ≠ 4) h4.1)
      · exact ⟨h26.2.1,h26.2.2.1⟩
    have h9five : wordAt r 9++R9=Q9++[5,2] := by
      rw [hz.1] at hQ9
      exact hQ9
    let c7 := exitCarry P (lowInAt r 7)
    have hreset : (a+c7)/10=0 := by
      rw [hQ,exit_append] at hcQ
      change (a+c7)/10=0 at hcQ
      exact hcQ
    let H := 2*a+c7
    have hHlow : 16≤H := twice_lower a c7 ha8
    have hcrop := (EightBulkOuterTail.first_crop_outer_tail r R7 R8 R9 h7 h8).2.2.2
    rw [hroot,aligned_two_five P (lowInAt r 7) a hreset] at hcrop
    change (aligned P (lowInAt r 7) 0++[H,4,10])++[10]=
      [vPrevAt r 7]++(wordAt r 8++R8) at hcrop
    cases hw : aligned P (lowInAt r 7) 0 with
    | nil =>
        rw [hw] at hcrop
        have hl := congrArg List.length hcrop
        have hn : 4=1+(8+R8.length) := by
          simpa only [List.length_append,List.length_cons,List.length_nil,
            EightBulkWidth.wordAt_length,Nat.zero_add,Nat.add_zero,Nat.reduceAdd] using hl
        exact crop_length_impossible R8.length hn
    | cons v P8 =>
        rw [hw] at hcrop
        have h8row : wordAt r 8++R8=P8++[H,4,10,10] := by
          have hh := congrArg List.tail hcrop
          simpa only [List.cons_append,List.tail_cons,List.append_assoc,List.nil_append] using hh.symm
        have hHhigh : H≤18 := h8.1 H (by rw [h8row]; simp)
        let c8 := exitCarry P8 (lowInAt r 8)
        have hc8 : c8≤1 := exit_bound P8 (lowInAt r 8) (lowInAt_le r 8) (by
          intro x hx
          apply h8.1 x
          rw [h8row]
          exact List.mem_append_left [H,4,10,10] hx)
        have hw8 := existingTwoFiveBoundWindowEight r
          (wordAt r 8++R8) (wordAt r 9++R9) h8
        obtain ⟨P9,hs8⟩ := even_window_split P8 [4,10,10] H
          (lowInAt r 8) 0 4 (highAAt r 8)
        have h9row : wordAt r 9++R9=P9++[H-5,5,2] := by
          have he := hs8.symm.trans (by simpa only [h8row] using hw8)
          change P9++evenTail [H,4,10,10] c8 0 4=(wordAt r 9++R9)++[5] at he
          rw [image8 H c8 hHlow hHhigh hc8] at he
          have hh : (P9++[H-5,5,2])++[5]=(wordAt r 9++R9)++[5] := by
            simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
          exact (List.append_cancel_right hh).symm
        have hsame : Q9=P9++[H-5] := by
          have hh : Q9++[5,2]=(P9++[H-5])++[5,2] := by
            simpa only [List.append_assoc,List.singleton_append] using h9five.symm.trans h9row
          exact List.append_cancel_right hh
        have hc9 := hz.2
        rw [hsame,exit_append] at hc9
        change (H-5+exitCarry P9 (lowInAt r 9))/10=0 at hc9
        exact large_reset_impossible H (exitCarry P9 (lowInAt r 9)) hHlow hc9

#print axioms phase7_two_five_predecessor_lt_eight
end NeutralNineCap.EightBulkFirstCropTwoFiveBound
