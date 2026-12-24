import Lean.PrivateName
import P196.NeutralNineCap.EightBulkCorridorRefinement

/-! The actual phase5 [1,2] branch with prefix exit1 enters the already
checked source-seven continuation. The same full prefixes determine both
normalization carries. The complete eight-cell collar supplies the
preceding coefficient even when the free cap is short.

Earlier inner-word [1,2] lemmas are not used as whole-row statements.
The later physical crop and terminal-seven classification are reused.
-/
namespace NeutralNineCap.EightBulkPhaseFiveOneTwo

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth NeutralNineCap.EightBulkCorridorAdvance
open NeutralNineCap.EightBulkCorridorRefinement

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingOneTwoBeforeSevenOptions" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorRefinement
    `NeutralNineCap.EightBulkCorridorRefinement.before_seven_options))

private theorem odd_five_one_two (d c : Nat) (hq : (d+c)/10=1) :
    oddTail [d,1,2] c 5=[(d+c)%10+d%10,3,4,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem even_six_three_four (u c : Nat) (hu : u≤18) (hc : c≤1) :
    evenTail [u,3,4] c 1 0=[3+(u+c)/10+u%10,7,5] := by
  have hq : (u+c)/10≤1 := by omega
  have hm : (3+(u+c)/10)%10=3+(u+c)/10 := by omega
  have hd : (3+(u+c)/10)/10=0 := by omega
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem before_three_four_options (d c u : Nat)
    (hd : d≤18) (hc : c≤1) (hq : (d+c)/10=1)
    (hu : (d+c)%10+d%10=u) (hopts : u=4 ∨ u=13) :
    (d=12 ∧ c=0 ∧ u=4) ∨ (d=16 ∧ c=1 ∧ u=13) := by
  by_cases hd10 : 10≤d
  · have hm : d%10=d-10 := by omega
    have hm' : (d+c)%10=d+c-10 := by omega
    rw [hm,hm'] at hu
    rcases hopts with h4|h13 <;> omega
  · have hd9 : d=9 := by omega
    have hc1 : c=1 := by omega
    rw [hd9,hc1] at hu
    rcases hopts with h4|h13 <;> omega

/-- Eight complete actual edges retain the same prefix exit into the
phase5 coefficient1. The resulting phase7 double7 suffix then invokes
the previously checked physical crop continuation. -/
theorem phase5_one_two_corridor (r : Nat)
    (R5 R6 R7 R8 R9 R10 R11 R12 R13 Q5 : List Nat)
    (hroot : wordAt r 5++R5=Q5++[1,2])
    (hcarry : exitCarry Q5 (lowInAt r 5)=1)
    (h5 : Accept (rightFrameAtCut r 5) (wordAt r 5++R5) (wordAt r 6++R6))
    (h6 : Accept (rightFrameAtCut r 6) (wordAt r 6++R6) (wordAt r 7++R7))
    (h7 : Accept (rightFrameAtCut r 7) (wordAt r 7++R7) (wordAt r 8++R8))
    (h8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R8) (wordAt r 9++R9))
    (h9 : Accept (rightFrameAtCut r 9) (wordAt r 9++R9) (wordAt r 10++R10))
    (h10 : Accept (rightFrameAtCut r 10) (wordAt r 10++R10) (wordAt r 11++R11))
    (h11 : Accept (rightFrameAtCut r 11) (wordAt r 11++R11) (wordAt r 12++R12))
    (h12 : Accept (rightFrameAtCut r 12) (wordAt r 12++R12) (wordAt r 13++R13)) :
    ∃ P5 d P6 u P7 P8 P9 P10,
      wordAt r 5++R5=P5++[d,1,2] ∧
      ((d=12 ∧ exitCarry P5 (lowInAt r 5)=0 ∧ u=4) ∨
       (d=16 ∧ exitCarry P5 (lowInAt r 5)=1 ∧ u=13)) ∧
      wordAt r 6++R6=P6++[u,3,4] ∧
      wordAt r 7++R7=P7++[7,7] ∧ exitCarry P7 (lowInAt r 7)=0 ∧
      wordAt r 8++R8=P8++[14,14,10] ∧
      wordAt r 9++R9=P9++[10,6] ∧ exitCarry P9 (lowInAt r 9)=1 ∧
      wordAt r 10++R10=P10++[1,13] := by
  have hQne : Q5≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    simp only [hz,List.length_append,wordAt_length,List.length_cons,List.length_nil] at hl
    omega
  rcases List.eq_nil_or_concat Q5 with hz|⟨P5,d,hP5⟩
  · exact False.elim (hQne hz)
  · rw [List.concat_eq_append] at hP5
    have hs5 : wordAt r 5++R5=P5++[d,1,2] := by
      simpa only [hP5,List.append_assoc,List.singleton_append] using hroot
    have hd : d≤18 := h5.1 d (by rw [hs5]; simp)
    let c := exitCarry P5 (lowInAt r 5)
    have hc : c≤1 := exit_bound P5 (lowInAt r 5) (lowInAt_le r 5)
      (fun x hx => h5.1 x (by rw [hs5]; exact List.mem_append_left [d,1,2] hx))
    have hq : (d+c)/10=1 := by
      rw [hP5,exit_append] at hcarry
      simpa only [exitCarry,c] using hcarry
    let u := (d+c)%10+d%10
    have hw5 := existingCorridorRefinementWindow5 r
      (wordAt r 5++R5) (wordAt r 6++R6) h5
    rw [hs5] at hw5
    obtain ⟨P6,hP6⟩ := odd_window_split P5 [d,1,2] (lowInAt r 5) 5
    have hs6 : wordAt r 6++R6=P6++[u,3,4] := by
      have he := hP6.symm.trans hw5
      change P6++oddTail [d,1,2] c 5=(wordAt r 6++R6)++[10] at he
      rw [odd_five_one_two d c hq] at he
      have hh : (P6++[u,3,4])++[10]=(wordAt r 6++R6)++[10] := by
        simpa only [u,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hu : u≤18 := h6.1 u (by rw [hs6]; simp)
    let e := exitCarry P6 (lowInAt r 6)
    have he : e≤1 := exit_bound P6 (lowInAt r 6) (lowInAt_le r 6)
      (fun x hx => h6.1 x (by rw [hs6]; exact List.mem_append_left [u,3,4] hx))
    let v := 3+(u+e)/10+u%10
    have hv3 : 3≤v := by dsimp only [v]; omega
    have hw6 := existingCorridorRefinementWindow6 r
      (wordAt r 6++R6) (wordAt r 7++R7) h6
    rw [hs6] at hw6
    obtain ⟨W,hW⟩ := even_window_split P6 [3,4] u
      (lowInAt r 6) 1 0 (highAAt r 6)
    have hs7 : wordAt r 7++R7=W++[v,7] := by
      have heq := hW.symm.trans (by simpa only [Nat.zero_add] using hw6)
      change W++evenTail [u,3,4] e 1 0=(wordAt r 7++R7)++[5] at heq
      rw [even_six_three_four u e hu he] at heq
      have hh : (W++[v,7])++[5]=(wordAt r 7++R7)++[5] := by
        simpa only [v,List.append_assoc,List.cons_append,List.nil_append] using heq
      exact (List.append_cancel_right hh).symm
    have hroot7 : wordAt r 7++R7=(W++[v])++[7] := by
      simpa only [List.append_assoc,List.singleton_append] using hs7
    obtain ⟨P7,a,P8,P9,P10,hX7,hopts,hX8,hX9,hc9,hX10⟩ :=
      first_crop_seven_extension r R7 R8 R9 R10 R11 R12 R13
        (W++[v]) hroot7 h7 h8 h9 h10 h11 h12
    have hva : v=a := by
      have hcat : (W++[v])++[7]=(P7++[a])++[7] := by
        simpa only [List.append_assoc,List.singleton_append] using hs7.symm.trans hX7
      have hh := congrArg (fun L : List Nat => L.getLastD 0)
        (List.append_cancel_right hcat)
      simpa only [List.getLastD_concat] using hh
    have ha7 : a=7 ∧ exitCarry P7 (lowInAt r 7)=0 := by
      rcases hopts with h2|h7
      · omega
      · exact h7
    have hv7 : 3+(u+e)/10+u%10=7 := by
      change v=7
      omega
    have huopts := existingOneTwoBeforeSevenOptions u e hu he hv7
    have hdopts := before_three_four_options d c u hd hc hq rfl huopts
    refine ⟨P5,d,P6,u,P7,P8,P9,P10,hs5,hdopts,hs6,?_,ha7.2,?_,hX9,hc9,hX10⟩
    · simpa only [ha7.1] using hX7
    · simpa only [ha7.1,ha7.2,Nat.reduceMul,Nat.add_zero] using hX8

#print axioms phase5_one_two_corridor
end NeutralNineCap.EightBulkPhaseFiveOneTwo
