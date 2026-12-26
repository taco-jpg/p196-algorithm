import Lean.PrivateName
import P196.NeutralNineCap.EightBulkSeventeenTwelveFirstCrop
import P196.NeutralNineCap.EightBulkClosingPrefix
import P196.UniformCapGluing.Core

/-! Remove the H15 option by identifying the complete actual phase4
prefix window. The existing zero-pad prefix theorem forces carry0 in
that exact phase5 prefix, while the first-crop H15 case requires carry1.
The full and free consumers retain the original positive304*k family. -/
namespace NeutralNineCap.EightBulkSeventeenTwelveFifteenPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.RepairedUniform
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkSeventeenTwelveSixth
open NeutralNineCap.EightBulkSeventeenTwelveFirstCrop

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingSeventeenSixthEvenFour" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSeventeenTwelveSixth
    `NeutralNineCap.EightBulkSeventeenTwelveSixth.image4))

def FourCorridorCases (H c a d : Nat) : Prop :=
  (H=10 ∧ c=0 ∧ a=2 ∧ d=0) ∨
  (H=11 ∧ c=0 ∧ a=4 ∧ d=1) ∨
  (H=12 ∧ c=0 ∧ a=6 ∧ d=1) ∨
  (H=14 ∧ c=1 ∧ a=2 ∧ d=0)

private theorem image_fifteen_inverse (G c : Nat)
    (hG : G≤18) (hc : c≤1)
    (h : 5+(G+c)/10+G%10=15) : G=9 ∧ c=1 := by
  by_cases hlo : G<10
  · have hm : G%10=G := Nat.mod_eq_of_lt hlo
    have hq : (G+c)/10≤1 := by omega
    have hG9 : G=9 := by omega
    have hc1 : c=1 := by omega
    exact ⟨hG9,hc1⟩
  · have hq : (G+c)/10=1 := by omega
    have hm : G%10=G-10 := by omega
    omega

private theorem complete_nine_window (P : List Nat) (J : Nat)
    (hone : exitCarry P 1=1) :
    window (P++[9,5,5,1]) 1 0
      [4+exitCarry (P++[9,5,5,1]) 1] [J] [] =
      window P 1 0 [0] [J] []++[15,10,6,5] := by
  have hx : exitCarry (P++[9,5,5,1]) 1=0 := by
    simp [exit_append,hone,exitCarry]
  have hlo : digits (P++[9,5,5,1]) 1=digits P 1++[0,6,5,1] := by
    simp [digits_append,hone,digits]
  have hhi : (digits (P++[9,5,5,1]).reverse 0).reverse=
      (digits P.reverse 0).reverse++[9,5,5,1] := by
    simp [List.reverse_append,digits_append,exitCarry,digits]
  have hz := N76UniformCapGluing.zip_uniform_join
    (digits P 1++[0]) ([J]++(digits P.reverse 0).reverse)
    [6,5,1,4] [9,5,5,1] 0 0
    (by simp [digits_length,Nat.add_comm])
  have hz' : List.zipWith (·+·)
      (digits P 1++[0,6,5,1,4])
      ([J]++((digits P.reverse 0).reverse++[9,5,5,1])) =
      window P 1 0 [0] [J] []++[15,10,6,5] := by
    simpa [window,List.append_assoc] using hz
  simpa only [window,hx,hlo,hhi,Nat.add_zero,List.append_nil,
    List.append_assoc,List.cons_append,List.nil_append] using hz'

/-- The target prefix is identified from the complete phase4 window.
Its carry follows from the existing zero-pad theorem on that same prefix. -/
theorem phase4_fifteen_prefix_exit_zero
    (P4 P5 : List Nat) (G J : Nat)
    (hP4 : bounded P4) (hG : G≤18) (hJ : J≤9) (hP5 : bounded P5)
    (he : window (P4++[G,5,5,1]) 1 0
      [4+exitCarry (P4++[G,5,5,1]) 1] [J] [] =
      (P5++[15,10,6])++[5]) : exitCarry P5 0=0 := by
  let c := exitCarry P4 1
  have hc : c≤1 := exit_bound P4 1 (by decide) hP4
  obtain ⟨Q,hw⟩ := even_window_split P4 [5,5,1] G 1 0 4 J
  have hf : evenTail [G,5,5,1] c 0 4=
      [5+(G+c)/10+G%10,10,6,5] := by
    simpa only [Nat.add_zero] using
      existingSeventeenSixthEvenFour G 0 c hG (by decide) hc
  have hraw := hw.symm.trans he
  change Q++evenTail [G,5,5,1] c 0 4=(P5++[15,10,6])++[5] at hraw
  rw [hf] at hraw
  have htail : (Q++[5+(G+c)/10+G%10])++[10,6,5]=
      (P5++[15])++[10,6,5] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hraw
  have hp := List.append_cancel_right htail
  have himage : 5+(G+c)/10+G%10=15 := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hp
    simpa only [List.getLastD_concat] using hh
  obtain ⟨hG9,hc1⟩ := image_fifteen_inverse G c hG hc himage
  have hone : exitCarry P4 1=1 := hc1
  have he9 : window (P4++[9,5,5,1]) 1 0
      [4+exitCarry (P4++[9,5,5,1]) 1] [J] [] =
      (P5++[15,10,6])++[5] := by
    simpa only [hG9] using he
  have hwindow : window P4 1 0 [0] [J] []=P5 := by
    have hh : window P4 1 0 [0] [J] []++[15,10,6,5]=
        P5++[15,10,6,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        (complete_nine_window P4 J hone).symm.trans he9
    exact List.append_cancel_right hh
  have hW : bounded (window P4 1 0 [0] [J] []) := by
    rw [hwindow]
    exact hP5
  have hz := EightBulkClosingPrefix.one_prefix_zero_window_exit_zero
    P4 J hP4 hone hJ hW
  simpa only [hwindow] using hz

private theorem fifteen_case_carry (c a d : Nat)
    (h : CorridorCases 15 c a d) : c=1 := by
  unfold CorridorCases at h
  rcases h with h10|h11|h12|h14|h15
  · omega
  · omega
  · omega
  · omega
  · exact h15.2.1

private theorem remove_fifteen (H c a d : Nat)
    (h : CorridorCases H c a d) (hn : H≠15) :
    FourCorridorCases H c a d := by
  unfold CorridorCases at h
  unfold FourCorridorCases
  rcases h with h10|h11|h12|h14|h15
  · exact Or.inl h10
  · exact Or.inr (Or.inl h11)
  · exact Or.inr (Or.inr (Or.inl h12))
  · exact Or.inr (Or.inr (Or.inr h14))
  · exact False.elim (hn h15.1)

/-- Four correlated first-crop cases on the original returned family.
The excluded H15 case uses its actual phase4 predecessor and prefix. -/
theorem returning_full_seventeen_twelve_four_crop_cases
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (v : Nat)
    (hroot : word 0++R 0=P0++[v,10,17,12,1,4]) :
    ∃ P5 H P6 P7 a,
      word 5++R 5=P5++[H,10,6] ∧ exitCarry (P5++[H]) 0=1 ∧
      word 6++R 6=P6++[(H+exitCarry P5 0)%10+(H+1)%10,1,13] ∧
      word 7++R 7=P7++[a,5] ∧
      FourCorridorCases H (exitCarry P5 0) a (exitCarry P7 0) := by
  obtain ⟨P5,H,P6,P7,a,h5,hcarry,h6,h7,hcases⟩ :=
    returning_full_seventeen_twelve_first_crop k R hk h P0 v hroot
  have hop := (returning_full_seventeen_twelve_sixth_options k R hk h P0 v hroot).2.1
  unfold OpeningProfile at hop
  obtain ⟨_,_,_,P4,_,_,_,_,G,_,_,_,_,_,_,_,h4,_,_,_,_⟩ := hop
  change word 4++R 4=P4++[G,5,5,1] at h4
  have hn : H≠15 := by
    intro hH15
    have hcases15 : CorridorCases 15 (exitCarry P5 0) a (exitCarry P7 0) := by
      simpa only [hH15] using hcases
    have hcarry1 : exitCarry P5 0=1 :=
      fifteen_case_carry (exitCarry P5 0) a (exitCarry P7 0) hcases15
    have h5' : word 5++R 5=P5++[15,10,6] := by
      simpa only [hH15] using h5
    have ho := existingClosingOpeningWindows k R hk h
    have hP4 : bounded P4 := by
      intro x hx
      apply ho.source_bounded 4 (by decide) x
      change x∈word 4++R 4
      rw [h4]
      exact List.mem_append_left _ hx
    have hG : G≤18 := ho.source_bounded 4 (by decide) G (by
      change G∈word 4++R 4
      rw [h4]
      simp)
    have hP5 : bounded P5 := by
      intro x hx
      apply ho.source_bounded 5 (by decide) x
      change x∈word 5++R 5
      rw [h5']
      exact List.mem_append_left _ hx
    have he := ho.window4
    change window (word 4++R 4) 1 0
      [4+exitCarry (word 4++R 4) 1] [highA 4] []=
      (word 5++R 5)++[5] at he
    rw [h4,h5'] at he
    have hz := phase4_fifteen_prefix_exit_zero P4 P5 G (highA 4)
      hP4 hG (by decide) hP5 he
    exact Nat.noConfusion (hz.symm.trans hcarry1)
  exact ⟨P5,H,P6,P7,a,h5,hcarry,h6,h7,
    remove_fifteen H (exitCarry P5 0) a (exitCarry P7 0) hcases hn⟩

theorem returning_cap_seventeen_twelve_four_crop_cases
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (v : Nat) (hroot : R 0=P0++[v,10,17,12,1,4]) :
    ∃ P5 H P6 P7 a,
      word 5++R 5=P5++[H,10,6] ∧ exitCarry (P5++[H]) 0=1 ∧
      word 6++R 6=P6++[(H+exitCarry P5 0)%10+(H+1)%10,1,13] ∧
      word 7++R 7=P7++[a,5] ∧
      FourCorridorCases H (exitCarry P5 0) a (exitCarry P7 0) := by
  apply returning_full_seventeen_twelve_four_crop_cases k R hk h (word 0++P0) v
  simp only [hroot,List.append_assoc]

#print axioms phase4_fifteen_prefix_exit_zero
#print axioms returning_full_seventeen_twelve_four_crop_cases
#print axioms returning_cap_seventeen_twelve_four_crop_cases
end NeutralNineCap.EightBulkSeventeenTwelveFifteenPrefix
