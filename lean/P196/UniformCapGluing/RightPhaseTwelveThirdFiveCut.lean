import P196.UniformCapGluing.RightPhaseEightPair1739Refinement
import P196.N228ClosingPrefix174.OddStrict

/-!
Source-only exclusion of the phase12 third5 alternative.
The exact original high8 window joins source[17,3,9,9] and
target[16,11,13,9] to their actual finite suffixes. The forced
reverse exits1/1 contradict the published dual-nine latch theorem.
The two boundary-four support proofs are copied from the earlier
source-only SixSuffix proposal with zero new mathematical credit.
Their boundary identity has a structural list induction; the accepted
latch induction is imported unchanged. No rank or cap-exhaustion claim.
-/
namespace N76RightPhaseTwelveThirdFiveCut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightPhaseEightPair173To20 N76RightPhaseEightPair1739Refinement
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- REUSED SUPPORT: append_four_window -/
private theorem append_four_window (A : List Nat) (l b : Nat)
    (hl : l≤1) (hA : ∀ a∈A,a≤18) :
    window (A++[4]) l 1 [0] [b] [] =
      window A l 0 [4+exitCarry A l] [b] [] ++ [5] := by
  induction A generalizing l b with
  | nil =>
    have hm : (4+l)%10=4+l := Nat.mod_eq_of_lt (by omega)
    simp [window,digits,exitCarry,hm]
  | cons a A ih =>
    have ha : a≤18 := hA a (by simp)
    have hb : ∀ x∈A,x≤18 := fun x hx => hA x (by simp [hx])
    have hl' : (a+l)/10≤1 := by omega
    have hg : exitCarry (A++[4]).reverse 1=exitCarry A.reverse 0 := by
      simp [List.reverse_append,exit_append,exitCarry]
    change window (a::(A++[4])) l 1 [0] [b] [] =
      window (a::A) l 0 [4+exitCarry (a::A) l] [b] [] ++ [5]
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons,
      N152CarrySeparation.NeutralEvenBarrier.window_cons,hg]
    simpa only [exitCarry,List.cons_append] using
      congrArg (List.cons ((a+l)%10+b))
        (ih ((a+l)/10) ((a+exitCarry A.reverse 0)%10) hl' hb)

/- REUSED SUPPORT: boundary_four_dual_suffix_impossible -/
private theorem boundary_four_dual_suffix_impossible (T U : List Nat)
    (bT : ∀ q∈T,q≤18)
    (hT : exitCarry T.reverse 0=1)
    (hU : exitCarry U.reverse 0=1)
    (hw : window T 0 0 [4+exitCarry T 0] [0] []=U++[5]) : False := by
  have padded := append_four_window T 0 0 (by decide) bT
  rw [hw] at padded
  apply N228ClosingPrefix174.dual_nine_latch_impossible (T++[4]) 0
    (by decide)
  · intro q hq
    rcases List.mem_append.mp hq with ht|hf
    · exact bT q ht
    · have he : q=4 := by simpa using hf
      omega
  · simpa [List.reverse_append,exit_append,exitCarry] using hT
  · rw [padded]
    simpa [List.reverse_append,exit_append,exitCarry] using hU

/- REUSED SUPPORT: split_four -/
private theorem split_four (W : List Nat) (hw : 4≤W.length) :
    W=coeff W 0::coeff W 1::coeff W 2::coeff W 3::W.drop 4 := by
  match W with
  | a::b::q::r::T => rfl
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw

private def eighthFrame : CapFrame :=
  ⟨0,0,0,[4],[8],[],true,true,[5],[8],[],true,true,[],[5]⟩

private theorem eighthFrame_eq :
    rightFrame (tableFrame 8) 0 8 16=eighthFrame := rfl

private theorem drop_six (T : List Nat) (L B : Nat)
    (hk : exitCarry T.reverse 0=1) :
    (window (8::8::17::3::9::9::T) 0 0 [L] [B] []).drop 6 =
      window T 0 0 [L] [0] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hk]

private theorem phase8_dual_suffix_impossible
    (R : Nat → List Nat) (h : Right228 R 0) (T U : List Nat)
    (h8 : R 8=17::3::9::9::T)
    (h9 : R 9=16::11::13::9::U)
    (hT : exitCarry T.reverse 0=1)
    (hU : exitCarry U.reverse 0=1) : False := by
  have edge := h 8 (by decide)
  change Accept (rightFrame (tableFrame 8) 0 8 16)
    ([8,8]++R 8) ([16,16]++R 9) at edge
  rw [h8,h9,eighthFrame_eq] at edge
  have bT : ∀ q∈T,q≤18 := by
    intro q hq
    exact edge.1 q (by simp [hq])
  have lowBound : exitCarry T 0≤1 :=
    exit_bound T 0 (by decide) bT
  have lowCases : exitCarry T 0=0 ∨ exitCarry T 0=1 := by omega
  have lowExit :
      exitCarry (8::8::17::3::9::9::T) 0=exitCarry T 0 := rfl
  have hw :
      window (8::8::17::3::9::9::T) 0 0
        [4+exitCarry T 0] [8] [] =
        (16::16::16::11::13::9::U)++[5] := by
    have he := edge.2.2.1
    change frameWindow eighthFrame (8::8::17::3::9::9::T) =
      []++(16::16::16::11::13::9::U)++[5] at he
    rcases lowCases with hc|hc
    all_goals simpa only [frameWindow,eighthFrame,lowExit,hc,
      Nat.reduceAdd,Nat.one_ne_zero,if_pos,if_neg,ite_self,List.nil_append] using he
  have hd := congrArg (fun W : List Nat => W.drop 6) hw
  change (window (8::8::17::3::9::9::T) 0 0
    [4+exitCarry T 0] [8] []).drop 6 =
      ((16::16::16::11::13::9::U)++[5]).drop 6 at hd
  rw [drop_six T (4+exitCarry T 0) 8 hT] at hd
  simp only [List.cons_append,List.drop_succ_cons,List.drop_zero] at hd
  exact boundary_four_dual_suffix_impossible T U bT hT hU hd

/-- The third5 case of the actual phase12 refinement cannot reach the
original finite right boundary. The exclusion uses its actual high8
source/target suffixes and preserves variable widths. -/
theorem right228_phase12_third_ne_five_of_phase8_prefix1739
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a8 : coeff (R 8) 0=17) (b8 : coeff (R 8) 1=3)
    (c8 : coeff (R 8) 2=9)
    (d8 : coeff (R 8) 3=9 ∨ coeff (R 8) 3=17 ∨ coeff (R 8) 3=18) :
    coeff (R 12) 2≠5 := by
  intro five
  obtain ⟨d8nine,k8one,c9thirteen,d9nine,k9one,_c10,_d10,_c11,_d11⟩ :=
    right228_phase12_third_five_forces_shared_history R h hw a8 b8 c8 d8 five
  have hw3 : ∀ p : Fin 228,3≤(R p).length :=
    fun p => Nat.le_trans (by decide : 3≤4) (hw p)
  have trace := right228_phase8_17_3_to_phase12_2_0 R h hw3 a8 b8
  let T := (R 8).drop 4
  let U := (R 9).drop 4
  have row8 := split_four (R 8) (hw (8 : Fin 228))
  rw [a8,b8,c8,d8nine] at row8
  change R 8=17::3::9::9::T at row8
  have row9 := split_four (R 9) (hw (9 : Fin 228))
  rw [trace.1.1,trace.1.2,c9thirteen,d9nine] at row9
  change R 9=16::11::13::9::U at row9
  change exitCarry T.reverse 0=1 at k8one
  change exitCarry U.reverse 0=1 at k9one
  exact phase8_dual_suffix_impossible R h T U row8 row9 k8one k9one

/-- The remaining actual third/fourth alternatives after the finite
suffix obstruction. Neither surviving alternative is asserted realizable. -/
theorem right228_phase8_prefix1739_phase12_third_two_or_four
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a8 : coeff (R 8) 0=17) (b8 : coeff (R 8) 1=3)
    (c8 : coeff (R 8) 2=9)
    (d8 : coeff (R 8) 3=9 ∨ coeff (R 8) 3=17 ∨ coeff (R 8) 3=18) :
    coeff (R 12) 0=2 ∧ coeff (R 12) 1=0 ∧
    ((coeff (R 12) 2=2 ∧ 9≤coeff (R 12) 3 ∧ coeff (R 12) 3≤12) ∨
      (coeff (R 12) 2=4 ∧ 7≤coeff (R 12) 3 ∧ coeff (R 12) 3≤16)) := by
  obtain ⟨head,second,branches⟩ :=
    right228_phase8_prefix1739_fourth_options_refine_phase12 R h hw a8 b8 c8 d8
  have notFive := right228_phase12_third_ne_five_of_phase8_prefix1739
    R h hw a8 b8 c8 d8
  refine ⟨head,second,?_⟩
  rcases branches with two|four|five
  · exact Or.inl two
  · exact Or.inr four
  · exact False.elim (notFive five.1)

end N76RightPhaseTwelveThirdFiveCut
#print axioms N76RightPhaseTwelveThirdFiveCut.right228_phase12_third_ne_five_of_phase8_prefix1739
#print axioms N76RightPhaseTwelveThirdFiveCut.right228_phase8_prefix1739_phase12_third_two_or_four
