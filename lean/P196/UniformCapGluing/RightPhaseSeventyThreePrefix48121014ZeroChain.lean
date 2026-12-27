import P196.UniformCapGluing.AlignedOneZeroShiftedNineBarrier
import P196.UniformCapGluing.RightPeriodSplit
import P196.UniformCapGluing.RightInteriorCoherence

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The original73 prefix[4,8,12,10,14] cannot have zero actual drop-five
reverse exits at73,74 and75. The complete odd73 window forces the
actual74 prefix[8,17,5,2,9] and the exact aligned suffix. The complete
high74 window then retains its actual target border2, which preserves
reverse inlet zero. Independent widths five are explicit; empty suffixes
remain covered by the generic two-step obstruction.
The five-cell split and routine whole-window extraction retain zero
repeated mathematical credit. No full D71=1 branch exclusion is claimed.
-/
namespace N76RightPhaseSeventyThreePrefix48121014ZeroChain
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76RightInteriorCoherence
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem split_five (V : List Nat) (hv : 5≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::V.drop 5 := by
  match V with
  | a::b::c::d::e::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv

private theorem snoc_prefix_eq (A B : List Nat) (a b : Nat)
    (h : A++[a]=B++[b]) : A=B := by
  have hr : a::A.reverse=b::B.reverse := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append] using congrArg List.reverse h
  have ht := congrArg List.reverse (List.cons.inj hr).2
  simpa only [List.reverse_reverse] using ht

private theorem phase74_drop_seven (T : List Nat) (L J : Nat)
    (hg : exitCarry T.reverse 1=0) :
    (window (8::8::8::17::5::2::9::T) 0 1 [L] [J] []).drop 7 =
      window T 0 1 [L] [9] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hg]

/-- Exact original73/74 whole-word obstruction, retaining the actual
suffixes and all three original reverse inlets. -/
theorem right228_phase73_prefix48121014_no_zero_chain
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,5≤(R p).length)
    (a73 : coeff (R 73) 0=4) (b73 : coeff (R 73) 1=8)
    (c73 : coeff (R 73) 2=12) (d73 : coeff (R 73) 3=10)
    (f73 : coeff (R 73) 4=14)
    (g73 : exitCarry ((R 73).drop 5).reverse (tableFrame 73).highIn=0)
    (g74 : exitCarry ((R 74).drop 5).reverse (tableFrame 74).highIn=0)
    (g75 : exitCarry ((R 75).drop 5).reverse (tableFrame 75).highIn=0) :
    False := by
  let A : List Nat := (R 73).drop 5
  let B : List Nat := (R 74).drop 5
  let V : List Nat := (R 75).drop 5
  have source_exit : exitCarry A.reverse 0=0 := g73
  have middle_exit : exitCarry B.reverse 1=0 := g74
  have target_exit : exitCarry V.reverse 0=0 := g75
  have row73 := split_five (R 73) (hw (73 : Fin 228))
  rw [a73,b73,c73,d73,f73] at row73
  change R 73=4::8::12::10::14::A at row73
  have edge73 := h 73 (by decide)
  change Accept (rightFrame (tableFrame 73) 0 4 8)
    ([4,4]++R 73) ([8,8]++R 74) at edge73
  rw [row73] at edge73
  let L73 : Nat :=
    if exitCarry (4::4::4::8::12::10::14::A) 0=0 then 5 else 6
  have whole73 :
      window (4::4::4::8::12::10::14::A) 0 0 [L73] [] [5] =
        ([8,8]++R 74)++[10] := by
    have whole := edge73.2.2.1
    change window (4::4::4::8::12::10::14::A) 0 0
      (if exitCarry (4::4::4::8::12::10::14::A) 0=0 then [5] else [6])
      (if exitCarry (4::4::4::8::12::10::14::A).reverse 0=0 then [] else [])
      (if exitCarry (4::4::4::8::12::10::14::A) 0=0 then [5] else [5]) =
        []++([8,8]++R 74)++[10] at whole
    by_cases hl : exitCarry (4::4::4::8::12::10::14::A) 0=0 <;>
      by_cases hg : exitCarry (4::4::4::8::12::10::14::A).reverse 0=0
    all_goals simpa only [L73,hl,hg,if_pos,if_neg,List.nil_append] using whole
  rw [odd_window] at whole73
  change aligned ([4,4,4,8,12,10,14]++A) 0 0++[L73+5] =
    ([8,8]++R 74)++[10] at whole73
  rw [aligned_append,source_exit] at whole73
  change ([8,8,8,17,5,2,9]++aligned A 1 0)++[L73+5] =
    ([8,8]++R 74)++[10] at whole73
  have first74 := snoc_prefix_eq
    ([8,8,8,17,5,2,9]++aligned A 1 0) ([8,8]++R 74)
    (L73+5) 10 whole73
  have row74 : R 74=8::17::5::2::9::aligned A 1 0 :=
    ((List.cons.inj (List.cons.inj first74).2).2).symm
  have B_eq : B=aligned A 1 0 := by
    simp only [B,row74,List.drop_succ_cons,List.drop_zero]
  have row74_B : R 74=8::17::5::2::9::B := by
    simpa only [B_eq] using row74
  have row75 : R 75=coeff (R 75) 0::coeff (R 75) 1::coeff (R 75) 2::
      coeff (R 75) 3::coeff (R 75) 4::V :=
    split_five (R 75) (hw (75 : Fin 228))
  have edge74 := h 74 (by decide)
  change Accept (rightFrame (tableFrame 74) 0 8 16)
    ([8,8]++R 74) ([16,16]++R 75) at edge74
  rw [row74_B] at edge74
  let L74 : Nat :=
    if exitCarry (8::8::8::17::5::2::9::B) 0=0 then 0 else 1
  have whole74 :
      window (8::8::8::17::5::2::9::B) 0 1 [L74] [8] [] =
        ([16,16]++R 75)++[2] := by
    have whole := edge74.2.2.1
    change window (8::8::8::17::5::2::9::B) 0 1
      (if exitCarry (8::8::8::17::5::2::9::B) 0=0 then [0] else [1])
      (if exitCarry (8::8::8::17::5::2::9::B).reverse 1=0 then [8] else [8])
      (if exitCarry (8::8::8::17::5::2::9::B) 0=0 then [] else []) =
        []++([16,16]++R 75)++[2] at whole
    by_cases hl : exitCarry (8::8::8::17::5::2::9::B) 0=0 <;>
      by_cases hg : exitCarry (8::8::8::17::5::2::9::B).reverse 1=0
    all_goals simpa only [L74,hl,hg,if_pos,if_neg,List.nil_append] using whole
  have tail74 := congrArg (fun W : List Nat => W.drop 7) whole74
  change (window (8::8::8::17::5::2::9::B) 0 1 [L74] [8] []).drop 7 =
    (([16,16]++R 75)++[2]).drop 7 at tail74
  rw [phase74_drop_seven B L74 8 middle_exit,row75] at tail74
  simp only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
    at tail74
  apply N76AlignedOneZeroShiftedNineBarrier.aligned_one_zero_shifted_nine_zero_impossible
    A L74 source_exit
  · simpa only [B_eq] using middle_exit
  · rw [← B_eq,tail74]
    simpa [List.reverse_append,exit_append,exitCarry] using target_exit

#print axioms right228_phase73_prefix48121014_no_zero_chain
end N76RightPhaseSeventyThreePrefix48121014ZeroChain
