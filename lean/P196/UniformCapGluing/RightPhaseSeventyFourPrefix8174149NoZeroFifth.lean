import P196.UniformCapGluing.RightPeriodSplit
import P196.UniformCapGluing.RightInteriorCoherence
import P196.N152CarrySeparation.NeutralEvenBarrier

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The actual original74 prefix [8,17,4,14,9] cannot have zero
drop-five reverse exits at both74 and75. The full accepted window
retains the actual high inlets1 and0 and the literal target border2.
The existing finite shifted-nine induction and the two routine
supports are copied exactly with zero repeated mathematical credit.
This is a necessary physical exclusion, not a full phase71 exclusion.
-/
namespace N76RightPhaseSeventyFourPrefix8174149NoZeroFifth
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76RightInteriorCoherence
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

private theorem zero_reverse_one_shifted_nine_impossible
    (A : List Nat) (L : Nat) :
    exitCarry A.reverse 1=0 →
    exitCarry (window A 1 1 [L] [9] []).reverse 0=0 → False := by
  induction A with
  | nil =>
    intro source_zero _target_zero
    simp [exitCarry] at source_zero
  | cons q A ih =>
    intro source_zero target_zero
    rw [reverse_exit] at source_zero
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons,reverse_exit] at target_zero
    have qnine : q=9 := by omega
    have shorter_source_zero : exitCarry A.reverse 1=0 := by omega
    subst q
    have shorter_target_zero :
        exitCarry (window A 1 1 [L] [9] []).reverse 0=0 := by
      simp only [shorter_source_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        at target_zero
      omega
    exact ih shorter_source_zero shorter_target_zero

private theorem split_five (V : List Nat) (hv : 5≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::V.drop 5 := by
  match V with
  | a::b::c::d::e::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv

private theorem phase74_drop_seven (T : List Nat) (L : Nat)
    (hk : exitCarry T.reverse 1=0) :
    (window (8::8::8::17::4::14::9::T) 0 1 [L] [8] []).drop 7 =
      window T 1 1 [L] [9] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hk]

theorem right228_phase74_prefix8174149_no_double_zero_fifth
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,5≤(R p).length)
    (a74 : coeff (R 74) 0=8) (b74 : coeff (R 74) 1=17)
    (c74 : coeff (R 74) 2=4) (d74 : coeff (R 74) 3=14)
    (e74 : coeff (R 74) 4=9)
    (f74 : exitCarry ((R 74).drop 5).reverse (tableFrame 74).highIn=0)
    (f75 : exitCarry ((R 75).drop 5).reverse (tableFrame 75).highIn=0) :
    False := by
  let T : List Nat := (R 74).drop 5
  let U : List Nat := (R 75).drop 5
  have row74 := split_five (R 74) (hw (74 : Fin 228))
  rw [a74,b74,c74,d74,e74] at row74
  change R 74=8::17::4::14::9::T at row74
  have row75 : R 75=coeff (R 75) 0::coeff (R 75) 1::
      coeff (R 75) 2::coeff (R 75) 3::coeff (R 75) 4::U :=
    split_five (R 75) (hw (75 : Fin 228))
  have source_zero : exitCarry T.reverse 1=0 := f74
  have target_zero : exitCarry U.reverse 0=0 := f75
  have edge := h 74 (by decide)
  change Accept (rightFrame (tableFrame 74) 0 8 16)
    ([8,8]++R 74) ([16,16]++R 75) at edge
  rw [row74] at edge
  let L : Nat :=
    if exitCarry (8::8::8::17::4::14::9::T) 0=0 then 0 else 1
  have whole :
      window (8::8::8::17::4::14::9::T) 0 1 [L] [8] []=
        ([16,16]++R 75)++[2] := by
    have actual := edge.2.2.1
    change window (8::8::8::17::4::14::9::T) 0 1
      (if exitCarry (8::8::8::17::4::14::9::T) 0=0 then [0] else [1])
      (if exitCarry (8::8::8::17::4::14::9::T).reverse 1=0 then [8] else [8])
      (if exitCarry (8::8::8::17::4::14::9::T) 0=0 then [] else [])=
        []++([16,16]++R 75)++[2] at actual
    by_cases low : exitCarry (8::8::8::17::4::14::9::T) 0=0
    all_goals
      simpa only [L,low,if_pos,if_neg,ite_self,List.nil_append] using actual
  have tail := congrArg (fun W : List Nat => W.drop 7) whole
  change (window (8::8::8::17::4::14::9::T) 0 1 [L] [8] []).drop 7=
    (([16,16]++R 75)++[2]).drop 7 at tail
  rw [phase74_drop_seven T L source_zero,row75] at tail
  simp only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
    at tail
  apply zero_reverse_one_shifted_nine_impossible T L source_zero
  rw [tail]
  simpa [List.reverse_append,exit_append,exitCarry] using target_zero

#print axioms right228_phase74_prefix8174149_no_double_zero_fifth
end N76RightPhaseSeventyFourPrefix8174149NoZeroFifth
