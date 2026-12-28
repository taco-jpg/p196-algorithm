import P196.UniformCapGluing.RightPhaseThirtyTwoZeroLatch

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The accepted small-boundary dual-nine latch already permits high inlet1.
This new physical adapter retains original78 prefix[2,2,11,4,9],
source high inlet1, target79 high inlet0 and literal target border2.
Independent width5 allows empty drop5 tails. The generic finite induction
and the retained physical56 proof pattern receive zero repeated credit.
This source is separate from every frozen native selection.
-/
namespace N76RightPhaseSeventyEightPrefix22149ZeroLatch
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

private theorem phase78_drop_seven (T : List Nat) (L : Nat)
    (hg : exitCarry T.reverse 1=1) :
    (window (2::2::2::2::11::4::9::T) 0 1 [L] [2] []).drop 7 =
      window T 0 1 [L] [0] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hg]

theorem right228_phase78_prefix22149_no_double_one
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,5≤(R p).length)
    (a78 : coeff (R 78) 0=2) (b78 : coeff (R 78) 1=2)
    (c78 : coeff (R 78) 2=11) (d78 : coeff (R 78) 3=4)
    (f78 : coeff (R 78) 4=9)
    (g78 : exitCarry ((R 78).drop 5).reverse (tableFrame 2).highIn=1)
    (g79 : exitCarry ((R 79).drop 5).reverse (tableFrame 3).highIn=1) :
    False := by
  let T : List Nat := (R 78).drop 5
  let U : List Nat := (R 79).drop 5
  have row78 := split_five (R 78) (hw (78 : Fin 228))
  rw [a78,b78,c78,d78,f78] at row78
  change R 78=2::2::11::4::9::T at row78
  have row79 :
      R 79=coeff (R 79) 0::coeff (R 79) 1::coeff (R 79) 2::
        coeff (R 79) 3::coeff (R 79) 4::U :=
    split_five (R 79) (hw (79 : Fin 228))
  have source_exit : exitCarry T.reverse 1=1 := g78
  have target_exit : exitCarry U.reverse 0=1 := g79
  have edge := h 78 (by decide)
  change Accept (rightFrame (tableFrame 2) 0 2 4)
    ([2,2]++R 78) ([4,4]++R 79) at edge
  rw [row78] at edge
  have boundedT : ∀ q ∈ T,q≤18 := by
    intro q hq
    exact edge.1 q (by simp [hq])
  let L : Nat :=
    if exitCarry (2::2::2::2::11::4::9::T) 0=0 then 0 else 1
  have hL : L≤9 := by dsimp [L]; split <;> omega
  have window78 :
      window (2::2::2::2::11::4::9::T) 0 1 [L] [2] [] =
        ([4,4]++R 79)++[2] := by
    have whole := edge.2.2.1
    change window (2::2::2::2::11::4::9::T) 0 1
      (if exitCarry (2::2::2::2::11::4::9::T) 0=0 then [0] else [1])
      (if exitCarry (2::2::2::2::11::4::9::T).reverse 1=0 then [2] else [2])
      (if exitCarry (2::2::2::2::11::4::9::T) 0=0 then [] else []) =
        []++([4,4]++R 79)++[2] at whole
    by_cases hl : exitCarry (2::2::2::2::11::4::9::T) 0=0 <;>
      by_cases hg : exitCarry (2::2::2::2::11::4::9::T).reverse 1=0
    all_goals simpa only [L,hl,hg,if_pos,if_neg,List.nil_append] using whole
  have tail := congrArg (fun W : List Nat => W.drop 7) window78
  change (window (2::2::2::2::11::4::9::T) 0 1 [L] [2] []).drop 7 =
    (([4,4]++R 79)++[2]).drop 7 at tail
  rw [phase78_drop_seven T L source_exit,row79] at tail
  simp only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
    at tail
  apply N76RightPhaseThirtyTwoZeroLatch.small_boundary_dual_nine_latch_impossible
    T 1 L (by decide) hL boundedT source_exit
  rw [tail]
  simpa [List.reverse_append,exit_append,exitCarry] using target_exit

end N76RightPhaseSeventyEightPrefix22149ZeroLatch
#print axioms N76RightPhaseSeventyEightPrefix22149ZeroLatch.right228_phase78_prefix22149_no_double_one
