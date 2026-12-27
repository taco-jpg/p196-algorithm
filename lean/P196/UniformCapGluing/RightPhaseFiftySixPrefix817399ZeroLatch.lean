import P196.UniformCapGluing.RightPhaseThirtyTwoZeroLatch

/-!
SOURCE ONLY, UNCOMPILED.

The generic small-boundary dual-nine latch is reused from the retained
phase32 module. The new endpoint is the original physical edge56 with
actual prefix [8,17,3,9,9], actual high inlet zero on both rows, and
the exact target border5. Independent widths permit empty drop5 tails.
No reproof or new credit for the generic finite induction is claimed.
-/
namespace N76RightPhaseFiftySixPrefix817399ZeroLatch
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76RightInteriorCoherence
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- Exact existing five-cell split; zero repeated mathematical credit. -/
private theorem split_five (V : List Nat) (hv : 5≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::V.drop 5 := by
  match V with
  | a::b::c::d::e::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv

private theorem phase56_drop_seven (T : List Nat) (L : Nat)
    (hg : exitCarry T.reverse 0=1) :
    (window (8::8::8::17::3::9::9::T) 0 0 [L] [8] []).drop 7 =
      window T 0 0 [L] [0] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hg]

/-- The original phase56 prefix [8,17,3,9,9] cannot have actual
drop-five reverse exit one on both sides of its high transition. -/
theorem right228_phase56_prefix817399_no_double_one
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,5≤(R p).length)
    (a56 : coeff (R 56) 0=8) (b56 : coeff (R 56) 1=17)
    (c56 : coeff (R 56) 2=3) (d56 : coeff (R 56) 3=9)
    (f56 : coeff (R 56) 4=9)
    (g56 : exitCarry ((R 56).drop 5).reverse (tableFrame 56).highIn=1)
    (g57 : exitCarry ((R 57).drop 5).reverse (tableFrame 57).highIn=1) :
    False := by
  let T : List Nat := (R 56).drop 5
  let U : List Nat := (R 57).drop 5
  have row56 := split_five (R 56) (hw (56 : Fin 228))
  rw [a56,b56,c56,d56,f56] at row56
  change R 56=8::17::3::9::9::T at row56
  have row57 :
      R 57=coeff (R 57) 0::coeff (R 57) 1::coeff (R 57) 2::
        coeff (R 57) 3::coeff (R 57) 4::U :=
    split_five (R 57) (hw (57 : Fin 228))
  have source_exit : exitCarry T.reverse 0=1 := g56
  have target_exit : exitCarry U.reverse 0=1 := g57
  have edge := h 56 (by decide)
  change Accept (rightFrame (tableFrame 56) 0 8 16)
    ([8,8]++R 56) ([16,16]++R 57) at edge
  rw [row56] at edge
  have boundedT : ∀ q ∈ T,q≤18 := by
    intro q hq
    exact edge.1 q (by simp [hq])
  let L : Nat :=
    if exitCarry (8::8::8::17::3::9::9::T) 0=0 then 4 else 5
  have hL : L≤9 := by dsimp [L]; split <;> omega
  have window56 :
      window (8::8::8::17::3::9::9::T) 0 0 [L] [8] [] =
        ([16,16]++R 57)++[5] := by
    have whole := edge.2.2.1
    change window (8::8::8::17::3::9::9::T) 0 0
      (if exitCarry (8::8::8::17::3::9::9::T) 0=0 then [4] else [5])
      (if exitCarry (8::8::8::17::3::9::9::T).reverse 0=0 then [8] else [8])
      (if exitCarry (8::8::8::17::3::9::9::T) 0=0 then [] else []) =
        []++([16,16]++R 57)++[5] at whole
    by_cases hl : exitCarry (8::8::8::17::3::9::9::T) 0=0 <;>
      by_cases hg : exitCarry (8::8::8::17::3::9::9::T).reverse 0=0
    all_goals simpa only [L,hl,hg,if_pos,if_neg,List.nil_append] using whole
  have tail := congrArg (fun W : List Nat => W.drop 7) window56
  change (window (8::8::8::17::3::9::9::T) 0 0 [L] [8] []).drop 7 =
    (([16,16]++R 57)++[5]).drop 7 at tail
  rw [phase56_drop_seven T L source_exit,row57] at tail
  simp only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
    at tail
  apply N76RightPhaseThirtyTwoZeroLatch.small_boundary_dual_nine_latch_impossible
    T 0 L (by decide) hL boundedT source_exit
  rw [tail]
  simpa [List.reverse_append,exit_append,exitCarry] using target_exit

end N76RightPhaseFiftySixPrefix817399ZeroLatch
#print axioms N76RightPhaseFiftySixPrefix817399ZeroLatch.right228_phase56_prefix817399_no_double_one
