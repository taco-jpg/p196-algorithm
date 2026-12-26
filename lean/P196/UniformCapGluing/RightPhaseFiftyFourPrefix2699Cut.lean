import P196.UniformCapGluing.RightPhaseThirtyTwoZeroLatch

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.

The existing accepted finite dual-nine latch is applied to the actual
high54 edge. The original source prefix [2,6,9,9], actual drop-three
exit one at54 and actual drop-four exit one at55 are incompatible.
The whole physical window, original high inlets 1/0, actual low inlet
zero, actual terminal border2 and independent widths are retained.
The finite induction is reused through its existing public API and
receives zero repeated mathematical credit.
-/
namespace N76RightPhaseFiftyFourPrefix2699Cut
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

private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

private theorem fourth_exit
    (V : List Nat) (hv : 4≤V.length) (hi : Nat) :
    exitCarry (V.drop 3).reverse hi=
      (coeff V 3+exitCarry (V.drop 4).reverse hi)/10 := by
  have row := split_four V hv
  have suffix : V.drop 3=coeff V 3::V.drop 4 := by
    rw [row]
    rfl
  rw [suffix,reverse_exit]

/- Exact same window-cons reduction as the accepted phase32 adapter,
with the original phase54 six-cell prefix and inlet one. -/
private theorem phase54_drop_six (T : List Nat) (L : Nat)
    (hk : exitCarry T.reverse 1=1) :
    (window (2::2::2::6::9::9::T) 0 1 [L] [2] []).drop 6 =
      window T 0 1 [L] [0] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hk]

/-- The actual high54 edge cannot preserve the two indicated carries. -/
theorem right228_phase54_prefix2699_actual_carries_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a54 : coeff (R 54) 0=2) (b54 : coeff (R 54) 1=6)
    (c54 : coeff (R 54) 2=9) (d54 : coeff (R 54) 3=9)
    (k54 : exitCarry ((R 54).drop 3).reverse (tableFrame 54).highIn=1)
    (e55 : exitCarry ((R 55).drop 4).reverse (tableFrame 55).highIn=1) :
    False := by
  let T : List Nat := (R 54).drop 4
  let U : List Nat := (R 55).drop 4
  have len54 : 4≤(R (54 : Nat)).length := hw (54 : Fin 228)
  have len55 : 4≤(R (55 : Nat)).length := hw (55 : Fin 228)
  have row54 := split_four (R 54) len54
  rw [a54,b54,c54,d54] at row54
  change R 54=2::6::9::9::T at row54
  have row55 : R 55=coeff (R 55) 0::coeff (R 55) 1::
      coeff (R 55) 2::coeff (R 55) 3::U :=
    split_four (R 55) len55

  have bound54 : exitCarry T.reverse 1≤1 :=
    actual_suffix_bound R h (54 : Fin 228) 4
  have carry54 := fourth_exit (R 54) len54 (tableFrame 54).highIn
  rw [d54,k54] at carry54
  change 1=(9+exitCarry T.reverse 1)/10 at carry54
  have source_exit : exitCarry T.reverse 1=1 := by omega
  have target_exit : exitCarry U.reverse 0=1 := e55

  have edge54 := h 54 (by decide)
  change Accept (rightFrame (tableFrame 54) 0 2 4)
    ([2,2]++R 54) ([4,4]++R 55) at edge54
  rw [row54] at edge54
  have boundedT : ∀ q ∈ T,q≤18 := by
    intro q hq
    exact edge54.1 q (by simp [hq])
  let L : Nat := if exitCarry (2::2::2::6::9::9::T) 0=0 then 0 else 1
  have hL : L≤9 := by dsimp [L]; split <;> omega
  have whole54 :
      window (2::2::2::6::9::9::T) 0 1 [L] [2] [] =
        ([4,4]++R 55)++[2] := by
    have whole := edge54.2.2.1
    change window (2::2::2::6::9::9::T) 0 1
      (if exitCarry (2::2::2::6::9::9::T) 0=0 then [0] else [1])
      (if exitCarry (2::2::2::6::9::9::T).reverse 1=0 then [2] else [2])
      (if exitCarry (2::2::2::6::9::9::T) 0=0 then [] else []) =
        []++([4,4]++R 55)++[2] at whole
    by_cases hl : exitCarry (2::2::2::6::9::9::T) 0=0 <;>
      by_cases hg : exitCarry (2::2::2::6::9::9::T).reverse 1=0
    all_goals
      simpa only [L,hl,hg,if_pos,if_neg,List.nil_append] using whole

  have tail := congrArg (fun W : List Nat => W.drop 6) whole54
  change (window (2::2::2::6::9::9::T) 0 1 [L] [2] []).drop 6 =
    (([4,4]++R 55)++[2]).drop 6 at tail
  rw [phase54_drop_six T L source_exit,row55] at tail
  simp only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
    at tail
  apply N76RightPhaseThirtyTwoZeroLatch.small_boundary_dual_nine_latch_impossible
    T 1 L (by decide) hL boundedT source_exit
  rw [tail]
  simpa [List.reverse_append,exit_append,exitCarry] using target_exit

end N76RightPhaseFiftyFourPrefix2699Cut
#print axioms N76RightPhaseFiftyFourPrefix2699Cut.right228_phase54_prefix2699_actual_carries_impossible
