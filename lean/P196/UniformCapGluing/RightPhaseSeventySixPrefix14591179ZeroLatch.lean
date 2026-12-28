import P196.UniformCapGluing.RightPhaseThirtyTwoZeroLatch

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original76 prefix[14,5,9,11,7,9] cannot have both actual drop6
reverse exits equal to1 at phases76 and77. The original high inlets
are1 and0; the complete shifted edge retains its target border5.
The actual frame0 low selector is0/1. No nonempty-tail premise is used.
The accepted finite dual-nine latch and the original78 proof pattern
are reused with zero repeated generic credit.
-/
namespace N76RightPhaseSeventySixPrefix14591179ZeroLatch
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76RightInteriorCoherence
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem split_six (V : List Nat) (hv : 6≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::coeff V 5::V.drop 6 := by
  match V with
  | a::b::c::d::e::f::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv
  | [_,_,_,_,_] => simp at hv

private theorem phase76_drop_eight (T : List Nat) (L : Nat)
    (hi : exitCarry T.reverse 1=1) :
    (window (14::14::14::5::9::11::7::9::T) 1 1 [L] [5] []).drop 8 =
      window T 0 1 [L] [0] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hi]

theorem right228_phase76_prefix14591179_no_double_one
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,6≤(R p).length)
    (a76 : coeff (R 76) 0=14) (b76 : coeff (R 76) 1=5)
    (c76 : coeff (R 76) 2=9) (d76 : coeff (R 76) 3=11)
    (f76 : coeff (R 76) 4=7) (x76 : coeff (R 76) 5=9)
    (i76 : exitCarry ((R 76).drop 6).reverse (tableFrame 0).highIn=1)
    (i77 : exitCarry ((R 77).drop 6).reverse (tableFrame 1).highIn=1) :
    False := by
  let T : List Nat := (R 76).drop 6
  let U : List Nat := (R 77).drop 6
  have row76 := split_six (R 76) (hw (76 : Fin 228))
  rw [a76,b76,c76,d76,f76,x76] at row76
  change R 76=14::5::9::11::7::9::T at row76
  have row77 :
      R 77=coeff (R 77) 0::coeff (R 77) 1::coeff (R 77) 2::
        coeff (R 77) 3::coeff (R 77) 4::coeff (R 77) 5::U :=
    split_six (R 77) (hw (77 : Fin 228))
  have source_exit : exitCarry T.reverse 1=1 := i76
  have target_exit : exitCarry U.reverse 0=1 := i77
  have edge := h 76 (by decide)
  change Accept (rightFrame (tableFrame 0) 1 5 10)
    ([14,14]++R 76) ([10,10]++R 77) at edge
  rw [row76] at edge
  have boundedT : ∀ q ∈ T,q≤18 := by
    intro q hq
    exact edge.1 q (by simp [hq])
  let L : Nat :=
    if exitCarry (14::14::14::5::9::11::7::9::T) 1=0 then 0 else 1
  have hL : L≤9 := by
    dsimp only [L]
    split <;> decide
  have window76 :
      window (14::14::14::5::9::11::7::9::T) 1 1 [L] [5] [] =
        ([10,10]++R 77)++[5] := by
    have whole := edge.2.2.1
    change window (14::14::14::5::9::11::7::9::T) 1 1
      (if exitCarry (14::14::14::5::9::11::7::9::T) 1=0 then [0] else [1])
      (if exitCarry (14::14::14::5::9::11::7::9::T).reverse 1=0 then [5] else [5])
      (if exitCarry (14::14::14::5::9::11::7::9::T) 1=0 then [] else []) =
        []++([10,10]++R 77)++[5] at whole
    by_cases hl : exitCarry (14::14::14::5::9::11::7::9::T) 1=0 <;>
      by_cases hi : exitCarry (14::14::14::5::9::11::7::9::T).reverse 1=0
    all_goals simpa only [L,hl,hi,if_pos,if_neg,List.nil_append] using whole
  have tail := congrArg (fun W : List Nat => W.drop 8) window76
  change (window (14::14::14::5::9::11::7::9::T) 1 1 [L] [5] []).drop 8 =
    (([10,10]++R 77)++[5]).drop 8 at tail
  rw [phase76_drop_eight T L source_exit,row77] at tail
  simp only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
    at tail
  apply N76RightPhaseThirtyTwoZeroLatch.small_boundary_dual_nine_latch_impossible
    T 1 L (by decide) hL boundedT source_exit
  rw [tail]
  simpa [List.reverse_append,exit_append,exitCarry] using target_exit

end N76RightPhaseSeventySixPrefix14591179ZeroLatch
#print axioms N76RightPhaseSeventySixPrefix14591179ZeroLatch.right228_phase76_prefix14591179_no_double_one
