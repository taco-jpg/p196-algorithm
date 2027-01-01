import P196.UniformCapLeftTailDynamics.RootEightPaddedFifteenOnePositiveObstruction
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenLastFifteenBeforeFifty

/-! The last15 history cannot have following reflected phase53 cell1.
The complete backward49/50 record is retained. In its z=9, next-cell5
branch, the SAME following source carry must be1. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates PhaseTwentyTwentyFourSixTenSourcePeeling
open PaddedFifteenOnePositiveObstruction
open PhaseFiftyThreeSeventeenExcessRightAncestry
open PhaseFiftyThreeSeventeenLastFifteenBeforeFifty
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeSeventeenLastFifteenOneExclusion

private theorem head_word (W : List Nat) (n : Nat)
    (hn : 0<n) (hh : W.headD 0=n) : W=n::W.tail := by
  cases W with
  | nil => simp only [List.headD_nil] at hh; omega
  | cons x X =>
    simp only [List.headD_cons] at hh
    simpa only [List.tail_cons,hh]

private theorem tail_bounded (W : List Nat) (hW : bounded W) : bounded W.tail := by
  cases W with
  | nil => intro x hx; cases hx
  | cons x X =>
    intro y hy
    exact hW y (List.mem_cons_of_mem x hy)

theorem phase53_last_fifteen_following_not_one
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat)
    (last57 last63 : Nat) (P T X : List Nat)
    (d c x : Nat) (U V W : List Nat) (z : Nat) (Z : List Nat)
    (h : SeventeenLast53FifteenRightData Q C D E F K R A B
      a f J H last57 last63 P T X d c x U V W z Z) :
    V.headD 0≠1 := by
  intro hOne
  let V0 := V.tail
  have hVword : V=1::V0 := head_word V 1 (by decide) hOne
  have hV0 : bounded V0 := tail_bounded V h.earlier.bounded53_prefix
  have hD4 : d=4 := by
    have hc := h.last53
    rcases h.earlier.rows with h10|h15|h12
    · omega
    · exact h15.1
    · omega
  have hUzero : exitCarry U.reverse 0=0 := by
    have hc := h.last53
    rcases h.earlier.rows with h10|h15|h12
    · omega
    · exact h15.2.1
    · omega
  have hBefore : Terminal16State ((5+10)::1::(V0++[15])) 5 := by
    simpa only [h.earlier.reverse_word53,h.last53,hVword,
      List.cons_append,Nat.reduceAdd] using h.earlier.right_state53
  have hState : Terminal16State (V0++[15]) 2 :=
    terminal16_excess_low_step (V0++[15]) 5 1 (by decide) (by decide) hBefore
  have hImageBit : exitCarry (aligned V 1 1).reverse 1≤1 :=
    exit_bound (aligned V 1 1).reverse 1 (by decide)
      (fun y hy => h.earlier.bounded54_prefix_image y (List.mem_reverse.mp hy))
  have hMap54 : paddedScan (aligned V 1 1) 1 1
      (1+exitCarry (aligned V 1 1).reverse 1) 5=U := by
    have hm : (11+exitCarry (aligned V 1 1).reverse 1)%10=
        1+exitCarry (aligned V 1 1).reverse 1 := by omega
    simpa only [h.last53,h.target_reverse,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,hm] using h.earlier.full_tail54
  have hNextBit : exitCarry (aligned U 0 0).reverse 1≤1 :=
    exit_bound (aligned U 0 0).reverse 1 (by decide)
      (fun y hy => h.earlier.bounded56_prefix_image y (List.mem_reverse.mp hy))
  have hMap56 : paddedScan (aligned U 0 0) 0 1
      (8+exitCarry (aligned U 0 0).reverse 1) 8=last57::P := by
    have hm : (8+exitCarry (aligned U 0 0).reverse 1)%10=
        8+exitCarry (aligned U 0 0).reverse 1 := Nat.mod_eq_of_lt (by omega)
    simpa only [hD4,hUzero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      hm,h.earlier.earlier.boundary58.reverse_word] using h.earlier.full_tail56
  exact state_two_one_following_two_maps_impossible V0 U P last57
    hV0 h.earlier.bounded55_prefix h.earlier.earlier.boundary58.bounded_prefix
    (by simpa only [hVword] using h.earlier.bounded54_prefix_image)
    h.earlier.bounded56_prefix_image hState h.earlier.earlier.boundary58.rows
    (by simpa only [hVword] using hMap54) hMap56

structure SeventeenLastFifteenOneExcludedData
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat)
    (last57 last63 : Nat) (P T X : List Nat)
    (d c x : Nat) (U V W : List Nat) (z : Nat) (Z : List Nat)
    (u v r s : Nat) (M : List Nat) : Prop where
  earlier : SeventeenLastFifteenPhase49Data Q C D E F K R A B
    a f J H last57 last63 P T X d c x U V W z Z u v r s M
  following53_not_one : V.headD 0≠1
  nine_five_following : z=9 → Z.headD 0=5 → exitCarry Z.tail.reverse 1=1

theorem phase53_last_fifteen_one_excluded_complete
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat)
    (last57 last63 : Nat) (P T X : List Nat)
    (d c x : Nat) (U V W : List Nat) (z : Nat) (Z : List Nat)
    (u v r s : Nat) (M : List Nat)
    (h : SeventeenLastFifteenPhase49Data Q C D E F K R A B
      a f J H last57 last63 P T X d c x U V W z Z u v r s M) :
    SeventeenLastFifteenOneExcludedData Q C D E F K R A B
      a f J H last57 last63 P T X d c x U V W z Z u v r s M := by
  have hNotOne := phase53_last_fifteen_following_not_one Q C D E F K R A B
    a f J H last57 last63 P T X d c x U V W z Z h.earlier
  refine
    { earlier := h
      following53_not_one := hNotOne
      nine_five_following := ?_ }
  intro hz hZhead
  let Z0 := Z.tail
  have hZword : Z=5::Z0 := head_word Z 5 (by decide) hZhead
  have hZ0 : bounded Z0 := tail_bounded Z h.earlier.excess.tail_bounded
  have hBit : exitCarry Z0.reverse 1≤1 :=
    exit_bound Z0.reverse 1 (by decide)
      (fun y hy => hZ0 y (List.mem_reverse.mp hy))
  by_cases hZero : exitCarry Z0.reverse 1=0
  · have hImage : aligned Z 1 1=11::aligned Z0 0 1 := by
      simp only [hZword,aligned_cons,hZero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hMap : paddedScan (aligned Z 1 1) 0 0 0 7=V := by
      simpa only [hz,Nat.reduceAdd,Nat.reduceDiv] using h.earlier.excess.full_tail_map
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap
    rw [hImage,padded_scan_cons] at hh
    have hVone : V.headD 0=1 := by
      simpa only [List.headD_cons,Nat.add_zero,Nat.reduceMod] using hh.symm
    exact False.elim (hNotOne hVone)
  · change exitCarry Z0.reverse 1=1
    omega

#print axioms phase53_last_fifteen_following_not_one
#print axioms phase53_last_fifteen_one_excluded_complete

end PhaseFiftyThreeSeventeenLastFifteenOneExclusion
end UniformCapLeftTailDynamics
