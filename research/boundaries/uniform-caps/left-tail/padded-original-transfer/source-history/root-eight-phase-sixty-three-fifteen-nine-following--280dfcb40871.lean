import P196.UniformCapLeftTailDynamics.RootEightPaddedStateZeroElevenPositive
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenPhaseFiftyNineSixSeven

/-! The SAME complete64/66/68--75 record excludes the phase63 tail
prefix15,9 when its following reflected inlet1 outlet is positive.
The head13 caller retains the complete four-row earlier record.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates PhaseTwentyTwentyFourSixTenSourcePeeling
open PaddedStateZeroElevenPositive PhaseSixtyThreeEightFutureRows
open PhaseFiftyThreeSeventeenLateRecurrence
open PhaseSixtyOneThirteenPhaseFiftyNineSixSeven
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyThreeFifteenNineFollowing

private theorem head_word (W : List Nat) (n : Nat)
    (hn : 0<n) (hh : W.headD 0=n) : W=n::W.tail := by
  cases W with
  | nil => simp only [List.headD_nil] at hh; omega
  | cons x X =>
    simp only [List.headD_cons] at hh
    simpa only [List.tail_cons,hh]

private theorem tail_bounded (W : List Nat) (hW : bounded W) :
    bounded W.tail := by
  cases W with
  | nil => intro x hx; cases hx
  | cons x X =>
    intro y hy
    exact hW y (List.mem_cons_of_mem x hy)

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem appended_head (X Y : List Nat) (hX : X≠[]) :
    (X++Y).headD 0=X.headD 0 := by
  cases X with
  | nil => exact False.elim (hX rfl)
  | cons x X => rfl

private theorem nine_positive (s : Nat) (hs : s≤1)
    (h : (9+s)/10=1) : s=1 := by omega

private theorem bit_zero_quot (s : Nat) (hs : s≤1) :
    (0+s)/10=0 ∧ (0+s)%10=s := by omega

private theorem small_quot (x s : Nat) (hx : x≤6) (hs : s≤1) :
    (x+s)/10=0 := by omega

private theorem bit_mod_two (s : Nat) (hs : s≤1) : (2+s)%10=2+s := by omega

private theorem bit_mod_five (s : Nat) (hs : s≤1) :
    (5+s)%10=5+s ∧ 5+s≤6 := by omega

private theorem add_three_two (s : Nat) : 3+(2+s)=5+s := by omega

private theorem add_five_three (s : Nat) : 5+s+3=8+s := by omega

private theorem eight_following (b r : Nat) (hb : b=8)
    (h : b=6 ∨ (b=8 ∧ r=1) ∨ (b=9 ∧ r=0)) : r=1 := by
  rcases h with h6|h8|h9 <;> omega

private theorem eight_plus_bit_positive (s v : Nat)
    (hs : s≤1) (hv : v≤1) (h : (8+s+v)/10=1) : s=1 := by omega

private theorem bit_ne_one_zero (r : Nat) (hr : r≤1) (hn : r≠1) : r=0 := by omega

theorem phase63_fifteen_nine_positive_impossible
    (Q : Nat → List Nat) (R A B : List Nat)
    (h : SixtyThreeEightFutureData Q R A B)
    (hRhead : R.headD 0=15)
    (hUhead : R.tail.headD 0=9)
    (hUreverse : exitCarry R.tail.reverse 1=1) : False := by
  let U := R.tail
  let V := U.tail
  have hRword : R=15::U := head_word R 15 (by decide) hRhead
  have hUword : U=9::V := head_word U 9 (by decide) hUhead
  have hU : bounded U := tail_bounded R h.bounded63_tail
  have hV : bounded V := tail_bounded U hU
  have hv := reverse_bit V 1 hV (by decide)
  have hUr : exitCarry U.reverse 1=1 := hUreverse
  have hVreverse : exitCarry V.reverse 1=1 := nine_positive
    (exitCarry V.reverse 1) hv
    (by simpa only [hUword,List.reverse_cons,exit_append,exitCarry] using hUr)
  have hUstate : Terminal16State (U++[16,16]) 9 :=
    terminal16_normal_step (U++[16,16]) 6 15
      (by simpa only [hRword,List.cons_append] using h.state63_tail)
      (by decide) (by decide)
  have hVstate : Terminal16State (V++[16,16]) 0 :=
    terminal16_normal_step (V++[16,16]) 9 9
      (by simpa only [hUword,List.cons_append] using hUstate)
      (by decide) (by decide)
  let J := aligned U 1 1
  let M := aligned V 1 1
  have hImageR : aligned R 0 1=11::J := by
    simp only [hRword,aligned_cons,hUr,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,J]
  have hJ : bounded J := fun x hx => h.bounded63_image x
    (by rw [hImageR]; exact List.mem_cons_of_mem 11 hx)
  have hJword : J=0::M := by
    simp only [J,hUword,aligned_cons,hVreverse,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,M]
  have hM : bounded M := fun x hx => hJ x
    (by rw [hJword]; exact List.mem_cons_of_mem 0 hx)
  have hm := reverse_bit M 1 hM (by decide)
  obtain ⟨hMquot,hMmod⟩ := bit_zero_quot (exitCarry M.reverse 1) hm
  have hJreverse : exitCarry J.reverse 1=0 := by
    rw [hJword,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using hMquot
  have hImageRreverse : exitCarry (aligned R 0 1).reverse 1=1 := by
    simp only [hImageR,List.reverse_cons,exit_append,exitCarry,hJreverse,
      Nat.reduceAdd,Nat.reduceDiv]
  have hAhead : A.headD 0=11 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h.residual64
    rw [hImageRreverse,hImageR,padded_scan_cons] at hh
    simpa only [List.headD_cons,
      appended_head A [10] h.later65_69.nonempty65_tail,
      Nat.reduceAdd,Nat.reduceMod] using hh.symm
  let T := A.tail
  let W := T.tail
  have hAword : A=11::T := head_word A 11 (by decide) hAhead
  have hT : bounded T := tail_bounded A h.later65_69.bounded65_tail
  have hW : bounded W := tail_bounded T hT
  have hs := reverse_bit W 1 hW (by decide)
  have hTail64 : paddedScan J 1 1 1 4=T++[10] := by
    have hh := h.residual64
    rw [hImageR,hAword,List.cons_append,padded_scan_cons] at hh
    have ht := (List.cons.inj hh).2
    change paddedScan J 1 1 ((11+exitCarry J.reverse 1)%10) 4=T++[10] at ht
    simpa only [hJreverse,Nat.reduceAdd,Nat.reduceMod] using ht
  have hTne : T≠[] := by
    intro hn
    have hh := congrArg (fun L : List Nat => L.headD 0) hTail64
    rw [hJword,padded_scan_cons] at hh
    have hBad : (2:Nat)=10 := by
      simpa only [hn,List.nil_append,List.headD_cons,
        Nat.reduceAdd,Nat.reduceMod] using hh
    exact (by decide : ¬((2:Nat)=10)) hBad
  have hThead : T.headD 0=2 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hTail64
    rw [hJword,padded_scan_cons] at hh
    simpa only [List.headD_cons,appended_head T [10] hTne,
      Nat.reduceAdd,Nat.reduceMod] using hh.symm
  have hTword : T=2::W := head_word T 2 (by decide) hThead
  have hTreverse : exitCarry T.reverse 1=0 := by
    rw [hTword,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using small_quot 2 (exitCarry W.reverse 1) (by decide) hs
  let L := aligned T 1 1
  let N := aligned W 0 1
  have hImageA : aligned A 1 1=3::L := by
    simp only [hAword,aligned_cons,hTreverse,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,L]
  have hL : bounded L := fun x hx => h.later65_69.bounded65_image x
    (by rw [hImageA]; exact List.mem_cons_of_mem 3 hx)
  have hLword : L=(5+exitCarry W.reverse 1)::N := by
    simp only [L,hTword,aligned_cons,bit_mod_two (exitCarry W.reverse 1) hs,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,N] <;>
      exact congrArg (fun n : Nat => n::aligned W 0 1)
      (add_three_two (exitCarry W.reverse 1))
  have hN : bounded N := fun x hx => hL x
    (by rw [hLword]; exact List.mem_cons_of_mem (5+exitCarry W.reverse 1) hx)
  have hn := reverse_bit N 0 hN (by decide)
  obtain ⟨hFiveMod,hFiveLe⟩ := bit_mod_five (exitCarry W.reverse 1) hs
  have hLreverse : exitCarry L.reverse 0=0 := by
    rw [hLword,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using
        small_quot (5+exitCarry W.reverse 1) (exitCarry N.reverse 0) hFiveLe hn
  have hImageAreverse : exitCarry (aligned A 1 1).reverse 0=0 := by
    simp only [hImageA,List.reverse_cons,exit_append,exitCarry,hLreverse,
      Nat.reduceAdd,Nat.reduceDiv]
  have hBhead : B.headD 0=8 := by
    have hh := congrArg (fun Z : List Nat => Z.headD 0) h.later65_69.residual66
    rw [hImageAreverse,hImageA,padded_scan_cons] at hh
    simpa only [List.headD_cons,appended_head B [4] h.later65_69.nonempty67_tail,
      Nat.reduceAdd,Nat.reduceMod] using hh.symm
  let Z := B.tail
  have hBword : B=8::Z := head_word B 8 (by decide) hBhead
  have hZ : bounded Z := tail_bounded B h.later65_69.bounded67_tail
  have hZreverse : exitCarry Z.reverse 0=1 :=
    eight_following (B.headD 0) (exitCarry B.tail.reverse 0)
      hBhead h.following65_75.tail67_rows
  have hZne : Z≠[] := by
    intro hz
    have hBad : (0:Nat)=1 := by
      simpa only [hz,List.reverse_nil,exitCarry] using hZreverse
    exact (by decide : ¬((0:Nat)=1)) hBad
  have hTail66 : paddedScan L 0 0 3 2=Z++[4] := by
    have hh := h.later65_69.residual66
    rw [hImageA,hBword,List.cons_append,padded_scan_cons] at hh
    have ht := (List.cons.inj hh).2
    change paddedScan L 0 0 ((3+exitCarry L.reverse 0)%10) 2=Z++[4] at ht
    simpa only [hLreverse,Nat.reduceAdd,Nat.reduceMod] using ht
  have hZhead : Z.headD 0=8+exitCarry W.reverse 1 := by
    have hh := congrArg (fun T0 : List Nat => T0.headD 0) hTail66
    rw [hLword,padded_scan_cons] at hh
    have he : 5+exitCarry W.reverse 1+3=Z.headD 0 := by
      simpa only [List.headD_cons,appended_head Z [4] hZne,
        Nat.add_zero,hFiveMod] using hh
    exact he.symm.trans (add_five_three (exitCarry W.reverse 1))
  obtain ⟨z,Zt,hZword⟩ := List.exists_cons_of_ne_nil hZne
  have hZt : bounded Zt := fun x hx => hZ x
    (by rw [hZword]; exact List.mem_cons_of_mem z hx)
  have hzt := reverse_bit Zt 0 hZt (by decide)
  have hzhead : z=8+exitCarry W.reverse 1 := by
    simpa only [hZword,List.headD_cons] using hZhead
  have hZquot : (8+exitCarry W.reverse 1+exitCarry Zt.reverse 0)/10=1 := by
    simpa only [hZword,List.reverse_cons,exit_append,exitCarry,hzhead] using hZreverse
  have hWreverse : exitCarry W.reverse 1=1 :=
    eight_plus_bit_positive (exitCarry W.reverse 1)
      (exitCarry Zt.reverse 0) hs hzt hZquot
  have hFinal64 : paddedScan M 0 1 (exitCarry M.reverse 1) 4=W++[10] := by
    have hh := hTail64
    rw [hJword,hTword,List.cons_append,padded_scan_cons] at hh
    have ht := (List.cons.inj hh).2
    change paddedScan M 0 1 ((0+exitCarry M.reverse 1)%10) 4=W++[10] at ht
    simpa only [hMmod] using ht
  exact state_zero_eleven_zero_padding_positive_impossible V W [16,16]
    hV hW hM hVstate hVreverse hWreverse hFinal64

theorem phase61_thirteen_fifteen_nine_zero_following
    (Q : Nat → List Nat) (C D E F K : List Nat)
    (h : SeventeenLateRecurrenceData Q C D E F K 0 1 0) :
    ∃ X R A B, ThirteenPhase59SixSevenData Q C D E F K X R A B ∧
      (R.headD 0=15 → R.tail.headD 0=9 → exitCarry R.tail.reverse 1=0) := by
  obtain ⟨X,R,A,B,hCut⟩ := phase61_thirteen_phase59_six_seven Q C D E F K h
  refine ⟨X,R,A,B,hCut,?_⟩
  intro hr hu
  have hTail := tail_bounded R hCut.earlier.head13.future.bounded63_tail
  have hBit := reverse_bit R.tail 1 hTail (by decide)
  exact bit_ne_one_zero (exitCarry R.tail.reverse 1) hBit
    (fun hOne => phase63_fifteen_nine_positive_impossible Q R A B
      hCut.earlier.head13.future hr hu hOne)

#print axioms phase63_fifteen_nine_positive_impossible
#print axioms phase61_thirteen_fifteen_nine_zero_following

end PhaseSixtyThreeFifteenNineFollowing
end UniformCapLeftTailDynamics
