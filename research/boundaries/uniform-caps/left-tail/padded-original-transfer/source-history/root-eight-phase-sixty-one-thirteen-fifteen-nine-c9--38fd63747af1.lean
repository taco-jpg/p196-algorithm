import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenFifteenNineSix
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyFourNineFollowingRows
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenEarlierSeven
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyTwoNineFollowingBound

/-! SAME actual R15/next9 positive-history C9 refinement.
The full D6/E11 record is retained. The complete following54/56/58 maps
give four rows; the SAME original52 map excludes following11 and12.
SOURCE_ONLY_NOT_COMPILED. This does not exclude the whole C9 branch. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixtyOneThirteenFifteenNineSix PhaseFiftyFourNineFollowingRows
open PhaseSixtyOneThirteenEarlierSeven PhaseFiftyTwoNineFollowingBound
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace PhaseSixtyOneThirteenFifteenNineC9

private theorem head_word (W : List Nat) (n : Nat)
    (hn : 0<n) (hh : W.headD 0=n) : W=n::W.tail := by
  cases W with
  | nil => simp only [List.headD_nil] at hh; omega
  | cons a A =>
    simp only [List.headD_cons] at hh
    simpa only [List.tail_cons,hh]

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

structure ThirteenFifteenNineC9Data
    (Q : Nat → List Nat) (C D E F K X R A B Z T U A1 B1 N P E1 D1 C1 : List Nat) : Prop where
  earlier : ThirteenFifteenNineSixElevenData Q C D E F K X R A B Z T U A1 B1 N P E1 D1
  word53_tail : C=9::C1
  canonical53_following : C1=C.tail
  bounded53_following : bounded C1
  image53_following_bounded : bounded (aligned C1 1 1)
  reverse53_following : exitCarry C1.reverse 1=1
  state53_following : Terminal16State (C1++[10,13]) 2
  residual54_following : paddedScan (aligned C1 1 1) 0 0
    (exitCarry (aligned C1 1 1).reverse 0) 2=D1
  rows53_55_57_following :
    (C1.headD 0=9 ∧ exitCarry C1.tail.reverse 1=1 ∧
      D1.headD 0=0 ∧ exitCarry D1.tail.reverse 0=1 ∧
      E1.headD 0=4 ∧ exitCarry E1.tail.reverse 1=0) ∨
    (C1.headD 0=10 ∧ exitCarry C1.tail.reverse 1=1 ∧
      D1.headD 0=2 ∧ exitCarry D1.tail.reverse 0=1 ∧
      E1.headD 0=8 ∧ exitCarry E1.tail.reverse 1=1)

theorem phase53_nine_fifteen_nine_correlated_rows
    (Q : Nat → List Nat) (C D E F K X R A B Z T U A1 B1 N P E1 D1 : List Nat)
    (h : ThirteenFifteenNineSixElevenData Q C D E F K X R A B Z T U A1 B1 N P E1 D1)
    (hC9 : C.headD 0=9) :
    ∃ C1, ThirteenFifteenNineC9Data Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C1 := by
  have hBase := h.earlier.earlier.earlier
  have hLate := hBase.earlier.earlier
  have h51 := hBase.earlier.phase51
  let C1 := C.tail
  have hWord : C=9::C1 := head_word C 9 (by decide) hC9
  have hC1 : bounded C1 := fun x hx => hLate.earlier.bounded_tail x
    (by rw [hWord]; exact List.mem_cons_of_mem 9 hx)
  have hC1bit := reverse_bit C1 1 hC1 (by decide)
  have hCr : exitCarry C1.reverse 1=1 := by
    have hh : (9+exitCarry C1.reverse 1)/10=1 := by
      simpa only [hWord,List.reverse_cons,exit_append,exitCarry]
        using hLate.earlier.reverse_tail
    omega
  have hImage : aligned C 1 1=0::aligned C1 1 1 := by
    rw [hWord,aligned_cons,hCr] <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hCI : bounded (aligned C1 1 1) := fun x hx => hLate.image54_bounded x
    (by rw [hImage]; exact List.mem_cons_of_mem 0 hx)
  have hCIbit := reverse_bit (aligned C1 1 1) 0 hCI (by decide)
  have hImageZero : exitCarry (aligned C 1 1).reverse 0=0 := by
    rw [hImage,List.reverse_cons,exit_append]
    change (0+exitCarry (aligned C1 1 1).reverse 0)/10=0
    omega
  have hState : Terminal16State (C1++[10,13]) 2 :=
    terminal16_normal_step (C1++[10,13]) 7 9
      (by simpa only [hWord,List.cons_append] using hBase.phase52.tail_state)
      (by decide) (by decide)
  have h54 : paddedScan (aligned C1 1 1) 0 0
      (exitCarry (aligned C1 1 1).reverse 0) 2=D1 := by
    have hh := hLate.residual54
    rw [hImageZero,hImage,padded_scan_cons,h.word55_tail] at hh
    have ht := (List.cons.inj hh).2
    have hm : (exitCarry (aligned C1 1 1).reverse 0)%10=
        exitCarry (aligned C1 1 1).reverse 0 := Nat.mod_eq_of_lt (by omega)
    simpa only [Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv,hm] using ht
  have hRows := phase54_56_58_nine_following_rows C1 D1 E1 T
    hC1 h.bounded55_following h.earlier.bounded57_following
    hCI h.image55_following_bounded h.earlier.image57_following_bounded
    hState hCr h.reverse55_following h.earlier.reverse57_following
    h54 h.residual56_following h.earlier.residual58_following
  have hReduced :
      (C1.headD 0=9 ∧ exitCarry C1.tail.reverse 1=1 ∧
        D1.headD 0=0 ∧ exitCarry D1.tail.reverse 0=1 ∧
        E1.headD 0=4 ∧ exitCarry E1.tail.reverse 1=0) ∨
      (C1.headD 0=10 ∧ exitCarry C1.tail.reverse 1=1 ∧
        D1.headD 0=2 ∧ exitCarry D1.tail.reverse 0=1 ∧
        E1.headD 0=8 ∧ exitCarry E1.tail.reverse 1=1) := by
    rcases hRows with hNine|hTen|hEleven|hTwelve
    · exact Or.inl hNine
    · exact Or.inr hTen
    · exfalso
      have hC1Word : C1=11::C1.tail := head_word C1 11 (by decide) hEleven.1
      have hTail : bounded C1.tail := fun x hx => hC1 x
        (by rw [hC1Word]; exact List.mem_cons_of_mem 11 hx)
      have h52 : paddedScan (aligned X 1 1) 0 1
          (7+exitCarry (aligned X 1 1).reverse 1) 4=
          9::11::(C1.tail++[10]) := by
        have hh := h51.residual52
        rw [hWord,hC1Word] at hh
        simpa only [List.cons_append] using hh
      exact phase52_nine_eleven_zero_impossible X C1.tail
        h51.bounded51 h51.image52_bounded h51.reverse51 h51.state51
        hTail hEleven.2.1 h52
    · exfalso
      have hC1Word : C1=12::C1.tail := head_word C1 12 (by decide) hTwelve.1
      have h52 : paddedScan (aligned X 1 1) 0 1
          (7+exitCarry (aligned X 1 1).reverse 1) 4=
          9::12::(C1.tail++[10]) := by
        have hh := h51.residual52
        rw [hWord,hC1Word] at hh
        simpa only [List.cons_append] using hh
      exact phase52_nine_twelve_impossible X C1.tail
        h51.bounded51 h51.image52_bounded h51.reverse51 h51.state51 h52
  exact ⟨C1,{
    earlier := h
    word53_tail := hWord
    canonical53_following := rfl
    bounded53_following := hC1
    image53_following_bounded := hCI
    reverse53_following := hCr
    state53_following := hState
    residual54_following := h54
    rows53_55_57_following := hReduced }⟩

#print axioms phase53_nine_fifteen_nine_correlated_rows
end PhaseSixtyOneThirteenFifteenNineC9
end UniformCapLeftTailDynamics
