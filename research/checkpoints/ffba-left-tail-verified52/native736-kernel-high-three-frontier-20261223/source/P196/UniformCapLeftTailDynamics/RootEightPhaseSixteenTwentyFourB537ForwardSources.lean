import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import Init.Data.List.Nat.TakeDrop

/-! Exact forward consequences of the original B537 prefix.
The final contradiction uses an explicit weakening of the original
phase25 eight-prefix cover, not a diagnostic A-table. Every suffix and
both scans remain fixed. No inverse or terminal checker is evaluated.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixteenTwentyFourB537ForwardSources

def b537Prefix : List Nat := [12,10,3,5,12,16,15,9,12]
def b537DImage : List Nat := [6,1,7,11,5,14,12,0,5]
def b537EPrefix : List Nat := [9,7,8,9,7,10,8,3,5]
def b537EImage (e : Nat) : List Nat := [9,15,16,18,15,0,17,6,10+e]
def b537SPrefix (e : Nat) : List Nat := [13,5,13,16,15,6,8,14,7+e]
def b537SImage (r : Nat) : List Nat := [7,12,7,14,11,13,17,8,17+r]
def b537APrefix (r : Nat) : List Nat := [7,10,10,12,7,6,12,16,16+r]
def b537AImage (r t : Nat) : List Nat := [15,1,2,5,15,13,5,14,13+2*r+t]
def b537PPrefix (r t : Nat) : List Nat := [7,3,7,11,10,9,10,9+2*r+t]

abbrev B537OriginalPhase25PrefixCover (X : List Nat) : Prop :=
  X.take 1=[5] ∨ X.take 5=[7,12,12,9,7] ∨
  X.take 6=[7,12,12,9,5,6] ∨ X.take 7=[7,12,12,9,5,2,5] ∨
  X.take 8=[7,12,12,9,5,2,1,3] ∨ X.take 8=[7,12,12,9,5,2,1,8]

theorem terminal16_b537_residual_reverse_zero
    (W : List Nat) (hW : bounded W)
    (hState : Terminal16State (b537Prefix++W) 4) :
    exitCarry W.reverse 1=0 := by
  have h0 : Terminal16State (12::10::3::5::12::16::15::9::12::W) 4 := by
    simpa only [b537Prefix,List.cons_append,List.nil_append] using hState
  have h1 : Terminal16State (10::3::5::12::16::15::9::12::W) 8 :=
    terminal16_normal_step _ 4 12 h0 (by decide) (by decide)
  have h2 : Terminal16State (3::5::12::16::15::9::12::W) 2 :=
    terminal16_normal_step _ 8 10 h1 (by decide) (by decide)
  have h3 : Terminal16State (5::12::16::15::9::12::W) 1 :=
    terminal16_normal_step _ 2 3 h2 (by decide) (by decide)
  have h4 : Terminal16State (12::16::15::9::12::W) 4 :=
    terminal16_normal_step _ 1 5 h3 (by decide) (by decide)
  have h5 : Terminal16State (16::15::9::12::W) 8 :=
    terminal16_normal_step _ 4 12 h4 (by decide) (by decide)
  have h6 : Terminal16State (15::9::12::W) 8 :=
    terminal16_normal_step _ 8 16 h5 (by decide) (by decide)
  have h7 : Terminal16State (9::12::W) 7 :=
    terminal16_normal_step _ 8 15 h6 (by decide) (by decide)
  have h8 : Terminal16State (12::W) 2 :=
    terminal16_normal_step _ 7 9 h7 (by decide) (by decide)
  have hBound : exitCarry W.reverse 1<=1 :=
    exit_bound W.reverse 1 (by decide)
      (fun x hx => hW x (List.mem_reverse.mp hx))
  by_cases hZero : exitCarry W.reverse 1=0
  · exact hZero
  · have hOne : exitCarry W.reverse 1=1 := by omega
    exact False.elim (terminal16_excess_reverse_impossible W 2 h8 hW hOne)


private theorem b537_fixed_B_alignment
    : N152CarrySeparation.NeutralRunInverse.aligned b537Prefix 1 0=
      b537DImage := by
  rfl

private theorem b537_fixed_phase16_prefix
    (H : List Nat)
    (hH : exitCarry H.reverse 1<=1) :
    (paddedScan (b537DImage++H) 0 1
      (3+exitCarry (b537DImage++H).reverse 1) 4).take 9=b537EPrefix := by
  have hBits : exitCarry H.reverse 1=0 ∨ exitCarry H.reverse 1=1 := by omega
  rcases hBits with hs | hs <;>
    simp only [b537DImage,b537EPrefix,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.singleton_append,exit_append,exitCarry,hs,
      Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.reduceMod,
      List.take_succ_cons,List.take_zero]

theorem b537_phase16_prefix
    (R : List Nat) (hR : bounded R)
    (hRr : exitCarry R.reverse 1=0)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned (b537Prefix++R) 1 1)) :
    (paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (b537Prefix++R) 1 1) 0 1
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (b537Prefix++R) 1 1).reverse 1) 4).take 9=b537EPrefix := by
  let H := N152CarrySeparation.NeutralRunInverse.aligned R 1 1
  have hForward : exitCarry b537Prefix 1=1 := by
    rfl
  have hSplit : N152CarrySeparation.NeutralRunInverse.aligned (b537Prefix++R) 1 1=b537DImage++H := by
    rw [aligned_append,hRr,hForward,b537_fixed_B_alignment]
  have hBoundH : bounded H := by
    intro x hx
    apply hImage x
    rw [hSplit]
    exact List.mem_append.mpr (Or.inr hx)
  have hReverseH : exitCarry H.reverse 1<=1 :=
    exit_bound H.reverse 1 (by decide)
      (fun x hx => hBoundH x (List.mem_reverse.mp hx))
  rw [hSplit]
  exact b537_fixed_phase16_prefix H hReverseH

private theorem b537_fixed_E_alignment
    (e : Nat) (he : e<=1)
    : N152CarrySeparation.NeutralRunInverse.aligned b537EPrefix 1 e=
      b537EImage e := by
  have hE : e=0 ∨ e=1 := by omega
  rcases hE with rfl | rfl <;> rfl

private theorem b537_fixed_phase18_prefix
    (H : List Nat) (e : Nat) (he : e<=1)
    (hH : exitCarry H.reverse 0<=1) :
    (paddedScan (b537EImage e++H) 0 0
      (3+exitCarry (b537EImage e++H).reverse 0) 2).take 9=b537SPrefix e := by
  have hE : e=0 ∨ e=1 := by omega
  have hBits : exitCarry H.reverse 0=0 ∨ exitCarry H.reverse 0=1 := by omega
  rcases hE with rfl | rfl <;>
    rcases hBits with hs | hs <;>
    simp only [b537EImage,b537SPrefix,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.singleton_append,exit_append,exitCarry,hs,
      Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.reduceMod,
      List.take_succ_cons,List.take_zero]

theorem b537_phase18_prefix
    (R : List Nat) (hR : bounded R)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned (b537EPrefix++R) 1 1)) :
    (paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (b537EPrefix++R) 1 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (b537EPrefix++R) 1 1).reverse 0) 2).take 9=b537SPrefix (exitCarry R.reverse 1) := by
  let e := exitCarry R.reverse 1
  let H := N152CarrySeparation.NeutralRunInverse.aligned R 0 1
  have he : e<=1 :=
    exit_bound R.reverse 1 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx))
  have hForward : exitCarry b537EPrefix 1=0 := by
    rfl
  have hSplit : N152CarrySeparation.NeutralRunInverse.aligned (b537EPrefix++R) 1 1=b537EImage e++H := by
    rw [aligned_append,hForward,b537_fixed_E_alignment e he]
  have hBoundH : bounded H := by
    intro x hx
    apply hImage x
    rw [hSplit]
    exact List.mem_append.mpr (Or.inr hx)
  have hReverseH : exitCarry H.reverse 0<=1 :=
    exit_bound H.reverse 0 (by decide)
      (fun x hx => hBoundH x (List.mem_reverse.mp hx))
  rw [hSplit]
  exact b537_fixed_phase18_prefix H e he hReverseH

private theorem b537_fixed_S_alignment
    (r : Nat) (hr : r<=1)
    : N152CarrySeparation.NeutralRunInverse.aligned (b537SPrefix 1) 1 r=
      b537SImage r := by
  have hR : r=0 ∨ r=1 := by omega
  rcases hR with rfl | rfl <;> rfl

private theorem b537_fixed_phase20_prefix
    (H : List Nat) (r : Nat) (hr : r<=1)
    (hH : exitCarry H.reverse 0<=1) :
    (paddedScan (b537SImage r++H) 0 0
      (exitCarry (b537SImage r++H).reverse 0) 8).take 9=b537APrefix r := by
  have hR : r=0 ∨ r=1 := by omega
  have hBits : exitCarry H.reverse 0=0 ∨ exitCarry H.reverse 0=1 := by omega
  rcases hR with rfl | rfl <;>
    rcases hBits with hs | hs <;>
    simp only [b537SImage,b537APrefix,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.singleton_append,exit_append,exitCarry,hs,
      Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.reduceMod,
      List.take_succ_cons,List.take_zero]

theorem b537_phase20_prefix
    (R : List Nat) (hR : bounded R)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned ((b537SPrefix 1)++R) 1 0)) :
    (paddedScan (N152CarrySeparation.NeutralRunInverse.aligned ((b537SPrefix 1)++R) 1 0) 0 0
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned ((b537SPrefix 1)++R) 1 0).reverse 0) 8).take 9=b537APrefix (exitCarry R.reverse 0) := by
  let r := exitCarry R.reverse 0
  let H := N152CarrySeparation.NeutralRunInverse.aligned R 0 0
  have hr : r<=1 :=
    exit_bound R.reverse 0 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx))
  have hForward : exitCarry (b537SPrefix 1) 1=0 := by
    rfl
  have hSplit : N152CarrySeparation.NeutralRunInverse.aligned ((b537SPrefix 1)++R) 1 0=b537SImage r++H := by
    rw [aligned_append,hForward,b537_fixed_S_alignment r hr]
  have hBoundH : bounded H := by
    intro x hx
    apply hImage x
    rw [hSplit]
    exact List.mem_append.mpr (Or.inr hx)
  have hReverseH : exitCarry H.reverse 0<=1 :=
    exit_bound H.reverse 0 (by decide)
      (fun x hx => hBoundH x (List.mem_reverse.mp hx))
  rw [hSplit]
  exact b537_fixed_phase20_prefix H r hr hReverseH

private theorem b537_fixed_A_alignment
    (r t : Nat) (hr : r<=1) (ht : t<=1)
    : N152CarrySeparation.NeutralRunInverse.aligned (b537APrefix r) 0 t=
      b537AImage r t := by
  have hR : r=0 ∨ r=1 := by omega
  have hT : t=0 ∨ t=1 := by omega
  rcases hR with rfl | rfl <;> rcases hT with rfl | rfl <;> rfl

private theorem b537_fixed_phase22_prefix
    (H : List Nat) (r t : Nat) (hr : r<=1) (ht : t<=1)
    (hH : exitCarry H.reverse 1<=1) :
    (paddedScan (b537AImage r t++H) 0 1
      (4+exitCarry (b537AImage r t++H).reverse 1) 4).take 9=10::b537PPrefix r t := by
  have hR : r=0 ∨ r=1 := by omega
  have hT : t=0 ∨ t=1 := by omega
  have hBits : exitCarry H.reverse 1=0 ∨ exitCarry H.reverse 1=1 := by omega
  rcases hR with rfl | rfl <;> rcases hT with rfl | rfl <;>
    rcases hBits with hs | hs <;>
    simp only [b537AImage,b537PPrefix,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.singleton_append,exit_append,exitCarry,hs,
      Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.reduceMod,
      List.take_succ_cons,List.take_zero]

theorem b537_phase22_prefix
    (R : List Nat) (r : Nat) (hr : r<=1) (hR : bounded R)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned ((b537APrefix r)++R) 0 1)) :
    (paddedScan (N152CarrySeparation.NeutralRunInverse.aligned ((b537APrefix r)++R) 0 1) 0 1
      (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned ((b537APrefix r)++R) 0 1).reverse 1) 4).take 9=10::b537PPrefix r (exitCarry R.reverse 1) := by
  let t := exitCarry R.reverse 1
  let H := N152CarrySeparation.NeutralRunInverse.aligned R 1 1
  have ht : t<=1 :=
    exit_bound R.reverse 1 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx))
  have hForward : exitCarry (b537APrefix r) 0=1 := by
    have hR : r=0 ∨ r=1 := by omega
    rcases hR with rfl | rfl <;> rfl
  have hSplit : N152CarrySeparation.NeutralRunInverse.aligned ((b537APrefix r)++R) 0 1=b537AImage r t++H := by
    rw [aligned_append,hForward,b537_fixed_A_alignment r t hr ht]
  have hBoundH : bounded H := by
    intro x hx
    apply hImage x
    rw [hSplit]
    exact List.mem_append.mpr (Or.inr hx)
  have hReverseH : exitCarry H.reverse 1<=1 :=
    exit_bound H.reverse 1 (by decide)
      (fun x hx => hBoundH x (List.mem_reverse.mp hx))
  rw [hSplit]
  exact b537_fixed_phase22_prefix H r t hr ht hReverseH

private theorem b537_fixed_phase24_bad_prefix
    (H : List Nat) (r t v : Nat)
    (hr : r<=1) (ht : t<=1) (hv : v<=1)
    (hH : exitCarry H.reverse 0<=1) :
    let G := N152CarrySeparation.NeutralRunInverse.aligned (b537PPrefix r t) 1 v++H
    let X := paddedScan G 0 0 (1+exitCarry G.reverse 0) 2
    X.take 7=[7,12,12,9,5,2,2] ∨
      X.take 8=[7,12,12,9,5,2,1,10] ∨
      X.take 8=[7,12,12,9,5,2,1,11] := by
  have hR : r=0 ∨ r=1 := by omega
  have hT : t=0 ∨ t=1 := by omega
  have hV : v=0 ∨ v=1 := by omega
  have hBits : exitCarry H.reverse 0=0 ∨ exitCarry H.reverse 0=1 := by omega
  rcases hR with rfl | rfl <;> rcases hT with rfl | rfl <;>
    rcases hV with rfl | rfl <;> rcases hBits with hs | hs <;>
    simp only [b537PPrefix,N152CarrySeparation.NeutralRunInverse.aligned,
      digits,List.zipWith_cons_cons,List.zipWith_nil_left,
      List.cons_append,List.nil_append,padded_scan_cons,
      List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.singleton_append,exit_append,exitCarry,hs,
      Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.reduceMod,
      List.take_succ_cons,List.take_zero,or_true,true_or]

theorem b537_phase24_bad_prefix
    (R : List Nat) (r t : Nat) (hr : r<=1) (ht : t<=1)
    (hR : bounded R)
    (hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (b537PPrefix r t++R) 1 1)) :
    let G := N152CarrySeparation.NeutralRunInverse.aligned (b537PPrefix r t++R) 1 1
    let X := paddedScan G 0 0 (1+exitCarry G.reverse 0) 2
    X.take 7=[7,12,12,9,5,2,2] ∨
      X.take 8=[7,12,12,9,5,2,1,10] ∨
      X.take 8=[7,12,12,9,5,2,1,11] := by
  let v := exitCarry R.reverse 1
  let H := N152CarrySeparation.NeutralRunInverse.aligned R 1 1
  have hv : v<=1 :=
    exit_bound R.reverse 1 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx))
  have hForward : exitCarry (b537PPrefix r t) 1=1 := by
    have hRbits : r=0 ∨ r=1 := by omega
    have hTbits : t=0 ∨ t=1 := by omega
    rcases hRbits with rfl | rfl <;> rcases hTbits with rfl | rfl <;> rfl
  have hSplit :
      N152CarrySeparation.NeutralRunInverse.aligned (b537PPrefix r t++R) 1 1=
        N152CarrySeparation.NeutralRunInverse.aligned (b537PPrefix r t) 1 v++H := by
    rw [aligned_append,hForward]
  have hBoundH : bounded H := by
    intro x hx
    apply hImage x
    rw [hSplit]
    exact List.mem_append.mpr (Or.inr hx)
  have hReverseH : exitCarry H.reverse 0<=1 :=
    exit_bound H.reverse 0 (by decide)
      (fun x hx => hBoundH x (List.mem_reverse.mp hx))
  dsimp only
  rw [hSplit]
  exact b537_fixed_phase24_bad_prefix H r t v hr ht hv hReverseH

private theorem b537_original_phase25_rejects_bad_prefix
    (X : List Nat) (hCover : B537OriginalPhase25PrefixCover X)
    (hBad :
      (X++[4]).take 7=[7,12,12,9,5,2,2] ∨
      (X++[4]).take 8=[7,12,12,9,5,2,1,10] ∨
      (X++[4]).take 8=[7,12,12,9,5,2,1,11]) : False := by
  rcases hCover with h1 | h5 | h6 | h7 | h8 | h8
  · have hSplit := (List.take_append_drop 1 X).symm
    rw [h1] at hSplit
    rw [hSplit] at hBad
    simp at hBad
  · have hSplit := (List.take_append_drop 5 X).symm
    rw [h5] at hSplit
    rw [hSplit] at hBad
    simp at hBad
  · have hSplit := (List.take_append_drop 6 X).symm
    rw [h6] at hSplit
    rw [hSplit] at hBad
    simp at hBad
  · have hSplit := (List.take_append_drop 7 X).symm
    rw [h7] at hSplit
    rw [hSplit] at hBad
    simp at hBad
  · have hSplit := (List.take_append_drop 8 X).symm
    rw [h8] at hSplit
    rw [hSplit] at hBad
    simp at hBad
  · have hSplit := (List.take_append_drop 8 X).symm
    rw [h8] at hSplit
    rw [hSplit] at hBad
    simp at hBad

theorem b537_bad_A_nine_impossible
    (A P X : List Nat) (r : Nat) (hr : r<=1)
    (hA : bounded A) (hP : bounded P)
    (hGA : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1))
    (hGP : bounded (N152CarrySeparation.NeutralRunInverse.aligned P 1 1))
    (hA9 : A.take 9=b537APrefix r)
    (h22 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 0 1
      (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=
      10::P)
    (h24 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2=
      X++[4])
    (hCover : B537OriginalPhase25PrefixCover X) : False := by
  have hSplitA : A=b537APrefix r++A.drop 9 := by
    rw [←hA9,List.take_append_drop]
  have hTailA : bounded (A.drop 9) := by
    intro x hx
    apply hA x
    rw [hSplitA]
    exact List.mem_append.mpr (Or.inr hx)
  have hImageA : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (b537APrefix r++A.drop 9) 0 1) := by
    rw [←hSplitA]
    exact hGA
  have hOut22 := b537_phase22_prefix (A.drop 9) r hr hTailA hImageA
  rw [←hSplitA,h22] at hOut22
  have hP8 : P.take 8=b537PPrefix r (exitCarry (A.drop 9).reverse 1) := by
    have hTail := congrArg List.tail hOut22
    simpa only [List.take_succ_cons,List.tail_cons] using hTail
  have hSplitP : P=b537PPrefix r (exitCarry (A.drop 9).reverse 1)++P.drop 8 := by
    rw [←hP8,List.take_append_drop]
  have hTailP : bounded (P.drop 8) := by
    intro x hx
    apply hP x
    rw [hSplitP]
    exact List.mem_append.mpr (Or.inr hx)
  have ht : exitCarry (A.drop 9).reverse 1<=1 :=
    exit_bound (A.drop 9).reverse 1 (by decide)
      (fun x hx => hTailA x (List.mem_reverse.mp hx))
  have hImageP : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned
        (b537PPrefix r (exitCarry (A.drop 9).reverse 1)++P.drop 8) 1 1) := by
    rw [←hSplitP]
    exact hGP
  have hBad := b537_phase24_bad_prefix (P.drop 8) r
    (exitCarry (A.drop 9).reverse 1) hr ht hTailP hImageP
  dsimp only at hBad
  rw [←hSplitP,h24] at hBad
  exact b537_original_phase25_rejects_bad_prefix X hCover hBad


theorem b537_full_forward_separation
    (B E S A P X : List Nat)
    (hB : bounded B) (hE : bounded E) (hS : bounded S)
    (hA : bounded A) (hP : bounded P)
    (hD : bounded (N152CarrySeparation.NeutralRunInverse.aligned B 1 1))
    (hGE : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 1 1))
    (hGS : bounded (N152CarrySeparation.NeutralRunInverse.aligned S 1 0))
    (hGA : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1))
    (hGP : bounded (N152CarrySeparation.NeutralRunInverse.aligned P 1 1))
    (hState : Terminal16State B 4)
    (hB9 : B.take 9=b537Prefix)
    (h16 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 0 1
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1) 4=E)
    (h18 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0) 2=
      S++[4])
    (h20 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=
      A++[16])
    (h22 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 0 1
      (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=
      10::P)
    (h24 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2=
      X++[4])
    (hCover : B537OriginalPhase25PrefixCover X) :
    exitCarry (B.drop 9).reverse 1=0 ∧
      E.take 9=b537EPrefix ∧
      exitCarry (E.drop 9).reverse 1=0 ∧
      S.take 9=b537SPrefix 0 := by
  have hSplitB : B=b537Prefix++B.drop 9 := by
    rw [←hB9,List.take_append_drop]
  have hTailB : bounded (B.drop 9) := by
    intro x hx
    apply hB x
    rw [hSplitB]
    exact List.mem_append.mpr (Or.inr hx)
  have hBState : Terminal16State (b537Prefix++B.drop 9) 4 := by
    rw [←hSplitB]
    exact hState
  have hBr := terminal16_b537_residual_reverse_zero (B.drop 9) hTailB hBState
  have hDsplit : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (b537Prefix++B.drop 9) 1 1) := by
    rw [←hSplitB]
    exact hD
  have hE9 := b537_phase16_prefix (B.drop 9) hTailB hBr hDsplit
  rw [←hSplitB,h16] at hE9
  have hSplitE : E=b537EPrefix++E.drop 9 := by
    rw [←hE9,List.take_append_drop]
  have hTailE : bounded (E.drop 9) := by
    intro x hx
    apply hE x
    rw [hSplitE]
    exact List.mem_append.mpr (Or.inr hx)
  have hGEframe : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (b537EPrefix++E.drop 9) 1 1) := by
    rw [←hSplitE]
    exact hGE
  have hESize : 9<=E.length := by
    have hTake : (E.take 9).length=9 := by rw [hE9]; rfl
    rw [←hTake]
    exact List.length_take_le' 9 E
  have h18Size := congrArg List.length h18
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h18Size
  simp only [List.length_append,List.length_cons,List.length_nil] at h18Size
  have hSSize : 9<=S.length := by omega
  have hS9 := b537_phase18_prefix (E.drop 9) hTailE hGEframe
  rw [←hSplitE,h18,List.take_append_of_le_length hSSize] at hS9
  have hEBound : exitCarry (E.drop 9).reverse 1<=1 :=
    exit_bound (E.drop 9).reverse 1 (by decide)
      (fun x hx => hTailE x (List.mem_reverse.mp hx))
  have hEr : exitCarry (E.drop 9).reverse 1=0 := by
    by_cases hZero : exitCarry (E.drop 9).reverse 1=0
    · exact hZero
    · have hOne : exitCarry (E.drop 9).reverse 1=1 := by omega
      have hSBad : S.take 9=b537SPrefix 1 := by simpa only [hOne] using hS9
      have hSplitS : S=b537SPrefix 1++S.drop 9 := by
        rw [←hSBad,List.take_append_drop]
      have hTailS : bounded (S.drop 9) := by
        intro x hx
        apply hS x
        rw [hSplitS]
        exact List.mem_append.mpr (Or.inr hx)
      have hGSframe : bounded
          (N152CarrySeparation.NeutralRunInverse.aligned (b537SPrefix 1++S.drop 9) 1 0) := by
        rw [←hSplitS]
        exact hGS
      have h20Size := congrArg List.length h20
      rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h20Size
      simp only [List.length_append,List.length_cons,List.length_nil] at h20Size
      have hASize : 9<=A.length := by omega
      have hA9 := b537_phase20_prefix (S.drop 9) hTailS hGSframe
      rw [←hSplitS,h20,List.take_append_of_le_length hASize] at hA9
      have hr : exitCarry (S.drop 9).reverse 0<=1 :=
        exit_bound (S.drop 9).reverse 0 (by decide)
          (fun x hx => hTailS x (List.mem_reverse.mp hx))
      exact False.elim (b537_bad_A_nine_impossible A P X
        (exitCarry (S.drop 9).reverse 0) hr hA hP hGA hGP hA9 h22 h24 hCover)
  have hSGood : S.take 9=b537SPrefix 0 := by simpa only [hEr] using hS9
  exact ⟨hBr,hE9,hEr,hSGood⟩

#print axioms terminal16_b537_residual_reverse_zero
#print axioms b537_fixed_B_alignment
#print axioms b537_fixed_phase16_prefix
#print axioms b537_phase16_prefix
#print axioms b537_fixed_E_alignment
#print axioms b537_fixed_phase18_prefix
#print axioms b537_phase18_prefix
#print axioms b537_fixed_S_alignment
#print axioms b537_fixed_phase20_prefix
#print axioms b537_phase20_prefix
#print axioms b537_fixed_A_alignment
#print axioms b537_fixed_phase22_prefix
#print axioms b537_phase22_prefix
#print axioms b537_fixed_phase24_bad_prefix
#print axioms b537_phase24_bad_prefix
#print axioms b537_original_phase25_rejects_bad_prefix
#print axioms b537_bad_A_nine_impossible
#print axioms b537_full_forward_separation
end PhaseSixteenTwentyFourB537ForwardSources
end UniformCapLeftTailDynamics
