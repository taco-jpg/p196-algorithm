import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyFourB537ForwardSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenThirteenEndpointCompatibility
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenFifteenEndpointCompatibility

/-! Exact residual obstruction for the original B537 Q11 source-one row.
All four residual words stay fixed. The original source and image ports
are separate hypotheses; no inverse or terminal checker is evaluated.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open CarryAnnotatedPrefixInverse PaddedSuffixReverseCompatibility
open PhaseElevenThirteenEndpointCompatibility
open PhaseThirteenFifteenEndpointCompatibility
open PhaseSixteenTwentyFourB537ForwardSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537Q11PositiveResidualSources

def b537Q11OnePrefix : List Nat := [9,11,10,8,13,14,13,7,2,4]
def b537Q11OneRow : EndpointRow := (b537Q11OnePrefix,1,1)
def b537Q11OneImage : List Nat := [0,4,1,18,7,10,7,15,4,9]
def b537Q13FirstPrefix : List Nat := [2,4,5,10,16,8,8,13,10,14]
def b537Q13FirstRow : EndpointRow := (b537Q13FirstPrefix,0,1)
def b537Q13FirstImage : List Nat := [4,8,11,1,13,17,17,7,2,9]
def b537Phase15Ten (s : Nat) : List Nat :=
  [11,12,10,3,5,12,16,15,9,11+s]

private theorem b537_positive_head_scalar
    (x s g u : Nat) (hx : x<=13) (hs : s<=1) (hu : u<=1)
    (hSource : (x+s)/10=1)
    (hImage : g=x%10+(x+s)%10)
    (hImageReverse : (g+u)/10=1) :
    x=9 ∧ s=1 ∧ g=9 ∧ u=1 := by
  have hxLow : 9<=x := by omega
  have hX : x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 := by omega
  have hS : s=0 ∨ s=1 := by omega
  have hU : u=0 ∨ u=1 := by omega
  subst g
  rcases hX with rfl | rfl | rfl | rfl | rfl <;>
    rcases hS with rfl | rfl <;> rcases hU with rfl | rfl <;>
    simp_all

private theorem padded_zero_nine_source
    (H Y : List Nat) (j t last : Nat) (hLast : last≠9)
    (hMap : paddedScan (9::H) 0 j 0 t=Y++[last]) :
    ∃ W, Y=9::W := by
  cases Y with
  | nil =>
    have hh := congrArg (fun A : List Nat => A.headD 0) hMap
    have hCell : 9=last := by
      simpa only [padded_scan_cons,Nat.reduceAdd,Nat.reduceMod,
        List.nil_append,List.headD_cons] using hh
    exact False.elim (hLast hCell.symm)
  | cons y W =>
    have hh := congrArg (fun A : List Nat => A.headD 0) hMap
    have hCell : 9=y := by
      simpa only [padded_scan_cons,Nat.reduceAdd,Nat.reduceMod,
        List.cons_append,List.headD_cons] using hh
    subst y
    exact ⟨W,rfl⟩

private theorem aligned_nine_reverse_zero
    (U : List Nat) (h : Nat)
    (hReverse : exitCarry (9::U).reverse h=0) :
    N152CarrySeparation.NeutralRunInverse.aligned (9::U) 1 h=
      9::N152CarrySeparation.NeutralRunInverse.aligned U 1 h := by
  have hTail : exitCarry U.reverse h=0 := by
    have hq := hReverse
    simp only [List.reverse_cons,exit_append,exitCarry] at hq
    omega
  simpa only [hTail,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
    (N152CarrySeparation.NeutralRunInverse.aligned_cons 9 U 1 h)

theorem b537_positive_q11_residual_impossible
    (R C B E : List Nat)
    (hR : bounded R)
    (hH : bounded (N152CarrySeparation.NeutralRunInverse.aligned R 0 1))
    (hState : Terminal16State (R++[10,13]) 3)
    (hRr : exitCarry R.reverse 1=1)
    (hHr : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned R 0 1).reverse 0=1)
    (h12 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned R 0 1) 0 0 0 2=C++[4])
    (hCr : exitCarry C.reverse 0=0)
    (h14 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned C 1 0) 0 0 0 8=B++[16])
    (hBr : exitCarry B.reverse 1=0)
    (h16 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 0 1
      (5+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1) 4=E)
    (hEr : exitCarry E.reverse 1=0) : False := by
  cases R with
  | nil =>
    simp only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
      List.reverse_nil,List.zipWith_nil_left,exitCarry] at hHr
  | cons x R =>
    have hRTail : bounded R := fun a ha =>
      hR a (List.mem_cons.mpr (Or.inr ha))
    have hx : x<=13 := by
      have hb := (terminal16_head_bounds ((x::R)++[10,13]) 3 hState).2
      simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hb
    let s := exitCarry R.reverse 1
    let g := x%10+(x+s)%10
    let H := N152CarrySeparation.NeutralRunInverse.aligned R (x/10) 1
    have hs : s<=1 :=
      exit_bound R.reverse 1 (by decide)
        (fun a ha => hRTail a (List.mem_reverse.mp ha))
    have hForm :
        N152CarrySeparation.NeutralRunInverse.aligned (x::R) 0 1=g::H := by
      simpa only [Nat.add_zero,g,H,s] using
        (N152CarrySeparation.NeutralRunInverse.aligned_cons x R 0 1)
    have hBoundH : bounded H := by
      intro a ha
      apply hH a
      rw [hForm]
      exact List.mem_cons.mpr (Or.inr ha)
    have hu : exitCarry H.reverse 0<=1 :=
      exit_bound H.reverse 0 (by decide)
        (fun a ha => hBoundH a (List.mem_reverse.mp ha))
    have hSource : (x+s)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hRr
    have hImage : (g+exitCarry H.reverse 0)/10=1 := by
      simpa only [hForm,List.reverse_cons,exit_append,exitCarry] using hHr
    obtain ⟨_,_,hg,_⟩ := b537_positive_head_scalar
      x s g (exitCarry H.reverse 0) hx hs hu hSource rfl hImage
    have hNine :
        N152CarrySeparation.NeutralRunInverse.aligned (x::R) 0 1=9::H := by
      simpa only [hg] using hForm
    rw [hNine] at h12
    obtain ⟨Ctail,hC⟩ := padded_zero_nine_source H C 0 2 4 (by decide) h12
    subst C
    have hCImage := aligned_nine_reverse_zero Ctail 0 hCr
    rw [hCImage] at h14
    obtain ⟨Btail,hB⟩ := padded_zero_nine_source
      (N152CarrySeparation.NeutralRunInverse.aligned Ctail 1 0)
      B 0 8 16 (by decide) h14
    subst B
    have hBImage := aligned_nine_reverse_zero Btail 1 hBr
    simp only [hBImage] at h16
    cases E with
    | nil =>
      simp only [List.reverse_nil,exitCarry] at hEr
    | cons e Etail =>
      have hh := congrArg (fun A : List Nat => A.headD 0) h16
      have hCell :
          9+(5+exitCarry
            (9::N152CarrySeparation.NeutralRunInverse.aligned Btail 1 1).reverse 1)=e := by
        simpa only [padded_scan_cons,Nat.reduceAdd,Nat.reduceMod,
          List.headD_cons] using hh
      have hq : (e+exitCarry Etail.reverse 1)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hEr
      omega

theorem b537_q11_one_terminal_tail
    (R : List Nat)
    (hState : Terminal16State ((b537Q11OnePrefix++R)++[10,13]) 6) :
    Terminal16State (R++[10,13]) 3 := by
  have h0 : Terminal16State (9::11::10::8::13::14::13::7::2::4::(R++[10,13])) 6 := by
    simpa only [b537Q11OnePrefix,List.append_assoc,List.cons_append,List.nil_append]
      using hState
  have h1 := terminal16_normal_step _ 6 9 h0 (by decide) (by decide)
  have h2 := terminal16_normal_step _ 3 11 h1 (by decide) (by decide)
  have h3 := terminal16_normal_step _ 8 10 h2 (by decide) (by decide)
  have h4 := terminal16_normal_step _ 2 8 h3 (by decide) (by decide)
  have h5 := terminal16_normal_step _ 6 13 h4 (by decide) (by decide)
  have h6 := terminal16_normal_step _ 7 14 h5 (by decide) (by decide)
  have h7 := terminal16_normal_step _ 7 13 h6 (by decide) (by decide)
  have h8 := terminal16_normal_step _ 6 7 h7 (by decide) (by decide)
  have h9 := terminal16_normal_step _ 1 2 h8 (by decide) (by decide)
  exact terminal16_normal_step _ 1 4 h9 (by decide) (by decide)

theorem b537_fixed_original_row_data :
    N152CarrySeparation.NeutralRunInverse.aligned b537Q11OnePrefix 1 1=
      b537Q11OneImage ∧
    exitCarry b537Q11OnePrefix 1=0 ∧
    N152CarrySeparation.NeutralRunInverse.aligned b537Q13FirstPrefix 0 0=
      b537Q13FirstImage ∧
    exitCarry b537Q13FirstPrefix 0=1 ∧
    phaseElevenRowInlet b537Q11OneRow=0 ∧
    phaseElevenRowPad b537Q11OneRow=0 ∧
    phaseThirteenRowInlet b537Q13FirstRow=0 ∧
    phaseThirteenRowPad b537Q13FirstRow=0 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem b537_one_phase12_prefix
    (H : List Nat) (hHr : exitCarry H.reverse 0=1) :
    (paddedScan (b537Q11OneImage++H) 0 0
      (2+exitCarry (b537Q11OneImage++H).reverse 0) 2).take 10=
      b537Q13FirstPrefix := by
  simp only [b537Q11OneImage,b537Q13FirstPrefix,List.cons_append,List.nil_append,
    padded_scan_cons,List.reverse_cons,List.reverse_append,List.reverse_nil,
    List.singleton_append,exit_append,exitCarry,hHr,
    Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.reduceMod,
    List.take_succ_cons,List.take_zero]

theorem b537_one_phase14_prefix
    (H : List Nat) (hHr : exitCarry H.reverse 0<=1) :
    (paddedScan (b537Q13FirstImage++H) 0 0
      (7+exitCarry (b537Q13FirstImage++H).reverse 0) 8).take 10=
      b537Phase15Ten (exitCarry H.reverse 0) := by
  have hBits : exitCarry H.reverse 0=0 ∨ exitCarry H.reverse 0=1 := by omega
  rcases hBits with hs | hs <;>
    simp only [b537Q13FirstImage,b537Phase15Ten,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.singleton_append,exit_append,exitCarry,hs,
      Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.reduceMod,
      List.take_succ_cons,List.take_zero]

theorem b537_phase16_residual
    (T E : List Nat) (hTr : exitCarry T.reverse 1=0)
    (hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (b537Prefix++T) 1 1))
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (b537Prefix++T) 1 1) 0 1
      (3+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (b537Prefix++T) 1 1).reverse 1) 4=E) :
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 1
      (5+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) 4=E.drop 9 := by
  let H := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
  have hForward : exitCarry b537Prefix 1=1 := by rfl
  have hFixed :
      N152CarrySeparation.NeutralRunInverse.aligned b537Prefix 1 0=b537DImage := by
    rfl
  have hSplit :
      N152CarrySeparation.NeutralRunInverse.aligned (b537Prefix++T) 1 1=b537DImage++H := by
    rw [aligned_append,hTr,hForward,hFixed]
  have hBoundH : bounded H := by
    intro x hx
    apply hImage x
    rw [hSplit]
    exact List.mem_append.mpr (Or.inr hx)
  have hReverseH : exitCarry H.reverse 1<=1 :=
    exit_bound H.reverse 1 (by decide)
      (fun x hx => hBoundH x (List.mem_reverse.mp hx))
  have hForwardImage : exitCarry b537DImage 0=0 := by rfl
  have hPad (p : Nat) :
      prefixSeamPad b537DImage (exitCarry H.reverse 1) p=5+exitCarry H.reverse 1 := by
    have hBits : exitCarry H.reverse 1=0 ∨ exitCarry H.reverse 1=1 := by omega
    rcases hBits with hs | hs <;> rw [hs] <;> rfl
  simp only [hSplit] at hMap
  have hDrop := padded_scan_append_drop b537DImage H 0 1
    (3+exitCarry (b537DImage++H).reverse 1) 4
  have hLength : b537DImage.length=9 := by rfl
  rw [hLength,hForwardImage,hPad,hMap] at hDrop
  exact hDrop.symm

#print axioms b537_positive_head_scalar
#print axioms padded_zero_nine_source
#print axioms aligned_nine_reverse_zero
#print axioms b537_positive_q11_residual_impossible
#print axioms b537_q11_one_terminal_tail
#print axioms b537_fixed_original_row_data
#print axioms b537_one_phase12_prefix
#print axioms b537_one_phase14_prefix
#print axioms b537_phase16_residual
end B537Q11PositiveResidualSources
end UniformCapLeftTailDynamics
