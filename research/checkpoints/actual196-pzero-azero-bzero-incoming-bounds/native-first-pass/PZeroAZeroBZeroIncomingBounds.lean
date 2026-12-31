import P196.Actual196TwoFourteenPZeroEndpointNext
import P196.Actual196FiveFamilyFinalFBalances
import P196.Agent104P620Witness.ActualPrefix

/-! SOURCE_ONLY_UNCOMPILED. Same-map incoming fifth bounds for b=0.
The fourth interval9..17 is explicit: the unrestricted upper/lower
statement fails for fourth7/18 in the retained local data. -/
namespace P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroIncomingBounds
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FiveFamilyFinalF Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenOuterDescent Actual196TwoFourteenPZeroPrehistory
open Actual196TwoFourteenPZeroAZero Actual196TwoFourteenPZeroAZeroGrowing
open Actual196TwoFourteenPZeroEndpointNext
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 24000000

private theorem extend_four
    (q : Nat → Nat) (a b c u : Nat)
    (word : wordPrefix q 4=[a,b,c,u]) :
    wordPrefix q 5=[a,b,c,u,q 4] := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) word
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) word
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) word
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) word
  change q 0=a at h0
  change q 1=b at h1
  change q 2=c at h2
  change q 3=u at h3
  change [q 0,q 1,q 2,q 3,q 4]=[a,b,c,u,q 4]
  rw [h0,h1,h2,h3]

private def IncomingRangeTest (u W X a b : Nat) : Prop :=
  let g := forwardPrefix [5,9,4+4*u,W,X] a
  let d := forwardPrefix g b
  g.take 3=[10,18,8+9*u] ∧ d.take 3=[1,10,17] ∧
    9≤d.getD 3 0 ∧ d.getD 3 0≤17

private theorem incoming_fifth_bounds :
    ∀ (u : Fin 2) (W X : Fin 19) (a b : Fin 2),
      IncomingRangeTest u.val W.val X.val a.val b.val →
      let d := forwardPrefix
        (forwardPrefix [5,9,4+4*u.val,W.val,X.val] a.val) b.val
      d.getD 3 0≤d.getD 4 0+9 ∧ d.getD 4 0≤d.getD 3 0+2 := by
  unfold IncomingRangeTest
  decide

theorem actual_one_ten_seventeen_fifth_bounds
    (t L U : Nat) (d : Nat → Nat) (hL : 5≤L) (hU : 9≤U) (hU17 : U≤17)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[1,10,17,U]) :
    U≤columnSum d L 4+9 ∧ columnSum d L 4≤U+2 := by
  have wide : 6≤L := by
    by_cases enough : 6≤L
    · exact enough
    · have eq : L=5 := by omega
      have third := congrArg (fun s : List Nat => s.getD 2 0) word
      change columnSum d L 2=17 at third
      rw [eq] at third
      have center := odd_center_input d 2
      change columnSum d 5 2=2*d 2 at center
      omega
  obtain ⟨e,K,eCan,eJoin,_eWide,_eWidth,eMap,_eMode,u,x,uBit,_zeroLe,eWord,_tail⟩ :=
    actual_one_ten_high_growing_previous t L 0 U d hL (by decide) can word
  have eWord' : wordPrefix (columnSum e K) 4=[10,18,8+9*u,x] := by
    simpa only [Nat.add_zero] using eWord
  obtain ⟨f,H,W,n,step,WBound,_nBit,_carry,_emission⟩ :=
    actual_ten_eighteen_azero_predecessor (t-1) K 0 u x e (by omega)
      (by decide) uBit (by omega) eCan eWord
  obtain ⟨fCan,fJoin,_fWidth,fMap,_fMode,_outWord,fWord,_fNo⟩ := step
  have fWord' : wordPrefix (columnSum f H) 4=[5,9,4+4*u,W] := by
    simpa only [Nat.add_zero] using fWord
  have eAd := canonical_admissible _ _ _ eCan
  have fAd := canonical_admissible _ _ _ fCan
  have eForward := (actual_forwardPrefix (columnSum e K) K 5 eAd (by omega)).trans
    (image_five (columnSum e K) K L d (by omega) eMap)
  have fForward := (actual_forwardPrefix (columnSum f H) H 5 fAd (by omega)).trans
    (image_five (columnSum f H) H K e (by omega) fMap)
  have eBit : DecimalDigits.carry (columnSum e K) (K-5)<2 := by
    have bound := DecimalDigits.carry_bounded (columnSum e K) K eAd.2.2.1
      (K-5) (by omega)
    omega
  have fBit : DecimalDigits.carry (columnSum f H) (H-5)<2 := by
    have bound := DecimalDigits.carry_bounded (columnSum f H) H fAd.2.2.1
      (H-5) (by omega)
    omega
  have fifthBound : columnSum f H 4<19 := by
    have bound := fAd.2.2.1 4 (by omega)
    omega
  have value := congrArg (fun s : List Nat => s.getD 3 0) word
  change columnSum d L 3=U at value
  have test : IncomingRangeTest u W (columnSum f H 4)
      (DecimalDigits.carry (columnSum f H) (H-5))
      (DecimalDigits.carry (columnSum e K) (K-5)) := by
    unfold IncomingRangeTest
    dsimp only
    rw [← extend_four (columnSum f H) 5 9 (4+4*u) W fWord',fForward,eForward]
    have eThree := congrArg (List.take 3) eWord'
    have dThree := congrArg (List.take 3) word
    change wordPrefix (columnSum e K) 3=[10,18,8+9*u] at eThree
    change wordPrefix (columnSum d L) 3=[1,10,17] at dThree
    change wordPrefix (columnSum e K) 3=[10,18,8+9*u] ∧
      wordPrefix (columnSum d L) 3=[1,10,17] ∧
      9≤columnSum d L 3 ∧ columnSum d L 3≤17
    exact ⟨eThree,dThree,by omega,by omega⟩
  have bounds := incoming_fifth_bounds ⟨u,uBit⟩ ⟨W,WBound⟩
    ⟨columnSum f H 4,fifthBound⟩
    ⟨DecimalDigits.carry (columnSum f H) (H-5),fBit⟩
    ⟨DecimalDigits.carry (columnSum e K) (K-5),eBit⟩ test
  dsimp only at bounds
  rw [← extend_four (columnSum f H) 5 9 (4+4*u) W fWord',fForward,eForward] at bounds
  change columnSum d L 3≤columnSum d L 4+9 ∧
    columnSum d L 4≤columnSum d L 3+2 at bounds
  simpa only [value] using bounds

#print axioms actual_one_ten_seventeen_fifth_bounds
end P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroIncomingBounds
