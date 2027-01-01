import Lean.PrivateName
import P196.Actual196BSecondNongrowingRootOneLowFifthContinuation
import P196.Actual196FourteenSourceNineReturnSlice05
import P196.Actual196TwoFourteenOuterDescent
import P196.Actual196NongrowthAdjacency.FiveSevenSevenSixthGrowingBounds
import P196.Actual196NongrowthAdjacency.FiveEighteenElevenSeventeenExclusion

/-! SOURCE_ONLY_UNCOMPILED. Extend the accepted original two-mode theorem on its SAME growing and following nongrowing witnesses. No old mode proof is repeated. -/
namespace P196.Actual196NongrowthAdjacency.TwoTenSeventeenElevenTenGrowingHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneLowFifthContinuation
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.FiveEighteenElevenSeventeenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "twoTenPrior[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NineFourteenTenThreeReturnFrontier
  let declaration := supplier ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩

macro "twoTenGap[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.ZeroGapASecondActual
  let declaration := `Direct196Overflow.ZeroGapASecondActual ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩

private theorem fifth_source_ports
    (q : Nat → Nat) (K a b c : Nat)
    (abit : a≤1) (bbit : b≤1) (cbit : c≤1)
    (coupled : b=0 → a=0 ∧ c=0)
    (ad : Admissible K q) (room : 5≤K)
    (mode : DecimalDigits.carry q K=1)
    (image : wordPrefix (nextColumns q K) 5=[2,10,17,11,10])
    (source : wordPrefix q 4=[11,8+9*a,9+9*b,2+9*c]) :
    ∃ r, r≤1 ∧ wordPrefix q 5=[11,8+9*a,9+9*b,2+9*c,8+9*r] ∧
      wordPrefix (DecimalDigits.carry q) 6=[0,1,a,b,c,r] ∧
      wordPrefix (fun i => DecimalDigits.carry q (K-i)) 5=[1,a,b,c,r] := by
  have q0 : q 0=11 := congrArg (fun xs : List Nat => xs.getD 0 0) source
  have q1 : q 1=8+9*a := congrArg (fun xs : List Nat => xs.getD 1 0) source
  have q2 : q 2=9+9*b := congrArg (fun xs : List Nat => xs.getD 2 0) source
  have q3 : q 3=2+9*c := congrArg (fun xs : List Nat => xs.getD 3 0) source
  have low1 : DecimalDigits.carry q 1=1 := by
    change (q 0+0)/10=1
    rw [q0]
  have low2 : DecimalDigits.carry q 2=a := by
    change (q 1+DecimalDigits.carry q 1)/10=a
    rw [q1,low1]
    omega
  have low3 : DecimalDigits.carry q 3=b := by
    change (q 2+DecimalDigits.carry q 2)/10=b
    rw [q2,low2]
    rcases (show b=0 ∨ b=1 by omega) with zero | one
    · have aZero := (coupled zero).1
      rw [zero,aZero]
    · omega
  have low4 : DecimalDigits.carry q 4=c := by
    change (q 3+DecimalDigits.carry q 3)/10=c
    rw [q3,low3]
    omega
  have y1 : nextColumns q K 1=10 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) image
  have y2 : nextColumns q K 2=17 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) image
  have y3 : nextColumns q K 3=11 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) image
  have y4 : nextColumns q K 4=10 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) image
  have hb1 := DecimalDigits.carry_bounded q K ad.2.2.1 (K-1) (by omega)
  have hb2 := DecimalDigits.carry_bounded q K ad.2.2.1 (K-2) (by omega)
  have hb3 := DecimalDigits.carry_bounded q K ad.2.2.1 (K-3) (by omega)
  have emission1 := twoTenPrior[growing_emission] q K 1 ad (by decide) (by omega) mode
  rw [y1,q1,q0,low1] at emission1
  have high1 : DecimalDigits.carry q (K-1)=a := by
    rcases (show a=0 ∨ a=1 by omega) with zero | one
    · rw [zero] at emission1
      omega
    · rw [one] at emission1
      omega
  have emission2 := twoTenPrior[growing_emission] q K 2 ad (by decide) (by omega) mode
  rw [y2,q2,q1,low2] at emission2
  have high2 : DecimalDigits.carry q (K-2)=b := by
    rcases (show b=0 ∨ b=1 by omega) with zero | one
    · have aZero := (coupled zero).1
      rw [zero,aZero] at emission2
      omega
    · rw [one] at emission2
      rcases (show a=0 ∨ a=1 by omega) with aZero | aOne
      · rw [aZero] at emission2
        omega
      · rw [aOne] at emission2
        omega
  have emission3 := twoTenPrior[growing_emission] q K 3 ad (by decide) (by omega) mode
  rw [y3,q3,q2,low3] at emission3
  have high3 : DecimalDigits.carry q (K-3)=c := by
    rcases (show b=0 ∨ b=1 by omega) with zero | one
    · have cZero := (coupled zero).2
      rw [zero,cZero] at emission3
      omega
    · rw [one] at emission3
      rcases (show c=0 ∨ c=1 by omega) with cZero | cOne
      · rw [cZero] at emission3
        omega
      · rw [cOne] at emission3
        omega
  let r := DecimalDigits.carry q (K-4)
  have rbit : r≤1 := DecimalDigits.carry_bounded q K ad.2.2.1 (K-4) (by omega)
  have index : K-4+1=K-3 := by omega
  obtain ⟨q4,low5⟩ := growing_actual_interior_balance q K 4 2 8 c
    ad (by decide) (by omega) mode (by decide) (by decide) (by omega)
    q3 low4 (by simpa only [index] using high3) y4
  refine ⟨r,rbit,?_,?_,?_⟩
  · change [q 0,q 1,q 2,q 3,q 4]=[11,8+9*a,9+9*b,2+9*c,8+9*r]
    rw [q0,q1,q2,q3,q4]
  · change [DecimalDigits.carry q 0,DecimalDigits.carry q 1,
      DecimalDigits.carry q 2,DecimalDigits.carry q 3,
      DecimalDigits.carry q 4,DecimalDigits.carry q 5]=[0,1,a,b,c,r]
    rw [low1,low2,low3,low4,low5]
    rfl
  · change [DecimalDigits.carry q K,DecimalDigits.carry q (K-1),
      DecimalDigits.carry q (K-2),DecimalDigits.carry q (K-3),
      DecimalDigits.carry q (K-4)]=[1,a,b,c,r]
    rw [mode,high1,high2,high3]

def GrowingFifthHistory (t W : Nat) (d : Nat → Nat) : Prop :=
  ∃ g K h N a b c r,
    PreviousColumnRow t W d g K 1 ∧
    PreviousColumnRow (t-1) K g h N 0 ∧
    a≤1 ∧ b≤1 ∧ c≤1 ∧ r≤1 ∧
    (b=0 → a=0 ∧ c=0) ∧ a=0 ∧
    wordPrefix (columnSum g K) 5=[11,8+9*a,9+9*b,2+9*c,8+9*r] ∧
    wordPrefix (DecimalDigits.carry (columnSum g K)) 6=[0,1,a,b,c,r] ∧
    wordPrefix (fun i => DecimalDigits.carry (columnSum g K) (K-i)) 5=[1,a,b,c,r] ∧
    OverflowTail [10,17,11,10] (segment (columnSum g K) 1 4) 11 1 1 ∧
    K+1=W ∧ 5≤K

theorem actual_two_ten_seventeen_eleven_ten_history
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[2,10,17,11,10]) :
    GrowingFifthHistory t W d := by
  have first : columnSum d W 0=2 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) word
  have fifth : columnSum d W 4=10 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) word
  have wide : 6≤W := by
    apply Nat.le_of_not_lt
    intro small
    have mirror := DecimalDigits.columnSum_symmetric d W 0 (by omega)
    rw [show W-1-0=4 by omega,first,fifth] at mirror
    omega
  have clockBound := twoTenPrior[canonical_clock_width_upper] t W d can
  have word4 := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (columnSum d W) 4=[2,10,17,11] at word4
  obtain ⟨g,K,cg,widthG,columnsG,modeG,shape,h,N,ch,widthH,columnsH,modeH⟩ :=
    actual_two_ten_seventeen_eleven_two_modes t W d (by omega) room can word4
  obtain ⟨a,b,c,abit,bbit,cbit,coupled,source4⟩ := shape
  let q := columnSum g K
  have ad : Admissible K q := canonical_admissible _ _ _ cg
  have oneMore : K+1=W := by simpa [nextWidth,modeG] using widthG
  have roomK : 5≤K := by omega
  have image5 : wordPrefix (nextColumns q K) 5=[2,10,17,11,10] :=
    (twoTenGap[prefix_congr] (nextColumns q K) (columnSum d W) W 5
      room columnsG).trans word
  obtain ⟨r,rbit,source5,lower,upper⟩ :=
    fifth_source_ports q K a b c abit bbit cbit coupled ad roomK modeG image5 source4
  have aZero : a=0 := by
    by_cases zero : a=0
    · exact zero
    · have one : a=1 := by omega
      have firstTwo := congrArg (fun xs : List Nat => xs.take 2) source5
      change wordPrefix (columnSum g K) 2=[11,8+9*a] at firstTwo
      rw [one] at firstTwo
      exact False.elim (actual_eleven_seventeen_impossible
        (t-1) K g (by omega) cg firstTwo)
  have oldG : PreviousColumnRow t W d g K 1 :=
    ⟨cg,widthG,columnsG,modeG⟩
  have oldH : PreviousColumnRow (t-1) K g h N 0 := by
    refine ⟨?_,widthH,columnsH,modeH⟩
    simpa only [Nat.sub_sub] using ch
  have frame := growing_prefix_frame 2 [10,17,11,10] q K ad
    (by change 5≤K; exact roomK) modeG image5
  have tail : OverflowTail [10,17,11,10] (segment q 1 4) 11 1 1 := frame.2
  exact ⟨g,K,h,N,a,b,c,r,oldG,oldH,abit,bbit,cbit,rbit,coupled,aZero,
    source5,lower,upper,tail,oneMore,roomK⟩

#print axioms actual_two_ten_seventeen_eleven_ten_history
end P196.Actual196NongrowthAdjacency.TwoTenSeventeenElevenTenGrowingHistory
