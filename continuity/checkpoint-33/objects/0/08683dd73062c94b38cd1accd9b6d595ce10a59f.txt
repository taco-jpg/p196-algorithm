import Lean
import P196.Actual196TenThreeFourZeroFifthRestriction
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction
import P196.Actual196C2BOneJZeroFirstGrowingNinePort

/-!
The SAME actual first P row [10,3,4,0,5,11+v] has a genuine growing
predecessor. Its complete six-column source frame keeps every independent
reverse port. In particular neither z=1 nor s=0 is asserted here.

The two macros reference exact accepted private declarations. They do not
copy or reprove the accepted nongrowing obstruction or folded utilities.
-/
namespace Actual196TenThreeFourZeroHighSixthGrowingHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "firstPBoundAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TenThreeFourZeroFifthRestriction
    (`Actual196TenThreeFourZeroFifthRestriction ++ n.getId)))

macro "firstPColumnAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196C2BOneJZeroFirstGrowingNinePort
    (`Actual196C2BOneJZeroFirstGrowingNinePort ++ n.getId)))

structure FirstPHighSixthFrame (K v : Nat) (q : Nat → Nat) : Prop where
  ports : ∃ z n s m,
    z<2 ∧ n<2 ∧ s<2 ∧ m<2 ∧ z≤n ∧
    wordPrefix q 6=[9,13,9*z,9*z,5+9*n,6+v+9*s] ∧
    DecimalDigits.carry q 1=0 ∧
    DecimalDigits.carry q 2=1 ∧
    DecimalDigits.carry q 3=z ∧
    DecimalDigits.carry q 4=z ∧
    DecimalDigits.carry q 5=n ∧
    DecimalDigits.carry q 6=s ∧
    DecimalDigits.carry q (K-1)=1 ∧
    DecimalDigits.carry q (K-2)=z ∧
    DecimalDigits.carry q (K-3)=z ∧
    DecimalDigits.carry q (K-4)=n ∧
    DecimalDigits.carry q (K-5)=s ∧
    DecimalDigits.carry q (K-6)=m ∧
    SevenColumn.carry (q 5) m=s

theorem ten_three_four_zero_high_sixth_growing_frame
    (K v : Nat) (q : Nat → Nat)
    (hK : 6≤K) (hv : v<2) (ha : Admissible K q)
    (hg : DecimalDigits.carry q K=1)
    (hp : wordPrefix (nextColumns q K) 6=[10,3,4,0,5,11+v]) :
    FirstPHighSixthFrame K v q := by
  have frame := growing_prefix_frame 10 [3,4,0,5,11+v] q K ha
    (by change 6≤K; exact hK) hg hp
  have hq0 : q 0=9 := frame.1
  have hy1 : nextColumns q K 1=3 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hy2 : nextColumns q K 2=4 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have hy3 : nextColumns q K 3=0 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have hy4 : nextColumns q K 4=5 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hy5 : nextColumns q K 5=11+v :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hp
  have hl1 : DecimalDigits.carry q 1=0 := by
    change SevenColumn.carry (q 0) 0=0
    rw [hq0]
    rfl
  let z := DecimalDigits.carry q (K-2)
  let w := DecimalDigits.carry q (K-3)
  let n := DecimalDigits.carry q (K-4)
  let s := DecimalDigits.carry q (K-5)
  let m := DecimalDigits.carry q (K-6)
  have hbit (i : Nat) (hi : i≤K) : DecimalDigits.carry q i<2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 i hi
    omega
  have hz : z<2 := hbit (K-2) (Nat.sub_le K 2)
  have hw : w<2 := hbit (K-3) (Nat.sub_le K 3)
  have hn : n<2 := hbit (K-4) (Nat.sub_le K 4)
  have hs : s<2 := hbit (K-5) (Nat.sub_le K 5)
  have hm : m<2 := hbit (K-6) (Nat.sub_le K 6)
  have hr0 := (firstPColumnAccepted% reverse_frame) q K 0 ha (by omega)
  simp only [Nat.zero_add,Nat.sub_zero,hq0,hg] at hr0
  have hback1 : DecimalDigits.carry q (K-1)=1 := by
    have hb := hbit (K-1) (Nat.sub_le K 1)
    simp only [SevenColumn.carry] at hr0
    omega
  have hr1 := (firstPColumnAccepted% reverse_frame) q K 1 ha (by omega)
  change SevenColumn.carry (q 1) z=DecimalDigits.carry q (K-1) at hr1
  rw [hback1] at hr1
  have hem1 := (firstPColumnAccepted% growing_emission) q K 1 ha
    (by omega) (by decide) hg
  simp only [Nat.reduceSub,hy1,hl1,hq0,hback1] at hem1
  have hq1 : q 1=13 := by
    have hqbound := ha.2.2.1 1 (by omega)
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod] at hr1 hem1
    omega
  have hl2 : DecimalDigits.carry q 2=1 := by
    change SevenColumn.carry (q 1) (DecimalDigits.carry q 1)=1
    rw [hq1,hl1]
    rfl
  have hr2 := (firstPColumnAccepted% reverse_frame) q K 2 ha (by omega)
  change SevenColumn.carry (q 2) w=z at hr2
  have hem2 := (firstPColumnAccepted% growing_emission) q K 2 ha
    (by omega) (by decide) hg
  simp only [Nat.reduceSub,hy2,hl2,hq1] at hem2
  have hr1' : SevenColumn.carry (4+9*1) z=1 := by
    simpa only [hq1] using hr1
  obtain ⟨hq2,hcarry3,_hz1⟩ := growing_equal_balance
    4 1 (q 2) z w (by decide)
    (by have h := ha.2.2.1 2 (by omega); omega)
    hz hw hr1' hem2 hr2
  have hl3 : DecimalDigits.carry q 3=z := by
    change SevenColumn.carry (q 2) (DecimalDigits.carry q 2)=z
    rw [hl2]
    exact hcarry3
  have hr3 := (firstPColumnAccepted% reverse_frame) q K 3 ha (by omega)
  change SevenColumn.carry (q 3) n=w at hr3
  have hem3 := (firstPColumnAccepted% growing_emission) q K 3 ha
    (by omega) (by decide) hg
  simp only [Nat.reduceSub,hy3,hl3,hq2] at hem3
  have hr2' : SevenColumn.carry (0+9*z) w=z := by
    simpa only [Nat.zero_add,hq2] using hr2
  have hem3' : 0=lowDigit (q 3) z+lowDigit (0+9*z) w := by
    simpa only [Nat.zero_add] using hem3
  obtain ⟨hq3,hcarry4,hwz⟩ := growing_equal_balance
    0 z (q 3) w n hz
    (by have h := ha.2.2.1 3 (by omega); omega)
    hw hn hr2' hem3' hr3
  have hzw : z≤w := by
    simp only [SevenColumn.carry,Nat.zero_add] at hr2'
    omega
  have hwEq : w=z := by omega
  rw [hwEq] at hq3 hcarry4 hr3
  have hl4 : DecimalDigits.carry q 4=z := by
    change SevenColumn.carry (q 3) (DecimalDigits.carry q 3)=z
    rw [hl3]
    exact hcarry4
  have hr4 := (firstPColumnAccepted% reverse_frame) q K 4 ha (by omega)
  change SevenColumn.carry (q 4) s=n at hr4
  have hem4 := (firstPColumnAccepted% growing_emission) q K 4 ha
    (by omega) (by decide) hg
  simp only [Nat.reduceSub,hy4,hl4,hq3] at hem4
  have hr3' : SevenColumn.carry (0+9*z) n=z := by
    simpa only [Nat.zero_add,hq3] using hr3
  have hem4' : 0+5=lowDigit (q 4) z+lowDigit (0+9*z) n := by
    simpa only [Nat.zero_add] using hem4
  obtain ⟨hq4,hcarry5⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      0 5 z (q 4) n s (by decide) (by decide) hz
      (by have h := ha.2.2.1 4 (by omega); omega)
      hn hs hr3' hem4' hr4
  have hzn : z≤n := by
    simp only [SevenColumn.carry,Nat.zero_add] at hr3'
    omega
  have hl5 : DecimalDigits.carry q 5=n := by
    change SevenColumn.carry (q 4) (DecimalDigits.carry q 4)=n
    rw [hl4]
    exact hcarry5
  have hr5 := (firstPColumnAccepted% reverse_frame) q K 5 ha (by omega)
  change SevenColumn.carry (q 5) m=s at hr5
  have hem5 := (firstPColumnAccepted% growing_emission) q K 5 ha
    (by omega) (by decide) hg
  simp only [Nat.reduceSub,hy5,hl5,hq4] at hem5
  have hr4' : SevenColumn.carry (5+9*n) s=n := by
    simpa only [hq4] using hr4
  have hsum : 5+(6+v)=11+v := by omega
  have hem5' : 5+(6+v)=lowDigit (q 5) n+lowDigit (5+9*n) s := by
    rw [hsum]
    exact hem5
  obtain ⟨hq5,hcarry6⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      5 (6+v) n (q 5) s m (by omega) (by omega) hn
      (by have h := ha.2.2.1 5 (by omega); omega)
      hs hm hr4' hem5' hr5
  have hl6 : DecimalDigits.carry q 6=s := by
    change SevenColumn.carry (q 5) (DecimalDigits.carry q 5)=s
    rw [hl5]
    exact hcarry6
  have hprefix : wordPrefix q 6=[9,13,9*z,9*z,5+9*n,6+v+9*s] := by
    change [q 0,q 1,q 2,q 3,q 4,q 5]=_
    rw [hq0,hq1,hq2,hq3,hq4,hq5]
  have hback3 : DecimalDigits.carry q (K-3)=z := hwEq
  refine ⟨?_⟩
  exact ⟨z,n,s,m,hz,hn,hs,hm,hzn,hprefix,hl1,hl2,hl3,hl4,hl5,hl6,
    hback1,rfl,hback3,rfl,rfl,rfl,hr5⟩

def FirstPHighSixthGrowingHistory
    (t L v : Nat) (d : Nat → Nat) : Prop :=
  ∃ a K,
    Canonical (orbit 196 (t-1)) a K ∧ 6≤K ∧ t-1<t ∧ K+1=L ∧
    nextWidth (columnSum a K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum a K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum a K) K=1 ∧
    FirstPHighSixthFrame K v (columnSum a K)

theorem actual_ten_three_four_zero_high_sixth_growing_history
    (t L v : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,3,4,0,5,11+v]) :
    FirstPHighSixthGrowingHistory t L v d := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive t L d (by omega) hd
  obtain ⟨a,K,haactual,hwidth,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum a K
  have ha : Admissible K q := canonical_admissible _ _ _ haactual
  change nextWidth q K=L at hwidth
  change ∀ i, i<L → nextColumns q K i=columnSum d L i at hcols
  have hmax : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 6≤K := by omega
  have hip : wordPrefix (nextColumns q K) 6=[10,3,4,0,5,11+v] := by
    calc
      wordPrefix (nextColumns q K) 6=wordPrefix (columnSum d L) 6 := by
        change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
          nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=
          [columnSum d L 0,columnSum d L 1,columnSum d L 2,
            columnSum d L 3,columnSum d L 4,columnSum d L 5]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
          hcols 3 (by omega),hcols 4 (by omega),hcols 5 (by omega)]
      _ = [10,3,4,0,5,11+v] := hp
  have hg : DecimalDigits.carry q K=1 := by
    by_cases hzero : DecimalDigits.carry q K=0
    · have hip4 := congrArg (fun xs : List Nat => xs.take 4) hip
      change wordPrefix (nextColumns q K) 4=[10,3,4,0] at hip4
      have hrel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix q K 4 [10,3,4,0]
        ha (by omega) hzero hip4
      exact False.elim
        ((firstPBoundAccepted% nongrowing_ten_three_four_zero_false) _ hrel)
    · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      omega
  have hKL : K+1=L := by simpa [nextWidth,hg] using hwidth
  have hframe := ten_three_four_zero_high_sixth_growing_frame K v q hK hv ha hg hip
  exact ⟨a,K,haactual,hK,by omega,hKL,hwidth,hcols,hg,hframe⟩

#print axioms ten_three_four_zero_high_sixth_growing_frame
#print axioms actual_ten_three_four_zero_high_sixth_growing_history

end Actual196TenThreeFourZeroHighSixthGrowingHistory
