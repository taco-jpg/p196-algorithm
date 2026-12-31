import P196.Actual196TwoFourteenOuterMiddleRows
import P196.Actual196FiveFamilyFinalFBalances

/-! SOURCE_ONLY_UNCOMPILED. The SAME actual [5,7,9,13] fifth family is
growing. Fifths 11/12 retain both physical upper-fourth bits; fifth 16
forces the neutral-nine source and excludes its widths 8 and 9.
Accepted three-column exclusions and growing balances are reused directly. -/
namespace P196.Actual196NongrowthAdjacency.FiveSevenNineThirteenGrowingHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
open Actual196TwoFourteenOuterAncestry
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def CurrentFifth (u v : Nat) : Nat := 10+(3+u+9*v)/2

def SourceFifth (u v m : Nat) : Nat := if v=0 then 5+u+9*m else 9

private theorem current_fifth_split
    (u v : Nat) (hu : u<2) (hv : v<2) :
    (v=0 → CurrentFifth u v=11+u) ∧
    (v=1 → CurrentFifth u v=16) := by
  have us : u=0 ∨ u=1 := by omega
  have vs : v=0 ∨ v=1 := by omega
  rcases us with rfl | rfl <;> rcases vs with rfl | rfl <;>
    unfold CurrentFifth <;> decide

private theorem sixteen_scalar
    (D r m n : Nat) (_hD : D<19) (hr : r<2) (hm : m<2) (hn : n<2)
    (back : SevenColumn.carry D n=m)
    (emit : 16=lowDigit D r+lowDigit (6+9*r) m) :
    D=9 ∧ r=0 ∧ m=1 ∧ n=1 := by
  have rZero : r=0 := by
    by_cases zero : r=0
    · exact zero
    have one : r=1 := by omega
    have emission := emit
    simp only [SevenColumn.lowDigit,one] at emission
    omega
  have emission : 16=D%10+(6+m)%10 := by
    simpa only [SevenColumn.lowDigit,rZero,Nat.mul_zero,Nat.add_zero] using emit
  have small : 6+m<10 := by omega
  rw [Nat.mod_eq_of_lt small] at emission
  have mOne : m=1 := by omega
  have reverse : (D+n)/10=m := back
  have dNine : D=9 := by omega
  have nOne : n=1 := by omega
  exact ⟨dNine,rZero,mOne,nOne⟩

private theorem growing_source
    (u v : Nat) (hu : u<2) (hv : v<2) (s : List Nat)
    (tail : OverflowTail [7,9,13,CurrentFifth u v] s 14 1 1) :
    ∃ p z r m, p<2 ∧ z<2 ∧ r<2 ∧ m<2 ∧
      s=[2+9*p,7+9*z,6+9*r,SourceFifth u v m] ∧
      (v=1 → r=0 ∧ m=1) := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail
  obtain ⟨q,hq,back0⟩ := tail0.outer_carry
  obtain ⟨eq0,low0⟩ := growing_source_balance 5 2 1 A p q
    (by decide) (by decide) (by decide) hA hp hq hy0 hv0 back0
  rw [low0,eq0] at tail0
  obtain ⟨B,z,_s2,hs1,hB,hz,hy1,hv1,tail1⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  obtain ⟨q1,hq1,back1⟩ := tail1.outer_carry
  obtain ⟨eq1,low1⟩ := growing_source_balance 2 7 p B z q1
    (by decide) (by decide) hp hB hz hq1 hy1 hv1 back1
  rw [low1,eq1] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  obtain ⟨q2,hq2,back2⟩ := tail2.outer_carry
  obtain ⟨eq2,low2⟩ := growing_source_balance 7 6 z C r q2
    (by decide) (by decide) hz hC hr hq2 hy2 hv2 back2
  rw [low2,eq2] at tail2
  obtain ⟨D,m,_s4,hs3,hD,hm,hy3,hv3,tail3⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail2
  obtain ⟨n,hn,back3⟩ := tail3.outer_carry
  have fifths := current_fifth_split u v hu hv
  by_cases zero : v=0
  · rw [fifths.1 zero] at hv3
    obtain ⟨eq3,_low3⟩ := growing_source_balance 6 (5+u) r D m n
      (by omega) (by omega) hr hD hm hn hy3 (by
        have sum : 6+(5+u)=11+u := by omega
        exact sum.trans hv3) back3
    have chosen : D=SourceFifth u v m := by
      simpa only [SourceFifth,zero,ite_true] using eq3
    cases tail3
    refine ⟨p,z,r,m,hp,hz,hr,hm,?_,?_⟩
    · rw [hs0,hs1,hs2,hs3,eq0,eq1,eq2,chosen]
    · intro one
      omega
  · have one : v=1 := by omega
    rw [fifths.2 one] at hv3
    obtain ⟨eq3,rZero,mOne,_nOne⟩ := sixteen_scalar D r m n hD hr hm hn back3 hv3
    have chosen : D=SourceFifth u v m := by
      simpa only [SourceFifth,zero,ite_false] using eq3
    cases tail3
    refine ⟨p,z,r,m,hp,hz,hr,hm,?_,?_⟩
    · rw [hs0,hs1,hs2,hs3,eq0,eq1,eq2,chosen]
    · intro _one
      exact ⟨rZero,mOne⟩

def GrowingPorts (q : Nat → Nat) (K p z r m n v : Nat) : Prop :=
  p<2 ∧ z<2 ∧ r<2 ∧ m<2 ∧ n<2 ∧
  m=DecimalDigits.carry q (K-4) ∧ n=DecimalDigits.carry q (K-5) ∧
  [DecimalDigits.carry q 0,DecimalDigits.carry q 1,DecimalDigits.carry q 2,
    DecimalDigits.carry q 3,DecimalDigits.carry q 4,DecimalDigits.carry q 5]=
    [0,1,p,z,r,if v=0 then m else 0] ∧
  [DecimalDigits.carry q K,DecimalDigits.carry q (K-1),
    DecimalDigits.carry q (K-2),DecimalDigits.carry q (K-3),
    DecimalDigits.carry q (K-4),DecimalDigits.carry q (K-5)]=
    [1,p,z,r,m,n]

private theorem physical_ports
    (q : Nat → Nat) (K u v p z r m : Nat) (room : 8≤K)
    (ad : Admissible K q) (hu : u<2) (hv : v<2)
    (hp : p<2) (hz : z<2) (hr : r<2) (hm : m<2)
    (top : DecimalDigits.carry q K=1)
    (word : wordPrefix q 5=[14,2+9*p,7+9*z,6+9*r,SourceFifth u v m])
    (selected : v=1 → r=0 ∧ m=1)
    (output : nextColumns q K 4=CurrentFifth u v) :
    ∃ n, GrowingPorts q K p z r m n v ∧
      (v=1 → r=0 ∧ m=1 ∧ n=1) := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) word
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) word
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) word
  have h4 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  change q 0=14 at h0
  change q 1=2+9*p at h1
  change q 2=7+9*z at h2
  change q 3=6+9*r at h3
  change q 4=SourceFifth u v m at h4
  have low0 : DecimalDigits.carry q 0=0 := rfl
  have low1 : DecimalDigits.carry q 1=1 := by
    change (q 0+DecimalDigits.carry q 0)/10=1
    rw [h0,low0]
  have low2 : DecimalDigits.carry q 2=p := by
    change (q 1+DecimalDigits.carry q 1)/10=p
    rw [h1,low1]
    omega
  have low3 : DecimalDigits.carry q 3=z := by
    change (q 2+DecimalDigits.carry q 2)/10=z
    rw [h2,low2]
    omega
  have low4 : DecimalDigits.carry q 4=r := by
    change (q 3+DecimalDigits.carry q 3)/10=r
    rw [h3,low3]
    omega
  let n := DecimalDigits.carry q (K-5)
  have hn : n<2 := by
    have bit := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
    exact Nat.lt_succ_of_le bit
  have hUpper : DecimalDigits.carry q (K-4)<2 := by
    have bit := DecimalDigits.carry_bounded q K ad.2.2.1 (K-4) (by omega)
    exact Nat.lt_succ_of_le bit
  have reverse4 := (folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
  rw [show K-1-4=K-5 by omega] at reverse4
  have back : SevenColumn.carry (q 4) n=DecimalDigits.carry q (K-4) :=
    reverse4.symm
  have high : DecimalDigits.carry q (K-4)=m ∧ (v=1 → n=1) := by
    by_cases zero : v=0
    · have value : q 4=5+u+9*m := by
        simpa only [SourceFifth,zero,ite_true] using h4
      have reverse := back
      change (q 4+n)/10=DecimalDigits.carry q (K-4) at reverse
      rw [value] at reverse
      refine ⟨by omega,?_⟩
      intro one
      omega
    · have one : v=1 := by omega
      have delayed := folded_delay_update q K 3 (by omega) ad.2.2.2.1
      rw [show K-1-3=K-4 by omega,h3] at delayed
      have emission := folded_emission_overflow q K 4 (by omega) top
      rw [output,low4,delayed,(current_fifth_split u v hu hv).2 one] at emission
      have emit : 16=lowDigit (q 4) r+
          lowDigit (6+9*r) (DecimalDigits.carry q (K-4)) := emission
      obtain ⟨_dNine,_rZero,upperOne,nOne⟩ :=
        sixteen_scalar (q 4) r (DecimalDigits.carry q (K-4)) n
          (Nat.lt_succ_of_le (ad.2.2.1 4 (by omega))) hr hUpper hn back emit
      have mOne := (selected one).2
      exact ⟨upperOne.trans mOne.symm,fun _ => nOne⟩
  have high4 := high.1
  have low5 : DecimalDigits.carry q 5=(if v=0 then m else 0) := by
    change (q 4+DecimalDigits.carry q 4)/10=(if v=0 then m else 0)
    rw [h4,low4]
    by_cases zero : v=0
    · simp only [SourceFifth,zero,ite_true]
      omega
    · have one : v=1 := by omega
      have rZero := (selected one).1
      simp only [SourceFifth,zero,ite_false,rZero]
  have reverse3 := (folded_carry_transition q K 3 (by omega) ad.2.2.2.1).2
  rw [show K-1-3=K-4 by omega,h3,high4] at reverse3
  have high3 : DecimalDigits.carry q (K-3)=r := by omega
  have reverse2 := (folded_carry_transition q K 2 (by omega) ad.2.2.2.1).2
  rw [show K-1-2=K-3 by omega,h2,high3] at reverse2
  have high2 : DecimalDigits.carry q (K-2)=z := by omega
  have reverse1 := (folded_carry_transition q K 1 (by omega) ad.2.2.2.1).2
  rw [show K-1-1=K-2 by omega,h1,high2] at reverse1
  have high1 : DecimalDigits.carry q (K-1)=p := by omega
  refine ⟨n,⟨hp,hz,hr,hm,hn,high4.symm,rfl,?_,?_⟩,?_⟩
  · rw [low0,low1,low2,low3,low4,low5]
  · rw [top,high1,high2,high3,high4]
  · intro one
    exact ⟨(selected one).1,(selected one).2,high.2 one⟩

private theorem current_width
    (t L u v : Nat) (d : Nat → Nat) (room : 5≤L) (hu : u<2) (hv : v<2)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[5,7,9,13,CurrentFifth u v]) :
    9≤L := by
  have ad := canonical_admissible _ _ _ can
  have first := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have third := congrArg (fun xs : List Nat => xs.getD 2 0) word
  have fourth := congrArg (fun xs : List Nat => xs.getD 3 0) word
  have fifth := congrArg (fun xs : List Nat => xs.getD 4 0) word
  change columnSum d L 0=5 at first
  change columnSum d L 2=9 at third
  change columnSum d L 3=13 at fourth
  change columnSum d L 4=CurrentFifth u v at fifth
  have choices : CurrentFifth u v=11 ∨ CurrentFifth u v=12 ∨ CurrentFifth u v=16 := by
    have us : u=0 ∨ u=1 := by omega
    have vs : v=0 ∨ v=1 := by omega
    rcases us with rfl | rfl <;> rcases vs with rfl | rfl <;>
      unfold CurrentFifth <;> decide
  by_cases enough : 9≤L
  · exact enough
  have widths : L=5 ∨ L=6 ∨ L=7 ∨ L=8 := by omega
  rcases widths with five | six | seven | eight
  · have reflected := ad.2.2.2.1 0 (by omega)
    rw [show L-1-0=4 by omega,first,fifth] at reflected
    omega
  · have reflected := ad.2.2.2.1 2 (by omega)
    rw [show L-1-2=3 by omega,third,fourth] at reflected
    omega
  · have even := ad.2.2.2.2 3 (by omega) (by omega)
    rw [fourth] at even
    omega
  · have reflected := ad.2.2.2.1 3 (by omega)
    rw [show L-1-3=4 by omega,fourth,fifth] at reflected
    omega

private theorem neutral_source_width
    (q : Nat → Nat) (K u v p z r m n : Nat)
    (room : 8≤K) (ad : Admissible K q)
    (ports : GrowingPorts q K p z r m n v)
    (word : wordPrefix q 5=[14,2+9*p,7+9*z,6+9*r,SourceFifth u v m])
    (one : v=1) :
    10≤K := by
  have hr : r<2 := ports.2.2.1
  have fourth := congrArg (fun xs : List Nat => xs.getD 3 0) word
  have fifth := congrArg (fun xs : List Nat => xs.getD 4 0) word
  change q 3=6+9*r at fourth
  change q 4=SourceFifth u v m at fifth
  have notZero : v≠0 := by omega
  have nine : q 4=9 := by simpa only [SourceFifth,notZero,ite_false] using fifth
  by_cases enough : 10≤K
  · exact enough
  have widths : K=8 ∨ K=9 := by omega
  rcases widths with eight | center
  · have reflected := ad.2.2.2.1 3 (by omega)
    rw [show K-1-3=4 by omega,fourth,nine] at reflected
    omega
  · have even := ad.2.2.2.2 4 (by omega) (by omega)
    rw [nine] at even
    omega

def GrowingHistory (t L u v : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧
  wordPrefix (columnSum d L) 5=[5,7,9,13,CurrentFifth u v] ∧
  u<2 ∧ v<2 ∧ 9≤L ∧ 0<t ∧
  ∃ (e : Nat → Nat) (K p z r m n : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 8≤K ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    wordPrefix (columnSum e K) 5=[14,2+9*p,7+9*z,6+9*r,SourceFifth u v m] ∧
    GrowingPorts (columnSum e K) K p z r m n v ∧
    (v=1 → r=0 ∧ m=1 ∧ n=1 ∧ 10≤K ∧ 11≤L)

theorem actual_five_seven_nine_thirteen_growing_history
    (t L u v : Nat) (d : Nat → Nat) (room : 5≤L) (hu : u<2) (hv : v<2)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[5,7,9,13,CurrentFifth u v]) :
    GrowingHistory t L u v d := by
  have wide := current_width t L u v d room hu hv can word
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive t L d (by omega) can
  obtain ⟨e,K,canE,width,map⟩ :=
    ZeroGapASecondActual.previous_columns t L d positive can
  let q := columnSum e K
  change nextWidth q K=L at width
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  have maxWidth : L≤K+1 := by rw [← width]; unfold nextWidth; split <;> omega
  have image := (Actual196FiveFamilyFinalF.image_five q K L d (by omega) map).trans word
  have one : DecimalDigits.carry q K=1 := by
    by_cases zero : DecimalDigits.carry q K=0
    · have short := congrArg (fun xs : List Nat => xs.take 3) image
      change wordPrefix (nextColumns q K) 3=[5,7,9] at short
      have relation := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix q K 3 [5,7,9] ad (by omega) zero short
      have source := five_seven_nine_nongrowing_source _ relation
      exact False.elim (actual_two_thirteen_even_large_impossible
        (t-1) K 0 e (by omega) (by decide) canE source)
    · have bit := DecimalDigits.carry_bounded q K ad.2.2.1 K (Nat.le_refl K)
      omega
  have same : K+1=L := by simpa [nextWidth,one] using width
  have sourceRoom : 8≤K := by omega
  have frame := growing_prefix_frame 5 [7,9,13,CurrentFifth u v] q K ad
    (by change 5≤K; omega) one image
  change q 0=14 ∧ OverflowTail [7,9,13,CurrentFifth u v] (segment q 1 4) 14 1 1 at frame
  obtain ⟨p,z,r,m,hp,hz,hr,hm,suffix,selected⟩ := growing_source u v hu hv _ frame.2
  have source : wordPrefix q 5=[14,2+9*p,7+9*z,6+9*r,SourceFifth u v m] := by
    change q 0 :: segment q 1 4=[14,2+9*p,7+9*z,6+9*r,SourceFifth u v m]
    rw [frame.1,suffix]
  have output := congrArg (fun xs : List Nat => xs.getD 4 0) image
  change nextColumns q K 4=CurrentFifth u v at output
  obtain ⟨n,ports,neutral⟩ :=
    physical_ports q K u v p z r m sourceRoom ad hu hv hp hz hr hm one source selected output
  refine ⟨can,word,hu,hv,wide,positive,e,K,p,z,r,m,n,
    canE,same,sourceRoom,width,map,one,source,ports,?_⟩
  intro vOne
  have enough := neutral_source_width q K u v p z r m n sourceRoom ad ports source vOne
  exact ⟨(neutral vOne).1,(neutral vOne).2.1,(neutral vOne).2.2,enough,by omega⟩

#print axioms actual_five_seven_nine_thirteen_growing_history
end P196.Actual196NongrowthAdjacency.FiveSevenNineThirteenGrowingHistory
