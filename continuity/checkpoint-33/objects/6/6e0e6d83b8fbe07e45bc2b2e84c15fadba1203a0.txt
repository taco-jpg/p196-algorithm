import Lean
import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction
import P196.Actual196C2BOneJZeroFirstGrowingNinePort

/-!
The complete incoming alternatives of the SAME actual row
[9,13,9,9,14,6+v+9*s]. Growing forces s=0 and retains every source
port through the sixth column. Nongrowing retains both fourth-column
possibilities, including the source-nine alternative.
-/
namespace Actual196NineThirteenNineIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "nineThirteenIncomingAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196C2BOneJZeroFirstGrowingNinePort
    (`Actual196C2BOneJZeroFirstGrowingNinePort ++ n.getId)))

private theorem nongrowing_source_cases (r : List Nat)
    (h : NoOverflow [9,13,9,9,14] r 0 0) :
    r=[4,16,14,4,7] ∨ r=[4,16,14,9,6] := by
  obtain ⟨a,p,r1,hr0,ha,hp,hy0,hv0,tail0⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=4 ∧ p=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨ha4,hp1⟩
  rw [ha4,hp1] at tail0
  change NoOverflow [13,9,9,14] r1 0 1 at tail0
  obtain ⟨b,q,r2,hr1,hb,hq,hy1,hv1,tail1⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=16 ∧ q=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hb16,hq1⟩
  rw [hb16,hq1] at tail1
  change NoOverflow [9,9,14] r2 1 1 at tail1
  obtain ⟨c,z,r3,hr2,hc,hz,hy2,hv2,tail2⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcz : c=14 ∧ z=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases hcz with ⟨hc14,hz0⟩
  rw [hc14,hz0] at tail2
  change NoOverflow [9,14] r3 1 0 at tail2
  obtain ⟨d,w,r4,hr3,hd,hw,hy3,hv3,tail3⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have hdw : (d=4 ∧ w=0) ∨ (d=9 ∧ w=0) := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  rcases hdw with ⟨hd4,hw0⟩ | ⟨hd9,hw0⟩
  · rw [hd4,hw0] at tail3
    change NoOverflow [14] r4 0 0 at tail3
    obtain ⟨e,n,r5,hr4,he,hn,hy4,hv4,tail4⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
    have he7 : e=7 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy4 hv4
      omega
    have hnil : r5=[] := by cases tail4; rfl
    left
    rw [hr0,hr1,hr2,hr3,hr4,hnil,ha4,hb16,hc14,hd4,he7]
  · rw [hd9,hw0] at tail3
    change NoOverflow [14] r4 1 0 at tail3
    obtain ⟨e,n,r5,hr4,he,hn,hy4,hv4,tail4⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
    have he6 : e=6 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
      omega
    have hnil : r5=[] := by cases tail4; rfl
    right
    rw [hr0,hr1,hr2,hr3,hr4,hnil,ha4,hb16,hc14,hd9,he6]

private theorem four_to_fourteen_source_nine
    (a c d n : Nat) (ha : a<19) (hc : c<2) (hd : d<2) (hn : n<2)
    (hv : 14=lowDigit a c+lowDigit (4+9*c) d)
    (hr : SevenColumn.carry a n=d) :
    c=0 ∧ d=1 ∧ a=9 ∧ n=1 := by
  have hrem : lowDigit a c≤9 := by
    unfold SevenColumn.lowDigit
    omega
  have hc0 : c=0 := by
    by_cases hzero : c=0
    · exact hzero
    · have hc1 : c=1 := by omega
      have hdelay : lowDigit (4+9*c) d≤4 := by
        rw [hc1]
        unfold SevenColumn.lowDigit
        omega
      omega
  have hdelay : lowDigit (4+9*c) d=4+d := by
    rw [hc0]
    unfold SevenColumn.lowDigit
    omega
  rw [hc0] at hrem
  rw [hdelay,hc0] at hv
  have hd1 : d=1 := by omega
  have hlow : lowDigit a 0=9 := by omega
  have ha9 : a=9 := by
    simp only [SevenColumn.lowDigit,Nat.add_zero] at hlow
    omega
  have hn1 : n=1 := by
    rw [ha9,hd1] at hr
    simp only [SevenColumn.carry] at hr
    omega
  exact ⟨hc0,hd1,ha9,hn1⟩

structure NineThirteenNineGrowingFrame (K v : Nat) (q : Nat → Nat) : Prop where
  ports : ∃ a b m,
    a<2 ∧ b<2 ∧ m<2 ∧
    wordPrefix q 6=[18,4+9*a,5+9*b,4,9,16+v] ∧
    DecimalDigits.carry q 1=1 ∧
    DecimalDigits.carry q 2=a ∧
    DecimalDigits.carry q 3=b ∧
    DecimalDigits.carry q 4=0 ∧
    DecimalDigits.carry q 5=0 ∧
    DecimalDigits.carry q 6=1 ∧
    DecimalDigits.carry q (K-1)=a ∧
    DecimalDigits.carry q (K-2)=b ∧
    DecimalDigits.carry q (K-3)=0 ∧
    DecimalDigits.carry q (K-4)=1 ∧
    DecimalDigits.carry q (K-5)=1 ∧
    DecimalDigits.carry q (K-6)=m ∧
    SevenColumn.carry (q 5) m=1

theorem nine_thirteen_nine_growing_frame
    (K v s : Nat) (q : Nat → Nat)
    (hK : 6≤K) (hv : v<2) (hs : s<2) (ha : Admissible K q)
    (hg : DecimalDigits.carry q K=1)
    (hp : wordPrefix (nextColumns q K) 6=[9,13,9,9,14,6+v+9*s]) :
    s=0 ∧ NineThirteenNineGrowingFrame K v q := by
  have _hs_preserved := hs
  have frame := growing_prefix_frame 9 [13,9,9,14,6+v+9*s] q K ha
    (by change 6≤K; exact hK) hg hp
  have hq0 : q 0=18 := frame.1
  have hy1 : nextColumns q K 1=13 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hy2 : nextColumns q K 2=9 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have hy3 : nextColumns q K 3=9 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have hy4 : nextColumns q K 4=14 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hy5 : nextColumns q K 5=6+v+9*s :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hp
  have hl1 : DecimalDigits.carry q 1=1 := by
    change SevenColumn.carry (q 0) 0=1
    rw [hq0]
    rfl
  let a := DecimalDigits.carry q (K-1)
  let b := DecimalDigits.carry q (K-2)
  let c := DecimalDigits.carry q (K-3)
  let d := DecimalDigits.carry q (K-4)
  let n := DecimalDigits.carry q (K-5)
  let m := DecimalDigits.carry q (K-6)
  have hbit (i : Nat) (hi : i≤K) : DecimalDigits.carry q i<2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 i hi
    omega
  have hab : a<2 := hbit (K-1) (Nat.sub_le K 1)
  have hbb : b<2 := hbit (K-2) (Nat.sub_le K 2)
  have hcb : c<2 := hbit (K-3) (Nat.sub_le K 3)
  have hdb : d<2 := hbit (K-4) (Nat.sub_le K 4)
  have hnb : n<2 := hbit (K-5) (Nat.sub_le K 5)
  have hmb : m<2 := hbit (K-6) (Nat.sub_le K 6)
  have hr0 := (nineThirteenIncomingAccepted% reverse_frame) q K 0 ha (by omega)
  change SevenColumn.carry (q 0) a=DecimalDigits.carry q K at hr0
  rw [hq0,hg] at hr0
  have hr1 := (nineThirteenIncomingAccepted% reverse_frame) q K 1 ha (by omega)
  change SevenColumn.carry (q 1) b=a at hr1
  have hem1 := (nineThirteenIncomingAccepted% growing_emission) q K 1 ha
    (by omega) (by decide) hg
  simp only [Nat.reduceSub,hy1,hl1,hq0] at hem1
  obtain ⟨hq1,hcarry2⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      9 4 1 (q 1) a b (by decide) (by decide) (by decide)
      (by have h := ha.2.2.1 1 (by omega); omega) hab hbb hr0 hem1 hr1
  have hl2 : DecimalDigits.carry q 2=a := by
    change SevenColumn.carry (q 1) (DecimalDigits.carry q 1)=a
    rw [hl1]
    exact hcarry2
  have hr2 := (nineThirteenIncomingAccepted% reverse_frame) q K 2 ha (by omega)
  change SevenColumn.carry (q 2) c=b at hr2
  have hem2 := (nineThirteenIncomingAccepted% growing_emission) q K 2 ha
    (by omega) (by decide) hg
  simp only [Nat.reduceSub,hy2,hl2,hq1] at hem2
  have hr1' : SevenColumn.carry (4+9*a) b=a := by
    simpa only [hq1] using hr1
  obtain ⟨hq2,hcarry3⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      4 5 a (q 2) b c (by decide) (by decide) hab
      (by have h := ha.2.2.1 2 (by omega); omega) hbb hcb hr1' hem2 hr2
  have hl3 : DecimalDigits.carry q 3=b := by
    change SevenColumn.carry (q 2) (DecimalDigits.carry q 2)=b
    rw [hl2]
    exact hcarry3
  have hr3 := (nineThirteenIncomingAccepted% reverse_frame) q K 3 ha (by omega)
  change SevenColumn.carry (q 3) d=c at hr3
  have hem3 := (nineThirteenIncomingAccepted% growing_emission) q K 3 ha
    (by omega) (by decide) hg
  simp only [Nat.reduceSub,hy3,hl3,hq2] at hem3
  have hr2' : SevenColumn.carry (5+9*b) c=b := by
    simpa only [hq2] using hr2
  obtain ⟨hq3,hcarry4⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      5 4 b (q 3) c d (by decide) (by decide) hbb
      (by have h := ha.2.2.1 3 (by omega); omega) hcb hdb hr2' hem3 hr3
  have hl4' : DecimalDigits.carry q 4=c := by
    change SevenColumn.carry (q 3) (DecimalDigits.carry q 3)=c
    rw [hl3]
    exact hcarry4
  have hr4 := (nineThirteenIncomingAccepted% reverse_frame) q K 4 ha (by omega)
  change SevenColumn.carry (q 4) n=d at hr4
  have hem4 := (nineThirteenIncomingAccepted% growing_emission) q K 4 ha
    (by omega) (by decide) hg
  simp only [Nat.reduceSub,hy4,hl4',hq3] at hem4
  obtain ⟨hc0,hd1,hq4,hn1⟩ := four_to_fourteen_source_nine
    (q 4) c d n (by have h := ha.2.2.1 4 (by omega); omega)
      hcb hdb hnb hem4 hr4
  have hq3' : q 3=4 := by simpa only [hc0,Nat.mul_zero,Nat.add_zero] using hq3
  have hl4 : DecimalDigits.carry q 4=0 := hl4'.trans hc0
  have hl5 : DecimalDigits.carry q 5=0 := by
    change SevenColumn.carry (q 4) (DecimalDigits.carry q 4)=0
    rw [hq4,hl4]
    rfl
  have hr5 := (nineThirteenIncomingAccepted% reverse_frame) q K 5 ha (by omega)
  change SevenColumn.carry (q 5) m=n at hr5
  rw [hn1] at hr5
  have hem5 := (nineThirteenIncomingAccepted% growing_emission) q K 5 ha
    (by omega) (by decide) hg
  simp only [Nat.reduceSub,hy5,hl5,hq4,hn1,
    SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hem5
  have hs0 : s=0 := by
    have hrem : q 5 % 10≤9 := by omega
    omega
  have hq5 : q 5=16+v := by
    have hbound := ha.2.2.1 5 (by omega)
    rw [hs0] at hem5
    simp only [Nat.mul_zero,Nat.add_zero] at hem5
    simp only [SevenColumn.carry] at hr5
    omega
  have hl6 : DecimalDigits.carry q 6=1 := by
    change SevenColumn.carry (q 5) (DecimalDigits.carry q 5)=1
    rw [hq5,hl5]
    unfold SevenColumn.carry
    omega
  have hprefix : wordPrefix q 6=[18,4+9*a,5+9*b,4,9,16+v] := by
    change [q 0,q 1,q 2,q 3,q 4,q 5]=_
    rw [hq0,hq1,hq2,hq3',hq4,hq5]
  refine ⟨hs0,⟨?_⟩⟩
  exact ⟨a,b,m,hab,hbb,hmb,hprefix,hl1,hl2,hl3,hl4,hl5,hl6,
    rfl,rfl,hc0,hd1,hn1,rfl,hr5⟩

private theorem nine_thirteen_nine_width
    (L v s : Nat) (q : Nat → Nat)
    (hL : 6≤L) (hv : v<2) (hs : s<2) (ha : Admissible L q)
    (hp : wordPrefix q 6=[9,13,9,9,14,6+v+9*s]) : 7≤L := by
  have _hs_preserved := hs
  have hq0 : q 0=9 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hq5 : q 5=6+v+9*s := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  by_cases hL6 : L=6
  · have hreflect := ha.2.2.2.1 0 (by omega)
    simp only [hL6,Nat.reduceSub,hq0,hq5] at hreflect
    omega
  · omega

def NineThirteenNineIncomingHistory
    (t L v s : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K,
    Canonical (orbit 196 (t-1)) e K ∧ 6≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((K=L ∧ DecimalDigits.carry (columnSum e K) K=0 ∧
      (wordPrefix (columnSum e K) 5=[4,16,14,4,7] ∨
       wordPrefix (columnSum e K) 5=[4,16,14,9,6])) ∨
     (K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
      s=0 ∧ NineThirteenNineGrowingFrame K v (columnSum e K)))

theorem actual_nine_thirteen_nine_incoming_history
    (t L v s : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2) (hs : s<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[9,13,9,9,14,6+v+9*s]) :
    NineThirteenNineIncomingHistory t L v s d := by
  have hL7 := nine_thirteen_nine_width L v s (columnSum d L)
    hL hv hs (canonical_admissible _ _ _ hd) hp
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hwidth
  change ∀ i, i<L → nextColumns q K i=columnSum d L i at hcols
  have hmax : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 6≤K := by omega
  have hip : wordPrefix (nextColumns q K) 6=[9,13,9,9,14,6+v+9*s] := by
    calc
      wordPrefix (nextColumns q K) 6=wordPrefix (columnSum d L) 6 := by
        change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
          nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=
          [columnSum d L 0,columnSum d L 1,columnSum d L 2,
            columnSum d L 3,columnSum d L 4,columnSum d L 5]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
          hcols 3 (by omega),hcols 4 (by omega),hcols 5 (by omega)]
      _ = [9,13,9,9,14,6+v+9*s] := hp
  refine ⟨e,K,he,hK,by omega,hwidth,hcols,?_⟩
  by_cases hzero : DecimalDigits.carry q K=0
  · have hKL : K=L := by simpa [nextWidth,hzero] using hwidth
    have hip5 := congrArg (fun xs : List Nat => xs.take 5) hip
    change wordPrefix (nextColumns q K) 5=[9,13,9,9,14] at hip5
    have hrelation := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix q K 5 [9,13,9,9,14]
      ha (by omega) hzero hip5
    exact Or.inl ⟨hKL,hzero,nongrowing_source_cases _ hrelation⟩
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have hKL : K+1=L := by simpa [nextWidth,hg] using hwidth
    obtain ⟨hs0,hframe⟩ := nine_thirteen_nine_growing_frame K v s q hK hv hs ha hg hip
    exact Or.inr ⟨hKL,hg,hs0,hframe⟩

#print axioms nine_thirteen_nine_growing_frame
#print axioms actual_nine_thirteen_nine_incoming_history

end Actual196NineThirteenNineIncoming
