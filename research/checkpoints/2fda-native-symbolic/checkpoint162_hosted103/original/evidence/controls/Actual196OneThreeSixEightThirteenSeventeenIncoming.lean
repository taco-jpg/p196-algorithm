import P196.Agent104P620Witness.ActualPrefix
import P196.Actual196BSecondNongrowingRootOneLowFourStepMode
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction
import P196.Actual196FourteenSourceEighteenZeroReturnStructure

/-!
The genuine incoming step of an actual [1,3,6,8,13,17] row.
The complete original row and its SAME earlier canonical predecessor are
retained with both carry directions and all six independent source bits.
The source-nine alternative is explicit: d=0 forces c=e=0.
The two private frame utilities are exact accepted925d copies; the
coefficient calculations reuse the accepted growing_source_balance API.
No restriction on later target columns or original first-hit parameters.
-/
namespace Actual196OneThreeSixEightThirteenSeventeenIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem reverse_frame (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

private theorem growing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) (hpos : 0 < i)
    (hg : DecimalDigits.carry q K = 1) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q (i-1)) (DecimalDigits.carry q (K-i)) := by
  have he := folded_emission_overflow q K i hi hg
  have hd := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [show i-1+1=i by omega,show K-1-(i-1)=K-i by omega] at hd
  rw [hd] at he
  exact he

private theorem growing_thirteen_nine_balance
    (p x z r : Nat) (hp : p<2) (hx : x<19)
    (hz : z<2) (hr : r<2)
    (he : 13=SevenColumn.lowDigit x p+SevenColumn.lowDigit (4+9*p) z)
    (hreverse : SevenColumn.carry x r=z) :
    x=9+9*z ∧ SevenColumn.carry x p=z ∧
      (z=0 → p=0 ∧ r=0) := by
  have hpCases : p=0 ∨ p=1 := by omega
  have hzCases : z=0 ∨ z=1 := by omega
  have hrCases : r=0 ∨ r=1 := by omega
  have hmain : x=9+9*z ∧ SevenColumn.carry x p=z := by
    rcases hpCases with rfl | rfl <;>
      rcases hzCases with rfl | rfl <;>
      rcases hrCases with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.reduceMod] at * <;>
      constructor <;> omega
  refine ⟨hmain.1,hmain.2,?_⟩
  intro hz0
  have hx9 : x=9 := by have hv := hmain.1; omega
  have hp0 : p=0 := by
    rcases hpCases with hp0 | hp1
    · exact hp0
    · rw [hp1,hx9,hz0] at he
      change (13 : Nat)=3 at he
      omega
  have hr0 : r=0 := by
    have ht := hreverse
    rw [hx9,hz0] at ht
    unfold SevenColumn.carry at ht
    omega
  exact ⟨hp0,hr0⟩

def OneThreeSixEightThirteenSeventeenIncomingHistory
    (t L : Nat) (i : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) i L ∧ 7≤L ∧
  wordPrefix (columnSum i L) 6=[1,3,6,8,13,17] ∧ 0<t ∧
  ∃ z K a b c d e f,
    Canonical (orbit 196 (t-1)) z K ∧ 6≤K ∧ t-1<t ∧ K+1=L ∧
    nextWidth (columnSum z K) K=L ∧
    (∀ j, j<L → nextColumns (columnSum z K) K j=columnSum i L j) ∧
    DecimalDigits.carry (columnSum z K) K=1 ∧
    a<2 ∧ b<2 ∧ c<2 ∧ d<2 ∧ e<2 ∧ f<2 ∧
    wordPrefix (columnSum z K) 6=
      [10,2+9*a,4+9*b,4+9*c,9+9*d,8+9*e] ∧
    DecimalDigits.carry (columnSum z K) 1=1 ∧
    DecimalDigits.carry (columnSum z K) 2=a ∧
    DecimalDigits.carry (columnSum z K) 3=b ∧
    DecimalDigits.carry (columnSum z K) 4=c ∧
    DecimalDigits.carry (columnSum z K) 5=d ∧
    DecimalDigits.carry (columnSum z K) 6=e ∧
    DecimalDigits.carry (columnSum z K) (K-1)=a ∧
    DecimalDigits.carry (columnSum z K) (K-2)=b ∧
    DecimalDigits.carry (columnSum z K) (K-3)=c ∧
    DecimalDigits.carry (columnSum z K) (K-4)=d ∧
    DecimalDigits.carry (columnSum z K) (K-5)=e ∧
    DecimalDigits.carry (columnSum z K) (K-6)=f ∧
    SevenColumn.carry (columnSum z K 5) f=e ∧
    (d=0 → c=0 ∧ e=0)

theorem actual_one_three_six_eight_thirteen_seventeen_incoming
    (t L : Nat) (i : Nat → Nat)
    (hL : 7≤L) (hi : Canonical (orbit 196 t) i L)
    (hp : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17]) :
    OneThreeSixEightThirteenSeventeenIncomingHistory t L i := by
  have ht :=
    Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
      t L i (by omega) hi
  have hi0 : columnSum i L 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hi1 : columnSum i L 1=3 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hi2 : columnSum i L 2=6 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have hi3 : columnSum i L 3=8 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have hi4 : columnSum i L 4=13 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hi5 : columnSum i L 5=17 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hp
  obtain ⟨z,K,hzactual,hwidth,hmap,hgrow⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      t L i ht (by omega) hi hi0
  have hKL : K+1=L := by simpa [nextWidth,hgrow] using hwidth
  have hK : 6≤K := by omega
  let q := columnSum z K
  have ha : Admissible K q := canonical_admissible _ _ _ hzactual
  change nextWidth q K=L at hwidth
  change ∀ j, j<L → nextColumns q K j=columnSum i L j at hmap
  change DecimalDigits.carry q K=1 at hgrow
  have hhead := folded_emission_overflow q K 0 (by omega) hgrow
  rw [hmap 0 (by omega),hi0] at hhead
  simp only [DecimalDigits.carry,Nat.add_zero,Nat.sub_zero,
    extended,Nat.lt_irrefl,if_false,hgrow] at hhead
  have hq0 : q 0=10 := by
    have hpositive := ha.2.1
    have hbound := ha.2.2.1 0 (by omega)
    omega
  have hl1 : DecimalDigits.carry q 1=1 := by
    change (q 0+0)/10=1
    rw [hq0]
  let a := DecimalDigits.carry q (K-1)
  let b := DecimalDigits.carry q (K-2)
  let c := DecimalDigits.carry q (K-3)
  let d := DecimalDigits.carry q (K-4)
  let e := DecimalDigits.carry q (K-5)
  let f := DecimalDigits.carry q (K-6)
  have hab : a<2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (Nat.sub_le K 1)
    dsimp [a]
    omega
  have hbb : b<2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (Nat.sub_le K 2)
    dsimp [b]
    omega
  have hcb : c<2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (Nat.sub_le K 3)
    dsimp [c]
    omega
  have hdb : d<2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (Nat.sub_le K 4)
    dsimp [d]
    omega
  have heb : e<2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-5) (Nat.sub_le K 5)
    dsimp [e]
    omega
  have hfb : f<2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-6) (Nat.sub_le K 6)
    dsimp [f]
    omega
  have hr0 := reverse_frame q K 0 ha (by omega)
  change SevenColumn.carry (q 0) a=DecimalDigits.carry q K at hr0
  rw [hq0,hgrow] at hr0
  have hr1 := reverse_frame q K 1 ha (by omega)
  change SevenColumn.carry (q 1) b=a at hr1
  have hr2 := reverse_frame q K 2 ha (by omega)
  change SevenColumn.carry (q 2) c=b at hr2
  have hr3 := reverse_frame q K 3 ha (by omega)
  change SevenColumn.carry (q 3) d=c at hr3
  have hr4 := reverse_frame q K 4 ha (by omega)
  change SevenColumn.carry (q 4) e=d at hr4
  have hr5 := reverse_frame q K 5 ha (by omega)
  change SevenColumn.carry (q 5) f=e at hr5
  have hem1 := growing_emission q K 1 ha (by omega) (by decide) hgrow
  change nextColumns q K 1=SevenColumn.lowDigit (q 1) (DecimalDigits.carry q 1)+
    SevenColumn.lowDigit (q 0) a at hem1
  rw [hmap 1 (by omega),hi1,hl1,hq0] at hem1
  obtain ⟨hq1,hcarry2⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      1 2 1 (q 1) a b (by decide) (by decide) (by decide)
      (by have hb := ha.2.2.1 1 (by omega); omega) hab hbb
      hr0 hem1 hr1
  have hl2 : DecimalDigits.carry q 2=a := by
    change SevenColumn.carry (q 1) (DecimalDigits.carry q 1)=a
    rw [hl1]
    exact hcarry2
  have hem2 := growing_emission q K 2 ha (by omega) (by decide) hgrow
  change nextColumns q K 2=SevenColumn.lowDigit (q 2) (DecimalDigits.carry q 2)+
    SevenColumn.lowDigit (q 1) b at hem2
  rw [hmap 2 (by omega),hi2,hl2,hq1] at hem2
  have hprev2 : SevenColumn.carry (2+9*a) b=a := by
    rw [←hq1]
    exact hr1
  obtain ⟨hq2,hcarry3⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      2 4 a (q 2) b c (by decide) (by decide) hab
      (by have hb := ha.2.2.1 2 (by omega); omega) hbb hcb
      hprev2 hem2 hr2
  have hl3 : DecimalDigits.carry q 3=b := by
    change SevenColumn.carry (q 2) (DecimalDigits.carry q 2)=b
    rw [hl2]
    exact hcarry3
  have hem3 := growing_emission q K 3 ha (by omega) (by decide) hgrow
  change nextColumns q K 3=SevenColumn.lowDigit (q 3) (DecimalDigits.carry q 3)+
    SevenColumn.lowDigit (q 2) c at hem3
  rw [hmap 3 (by omega),hi3,hl3,hq2] at hem3
  have hprev3 : SevenColumn.carry (4+9*b) c=b := by
    rw [←hq2]
    exact hr2
  obtain ⟨hq3,hcarry4⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      4 4 b (q 3) c d (by decide) (by decide) hbb
      (by have hb := ha.2.2.1 3 (by omega); omega) hcb hdb
      hprev3 hem3 hr3
  have hl4 : DecimalDigits.carry q 4=c := by
    change SevenColumn.carry (q 3) (DecimalDigits.carry q 3)=c
    rw [hl3]
    exact hcarry4
  have hem4 := growing_emission q K 4 ha (by omega) (by decide) hgrow
  change nextColumns q K 4=SevenColumn.lowDigit (q 4) (DecimalDigits.carry q 4)+
    SevenColumn.lowDigit (q 3) d at hem4
  rw [hmap 4 (by omega),hi4,hl4,hq3] at hem4
  obtain ⟨hq4,hcarry5,hdzero⟩ :=
    growing_thirteen_nine_balance c (q 4) d e hcb
      (by have hb := ha.2.2.1 4 (by omega); omega) hdb heb hem4 hr4
  have hl5 : DecimalDigits.carry q 5=d := by
    change SevenColumn.carry (q 4) (DecimalDigits.carry q 4)=d
    rw [hl4]
    exact hcarry5
  have hem5 := growing_emission q K 5 ha (by omega) (by decide) hgrow
  change nextColumns q K 5=SevenColumn.lowDigit (q 5) (DecimalDigits.carry q 5)+
    SevenColumn.lowDigit (q 4) e at hem5
  rw [hmap 5 (by omega),hi5,hl5,hq4] at hem5
  have hprev5 : SevenColumn.carry (9+9*d) e=d := by
    rw [←hq4]
    exact hr4
  obtain ⟨hq5,hcarry6⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      9 8 d (q 5) e f (by decide) (by decide) hdb
      (by have hb := ha.2.2.1 5 (by omega); omega) heb hfb
      hprev5 hem5 hr5
  have hl6 : DecimalDigits.carry q 6=e := by
    change SevenColumn.carry (q 5) (DecimalDigits.carry q 5)=e
    rw [hl5]
    exact hcarry6
  have hsource : wordPrefix q 6=[10,2+9*a,4+9*b,4+9*c,9+9*d,8+9*e] := by
    change [q 0,q 1,q 2,q 3,q 4,q 5]=_
    rw [hq0,hq1,hq2,hq3,hq4,hq5]
  exact ⟨hi,hL,hp,ht,z,K,a,b,c,d,e,f,hzactual,hK,by omega,hKL,hwidth,hmap,
    hgrow,hab,hbb,hcb,hdb,heb,hfb,hsource,hl1,hl2,hl3,hl4,hl5,hl6,
    rfl,rfl,rfl,rfl,rfl,rfl,hr5,hdzero⟩

#print axioms actual_one_three_six_eight_thirteen_seventeen_incoming

end Actual196OneThreeSixEightThirteenSeventeenIncoming
