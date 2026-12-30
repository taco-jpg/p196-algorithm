import P196.Agent104P620Witness.ActualPrefix
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-!
The complete six-column growing inversion into [10,2,4,4,9,8].
The SAME source function, width and full growing map are retained.
All source bits, both carry directions, and the final reverse port are explicit.
The two private frame utilities are exact accepted925d copies, also used
in source110676; their helper proofs receive no new independent credit.
The coefficient calculations use the accepted growing_source_balance theorem.
No actual entrance, nongrowing exclusion or finite predecessor census is added.
-/
namespace Actual196TenTwoFourCommonGrowingSourceFrame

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

structure CommonGrowingSixFrame (K : Nat) (q : Nat → Nat)
    (a b c d e : Nat) : Prop where
  a_bit : a<2
  b_bit : b<2
  c_bit : c<2
  d_bit : d<2
  e_bit : e<2
  source_prefix : wordPrefix q 6=[9,12,1+9*a,3+9*b,6+9*c,2+9*d]
  lower_one : DecimalDigits.carry q 1=0
  lower_two : DecimalDigits.carry q 2=1
  lower_three : DecimalDigits.carry q 3=a
  lower_four : DecimalDigits.carry q 4=b
  lower_five : DecimalDigits.carry q 5=c
  lower_six : DecimalDigits.carry q 6=d
  reverse_one : DecimalDigits.carry q (K-1)=1
  reverse_two : DecimalDigits.carry q (K-2)=a
  reverse_three : DecimalDigits.carry q (K-3)=b
  reverse_four : DecimalDigits.carry q (K-4)=c
  reverse_five : DecimalDigits.carry q (K-5)=d
  reverse_six : DecimalDigits.carry q (K-6)=e
  last_reverse : SevenColumn.carry (q 5) e=d

theorem ten_two_four_four_nine_eight_growing_source
    (q j : Nat → Nat) (K L : Nat)
    (ha : Admissible K q) (hK : 6≤K) (hKL : K+1=L)
    (hg : DecimalDigits.carry q K=1)
    (hmap : ∀ i, i<L → nextColumns q K i=j i)
    (hp : wordPrefix j 6=[10,2,4,4,9,8]) :
    ∃ a b c d e, CommonGrowingSixFrame K q a b c d e := by
  have hj0 : j 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hj1 : j 1=2 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hj2 : j 2=4 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have hj3 : j 3=4 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have hj4 : j 4=9 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hj5 : j 5=8 := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  have hhead := folded_emission_overflow q K 0 (by omega) hg
  rw [hmap 0 (by omega),hj0] at hhead
  simp only [DecimalDigits.carry,Nat.add_zero,Nat.sub_zero,
    extended,Nat.lt_irrefl,if_false,hg] at hhead
  have hq0 : q 0=9 := by
    have hbound := ha.2.2.1 0 (by omega)
    omega
  have hl1 : DecimalDigits.carry q 1=0 := by
    change (q 0+0)/10=0
    rw [hq0]
  have hr0 := reverse_frame q K 0 ha (by omega)
  change SevenColumn.carry (q 0) (DecimalDigits.carry q (K-1))=
    DecimalDigits.carry q K at hr0
  rw [hq0,hg] at hr0
  have hrev1 : DecimalDigits.carry q (K-1)=1 := by
    have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (Nat.sub_le K 1)
    unfold SevenColumn.carry at hr0
    omega
  let a := DecimalDigits.carry q (K-2)
  let b := DecimalDigits.carry q (K-3)
  let c := DecimalDigits.carry q (K-4)
  let d := DecimalDigits.carry q (K-5)
  let e := DecimalDigits.carry q (K-6)
  have hab : a<2 := by
    have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (Nat.sub_le K 2)
    dsimp [a]
    omega
  have hbb : b<2 := by
    have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (Nat.sub_le K 3)
    dsimp [b]
    omega
  have hcb : c<2 := by
    have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (Nat.sub_le K 4)
    dsimp [c]
    omega
  have hdb : d<2 := by
    have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 (K-5) (Nat.sub_le K 5)
    dsimp [d]
    omega
  have heb : e<2 := by
    have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 (K-6) (Nat.sub_le K 6)
    dsimp [e]
    omega
  have hr1 := reverse_frame q K 1 ha (by omega)
  change SevenColumn.carry (q 1) a=DecimalDigits.carry q (K-1) at hr1
  rw [hrev1] at hr1
  have hr2 := reverse_frame q K 2 ha (by omega)
  change SevenColumn.carry (q 2) b=a at hr2
  have hr3 := reverse_frame q K 3 ha (by omega)
  change SevenColumn.carry (q 3) c=b at hr3
  have hr4 := reverse_frame q K 4 ha (by omega)
  change SevenColumn.carry (q 4) d=c at hr4
  have hr5 := reverse_frame q K 5 ha (by omega)
  change SevenColumn.carry (q 5) e=d at hr5
  have hem1 := growing_emission q K 1 ha (by omega) (by decide) hg
  change nextColumns q K 1=SevenColumn.lowDigit (q 1) (DecimalDigits.carry q 1)+
    SevenColumn.lowDigit (q 0) (DecimalDigits.carry q (K-1)) at hem1
  rw [hmap 1 (by omega),hj1,hl1,hq0,hrev1] at hem1
  have hq1 : q 1=12 := by
    have hbound := ha.2.2.1 1 (by omega)
    have hreverse := hr1
    simp only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at hem1
    unfold SevenColumn.carry at hreverse
    omega
  have hl2 : DecimalDigits.carry q 2=1 := by
    change (q 1+DecimalDigits.carry q 1)/10=1
    rw [hq1,hl1]
  have hem2 := growing_emission q K 2 ha (by omega) (by decide) hg
  change nextColumns q K 2=SevenColumn.lowDigit (q 2) (DecimalDigits.carry q 2)+
    SevenColumn.lowDigit (q 1) a at hem2
  rw [hmap 2 (by omega),hj2,hl2,hq1] at hem2
  have hprev2 : SevenColumn.carry (3+9*1) a=1 := by
    simpa only [hq1,Nat.reduceMul,Nat.reduceAdd] using hr1
  obtain ⟨hq2,hcarry3⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      3 1 1 (q 2) a b (by decide) (by decide) (by decide)
      (by have hbound := ha.2.2.1 2 (by omega); omega) hab hbb
      hprev2 hem2 hr2
  have hl3 : DecimalDigits.carry q 3=a := by
    change SevenColumn.carry (q 2) (DecimalDigits.carry q 2)=a
    rw [hl2]
    exact hcarry3
  have hem3 := growing_emission q K 3 ha (by omega) (by decide) hg
  change nextColumns q K 3=SevenColumn.lowDigit (q 3) (DecimalDigits.carry q 3)+
    SevenColumn.lowDigit (q 2) b at hem3
  rw [hmap 3 (by omega),hj3,hl3,hq2] at hem3
  have hprev3 : SevenColumn.carry (1+9*a) b=a := by
    rw [←hq2]
    exact hr2
  obtain ⟨hq3,hcarry4⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      1 3 a (q 3) b c (by decide) (by decide) hab
      (by have hbound := ha.2.2.1 3 (by omega); omega) hbb hcb
      hprev3 hem3 hr3
  have hl4 : DecimalDigits.carry q 4=b := by
    change SevenColumn.carry (q 3) (DecimalDigits.carry q 3)=b
    rw [hl3]
    exact hcarry4
  have hem4 := growing_emission q K 4 ha (by omega) (by decide) hg
  change nextColumns q K 4=SevenColumn.lowDigit (q 4) (DecimalDigits.carry q 4)+
    SevenColumn.lowDigit (q 3) c at hem4
  rw [hmap 4 (by omega),hj4,hl4,hq3] at hem4
  have hprev4 : SevenColumn.carry (3+9*b) c=b := by
    rw [←hq3]
    exact hr3
  obtain ⟨hq4,hcarry5⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      3 6 b (q 4) c d (by decide) (by decide) hbb
      (by have hbound := ha.2.2.1 4 (by omega); omega) hcb hdb
      hprev4 hem4 hr4
  have hl5 : DecimalDigits.carry q 5=c := by
    change SevenColumn.carry (q 4) (DecimalDigits.carry q 4)=c
    rw [hl4]
    exact hcarry5
  have hem5 := growing_emission q K 5 ha (by omega) (by decide) hg
  change nextColumns q K 5=SevenColumn.lowDigit (q 5) (DecimalDigits.carry q 5)+
    SevenColumn.lowDigit (q 4) d at hem5
  rw [hmap 5 (by omega),hj5,hl5,hq4] at hem5
  have hprev5 : SevenColumn.carry (6+9*c) d=c := by
    rw [←hq4]
    exact hr4
  obtain ⟨hq5,hcarry6⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      6 2 c (q 5) d e (by decide) (by decide) hcb
      (by have hbound := ha.2.2.1 5 (by omega); omega) hdb heb
      hprev5 hem5 hr5
  have hl6 : DecimalDigits.carry q 6=d := by
    change SevenColumn.carry (q 5) (DecimalDigits.carry q 5)=d
    rw [hl5]
    exact hcarry6
  have hsource : wordPrefix q 6=[9,12,1+9*a,3+9*b,6+9*c,2+9*d] := by
    change [q 0,q 1,q 2,q 3,q 4,q 5]=_
    rw [hq0,hq1,hq2,hq3,hq4,hq5]
  exact ⟨a,b,c,d,e,
    ⟨hab,hbb,hcb,hdb,heb,hsource,hl1,hl2,hl3,hl4,hl5,hl6,
      hrev1,rfl,rfl,rfl,rfl,rfl,hr5⟩⟩

#print axioms ten_two_four_four_nine_eight_growing_source

end Actual196TenTwoFourCommonGrowingSourceFrame
