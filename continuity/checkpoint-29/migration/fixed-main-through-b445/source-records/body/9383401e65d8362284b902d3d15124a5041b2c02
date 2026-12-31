import P196.Agent104P620Witness.ActualPrefix
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-!
Six-column growing inversion into [9,12,10,12,6+9*c,2+9*d].
The SAME r -> q full map, source width and global growing carry are retained.
The three c/d alternatives keep all source lower and reflected ports, including
the independent final reflected carry. No actual orbit entrance is asserted.
The two private frame utilities are exact accepted925 copies, also used by
accepted274; their helper proofs receive zero independent credit.
-/
namespace Actual196CommonSourceHeadEighteenGrowingFrame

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

private theorem growing_top_source_nine
    (A p x z w : Nat) (hA : 1≤A) (hA8 : A≤8)
    (hp : p<2) (hx : x<19) (hz : z<2) (hw : w<2)
    (hvalue : A+10=SevenColumn.lowDigit x p+
      SevenColumn.lowDigit (A+9*p) z)
    (hreverse : SevenColumn.carry x w=z) :
    p=0 ∧ z=1 ∧ x=9 ∧ w=1 ∧ SevenColumn.carry x p=0 := by
  have hpCases : p=0 ∨ p=1 := by omega
  have hzCases : z=0 ∨ z=1 := by omega
  have hwCases : w=0 ∨ w=1 := by omega
  rcases hpCases with rfl | rfl <;>
    rcases hzCases with rfl | rfl <;>
    rcases hwCases with rfl | rfl <;>
    simp only [SevenColumn.lowDigit,SevenColumn.carry,
      Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.zero_add] at * <;>
    first
    | omega
    | have hxNine : x=9 := by omega
      subst x
      decide

private theorem source_nine_output_two
    (x n : Nat) (hx : x<19) (hn : n<2)
    (hvalue : 2=SevenColumn.lowDigit x 0+SevenColumn.lowDigit 9 1)
    (hreverse : SevenColumn.carry x n=1) : x=12 := by
  simp only [SevenColumn.lowDigit,SevenColumn.carry,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceMod] at hvalue hreverse
  omega

def HeadEighteenSixCases (c d : Nat) (r : Nat → Nat)
    (a b z v w n : Nat) : Prop :=
  (c=0 ∧ d=0 ∧
    wordPrefix r 6=[18,3+9*a,7+9*b,5+9*z,1+9*v,1+9*w] ∧
    DecimalDigits.carry r 5=v ∧ DecimalDigits.carry r 6=w) ∨
  (c=0 ∧ d=1 ∧
    wordPrefix r 6=[18,3+9*a,7+9*b,5+9*z,1,9] ∧
    v=0 ∧ w=1 ∧ n=1 ∧
    DecimalDigits.carry r 5=0 ∧ DecimalDigits.carry r 6=0) ∨
  (c=1 ∧ d=0 ∧
    wordPrefix r 6=[18,3+9*a,7+9*b,5,9,12] ∧
    z=0 ∧ v=1 ∧ w=1 ∧
    DecimalDigits.carry r 5=0 ∧ DecimalDigits.carry r 6=1)

structure HeadEighteenGrowingFrame (K L c d : Nat) (r q : Nat → Nat)
    (a b z v w n : Nat) : Prop where
  source_admissible : Admissible K r
  source_width : 6≤K
  width_step : K+1=L
  growing : DecimalDigits.carry r K=1
  columns : ∀ i, i<L → nextColumns r K i=q i
  target_prefix : wordPrefix q 6=[9,12,10,12,6+9*c,2+9*d]
  c_bit : c<2
  d_bit : d<2
  outer_bound : c+d≤1
  a_bit : a<2
  b_bit : b<2
  z_bit : z<2
  v_bit : v<2
  w_bit : w<2
  n_bit : n<2
  first_four : wordPrefix r 4=[18,3+9*a,7+9*b,5+9*z]
  lower_one : DecimalDigits.carry r 1=1
  lower_two : DecimalDigits.carry r 2=a
  lower_three : DecimalDigits.carry r 3=b
  lower_four : DecimalDigits.carry r 4=z
  reverse_one : DecimalDigits.carry r (K-1)=a
  reverse_two : DecimalDigits.carry r (K-2)=b
  reverse_three : DecimalDigits.carry r (K-3)=z
  reverse_four : DecimalDigits.carry r (K-4)=v
  reverse_five : DecimalDigits.carry r (K-5)=w
  reverse_six : DecimalDigits.carry r (K-6)=n
  last_reverse : SevenColumn.carry (r 5) n=w
  alternatives : HeadEighteenSixCases c d r a b z v w n

theorem common_source_head_eighteen_growing_frame
    (r q : Nat → Nat) (K L c d : Nat)
    (ha : Admissible K r) (hK : 6≤K) (hKL : K+1=L)
    (hg : DecimalDigits.carry r K=1)
    (hmap : ∀ i, i<L → nextColumns r K i=q i)
    (hc : c<2) (hd : d<2) (hcd : c+d≤1)
    (hp : wordPrefix q 6=[9,12,10,12,6+9*c,2+9*d]) :
    ∃ a b z v w n, HeadEighteenGrowingFrame K L c d r q a b z v w n := by
  have hq0 : q 0=9 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hq1 : q 1=12 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hq2 : q 2=10 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have hq3 : q 3=12 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have hq4 : q 4=6+9*c := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hq5 : q 5=2+9*d := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  let a := DecimalDigits.carry r (K-1)
  let b := DecimalDigits.carry r (K-2)
  let z := DecimalDigits.carry r (K-3)
  let v := DecimalDigits.carry r (K-4)
  let w := DecimalDigits.carry r (K-5)
  let n := DecimalDigits.carry r (K-6)
  have hab : a<2 := by
    have hb := DecimalDigits.carry_bounded r K ha.2.2.1 (K-1) (Nat.sub_le K 1)
    dsimp [a]
    omega
  have hbb : b<2 := by
    have hb := DecimalDigits.carry_bounded r K ha.2.2.1 (K-2) (Nat.sub_le K 2)
    dsimp [b]
    omega
  have hzb : z<2 := by
    have hb := DecimalDigits.carry_bounded r K ha.2.2.1 (K-3) (Nat.sub_le K 3)
    dsimp [z]
    omega
  have hvb : v<2 := by
    have hb := DecimalDigits.carry_bounded r K ha.2.2.1 (K-4) (Nat.sub_le K 4)
    dsimp [v]
    omega
  have hwb : w<2 := by
    have hb := DecimalDigits.carry_bounded r K ha.2.2.1 (K-5) (Nat.sub_le K 5)
    dsimp [w]
    omega
  have hnb : n<2 := by
    have hb := DecimalDigits.carry_bounded r K ha.2.2.1 (K-6) (Nat.sub_le K 6)
    dsimp [n]
    omega
  have hr0 := reverse_frame r K 0 ha (by omega)
  change SevenColumn.carry (r 0) a=DecimalDigits.carry r K at hr0
  rw [hg] at hr0
  have hhead := folded_emission_overflow r K 0 (by omega) hg
  rw [hmap 0 (by omega),hq0] at hhead
  simp only [DecimalDigits.carry,Nat.add_zero,Nat.sub_zero,
    extended,Nat.lt_irrefl,if_false,hg] at hhead
  have hr0value : r 0=18 := by
    have hb := ha.2.2.1 0 (by omega)
    have hr := hr0
    unfold SevenColumn.carry at hr
    omega
  have hl1 : DecimalDigits.carry r 1=1 := by
    change (r 0+0)/10=1
    rw [hr0value]
  have hr1 := reverse_frame r K 1 ha (by omega)
  change SevenColumn.carry (r 1) b=a at hr1
  have hr2 := reverse_frame r K 2 ha (by omega)
  change SevenColumn.carry (r 2) z=b at hr2
  have hr3 := reverse_frame r K 3 ha (by omega)
  change SevenColumn.carry (r 3) v=z at hr3
  have hr4 := reverse_frame r K 4 ha (by omega)
  change SevenColumn.carry (r 4) w=v at hr4
  have hr5 := reverse_frame r K 5 ha (by omega)
  change SevenColumn.carry (r 5) n=w at hr5
  have hem1 := growing_emission r K 1 ha (by omega) (by decide) hg
  change nextColumns r K 1=SevenColumn.lowDigit (r 1) (DecimalDigits.carry r 1)+
    SevenColumn.lowDigit (r 0) a at hem1
  rw [hmap 1 (by omega),hq1,hl1,hr0value] at hem1
  have hprev1 : SevenColumn.carry (9+9*1) a=1 := by
    simpa only [hr0value,Nat.reduceMul,Nat.reduceAdd] using hr0
  obtain ⟨hr1value,hcarry2⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      9 3 1 (r 1) a b (by decide) (by decide) (by decide)
      (by have hb := ha.2.2.1 1 (by omega); omega) hab hbb
      hprev1 hem1 hr1
  have hl2 : DecimalDigits.carry r 2=a := by
    change SevenColumn.carry (r 1) (DecimalDigits.carry r 1)=a
    rw [hl1]
    exact hcarry2
  have hem2 := growing_emission r K 2 ha (by omega) (by decide) hg
  change nextColumns r K 2=SevenColumn.lowDigit (r 2) (DecimalDigits.carry r 2)+
    SevenColumn.lowDigit (r 1) b at hem2
  rw [hmap 2 (by omega),hq2,hl2,hr1value] at hem2
  have hprev2 : SevenColumn.carry (3+9*a) b=a := by
    rw [←hr1value]
    exact hr1
  obtain ⟨hr2value,hcarry3⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      3 7 a (r 2) b z (by decide) (by decide) hab
      (by have hb := ha.2.2.1 2 (by omega); omega) hbb hzb
      hprev2 hem2 hr2
  have hl3 : DecimalDigits.carry r 3=b := by
    change SevenColumn.carry (r 2) (DecimalDigits.carry r 2)=b
    rw [hl2]
    exact hcarry3
  have hem3 := growing_emission r K 3 ha (by omega) (by decide) hg
  change nextColumns r K 3=SevenColumn.lowDigit (r 3) (DecimalDigits.carry r 3)+
    SevenColumn.lowDigit (r 2) z at hem3
  rw [hmap 3 (by omega),hq3,hl3,hr2value] at hem3
  have hprev3 : SevenColumn.carry (7+9*b) z=b := by
    rw [←hr2value]
    exact hr2
  obtain ⟨hr3value,hcarry4⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      7 5 b (r 3) z v (by decide) (by decide) hbb
      (by have hb := ha.2.2.1 3 (by omega); omega) hzb hvb
      hprev3 hem3 hr3
  have hl4 : DecimalDigits.carry r 4=z := by
    change SevenColumn.carry (r 3) (DecimalDigits.carry r 3)=z
    rw [hl3]
    exact hcarry4
  have hfirst : wordPrefix r 4=[18,3+9*a,7+9*b,5+9*z] := by
    change [r 0,r 1,r 2,r 3]=_
    rw [hr0value,hr1value,hr2value,hr3value]
  have hem4 := growing_emission r K 4 ha (by omega) (by decide) hg
  change nextColumns r K 4=SevenColumn.lowDigit (r 4) (DecimalDigits.carry r 4)+
    SevenColumn.lowDigit (r 3) v at hem4
  rw [hmap 4 (by omega),hq4,hl4,hr3value] at hem4
  have hem5 := growing_emission r K 5 ha (by omega) (by decide) hg
  change nextColumns r K 5=SevenColumn.lowDigit (r 5) (DecimalDigits.carry r 5)+
    SevenColumn.lowDigit (r 4) w at hem5
  rw [hmap 5 (by omega),hq5] at hem5
  have hcases : HeadEighteenSixCases c d r a b z v w n := by
    have hcCases : c=0 ∨ c=1 := by omega
    rcases hcCases with hc0 | hc1
    · have hem40 : 5+1=SevenColumn.lowDigit (r 4) z+
          SevenColumn.lowDigit (5+9*z) v := by
        simpa only [hc0,Nat.mul_zero,Nat.add_zero] using hem4
      have hprev4 : SevenColumn.carry (5+9*z) v=z := by
        rw [←hr3value]
        exact hr3
      obtain ⟨hr4value,hcarry5⟩ :=
        Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
          5 1 z (r 4) v w (by decide) (by decide) hzb
          (by have hb := ha.2.2.1 4 (by omega); omega) hvb hwb
          hprev4 hem40 hr4
      have hl5 : DecimalDigits.carry r 5=v := by
        change SevenColumn.carry (r 4) (DecimalDigits.carry r 4)=v
        rw [hl4]
        exact hcarry5
      rw [hl5,hr4value] at hem5
      have hdCases : d=0 ∨ d=1 := by omega
      rcases hdCases with hd0 | hd1
      · have hem50 : 1+1=SevenColumn.lowDigit (r 5) v+
            SevenColumn.lowDigit (1+9*v) w := by
          simpa only [hd0,Nat.mul_zero,Nat.add_zero] using hem5
        have hprev5 : SevenColumn.carry (1+9*v) w=v := by
          rw [←hr4value]
          exact hr4
        obtain ⟨hr5value,hcarry6⟩ :=
          Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
            1 1 v (r 5) w n (by decide) (by decide) hvb
            (by have hb := ha.2.2.1 5 (by omega); omega) hwb hnb
            hprev5 hem50 hr5
        have hl6 : DecimalDigits.carry r 6=w := by
          change SevenColumn.carry (r 5) (DecimalDigits.carry r 5)=w
          rw [hl5]
          exact hcarry6
        have hp6 : wordPrefix r 6=[18,3+9*a,7+9*b,5+9*z,1+9*v,1+9*w] := by
          change [r 0,r 1,r 2,r 3,r 4,r 5]=_
          rw [hr0value,hr1value,hr2value,hr3value,hr4value,hr5value]
        exact Or.inl ⟨hc0,hd0,hp6,hl5,hl6⟩
      · have hem51 : 1+10=SevenColumn.lowDigit (r 5) v+
            SevenColumn.lowDigit (1+9*v) w := by
          simpa only [hd1,Nat.mul_one,Nat.reduceAdd] using hem5
        obtain ⟨hv0,hw1,hr5value,hn1,hcarry6⟩ :=
          growing_top_source_nine 1 v (r 5) w n (by decide) (by decide) hvb
            (by have hb := ha.2.2.1 5 (by omega); omega) hwb hnb hem51 hr5
        have hl50 : DecimalDigits.carry r 5=0 := hl5.trans hv0
        have hl6 : DecimalDigits.carry r 6=0 := by
          change SevenColumn.carry (r 5) (DecimalDigits.carry r 5)=0
          rw [hl5]
          exact hcarry6
        have hp6 : wordPrefix r 6=[18,3+9*a,7+9*b,5+9*z,1,9] := by
          change [r 0,r 1,r 2,r 3,r 4,r 5]=_
          rw [hr0value,hr1value,hr2value,hr3value,hr4value,hr5value,hv0]
        exact Or.inr (Or.inl ⟨hc0,hd1,hp6,hv0,hw1,hn1,hl50,hl6⟩)
    · have hd0 : d=0 := by omega
      have hem41 : 5+10=SevenColumn.lowDigit (r 4) z+
          SevenColumn.lowDigit (5+9*z) v := by
        simpa only [hc1,Nat.mul_one,Nat.reduceAdd] using hem4
      obtain ⟨hz0,hv1,hr4value,hw1,hcarry5⟩ :=
        growing_top_source_nine 5 z (r 4) v w (by decide) (by decide) hzb
          (by have hb := ha.2.2.1 4 (by omega); omega) hvb hwb hem41 hr4
      have hl5 : DecimalDigits.carry r 5=0 := by
        change SevenColumn.carry (r 4) (DecimalDigits.carry r 4)=0
        rw [hl4]
        exact hcarry5
      have hem50 : 2=SevenColumn.lowDigit (r 5) 0+
          SevenColumn.lowDigit 9 1 := by
        simpa only [hd0,Nat.mul_zero,Nat.add_zero,hl5,hr4value,hw1] using hem5
      have hlast : SevenColumn.carry (r 5) n=1 := hr5.trans hw1
      have hr5value : r 5=12 :=
        source_nine_output_two (r 5) n
          (by have hb := ha.2.2.1 5 (by omega); omega) hnb hem50 hlast
      have hl6 : DecimalDigits.carry r 6=1 := by
        change (r 5+DecimalDigits.carry r 5)/10=1
        rw [hr5value,hl5]
      have hp6 : wordPrefix r 6=[18,3+9*a,7+9*b,5,9,12] := by
        change [r 0,r 1,r 2,r 3,r 4,r 5]=_
        rw [hr0value,hr1value,hr2value,hr3value,hr4value,hr5value,hz0]
      exact Or.inr (Or.inr ⟨hc1,hd0,hp6,hz0,hv1,hw1,hl5,hl6⟩)
  exact ⟨a,b,z,v,w,n,{
    source_admissible := ha
    source_width := hK
    width_step := hKL
    growing := hg
    columns := hmap
    target_prefix := hp
    c_bit := hc
    d_bit := hd
    outer_bound := hcd
    a_bit := hab
    b_bit := hbb
    z_bit := hzb
    v_bit := hvb
    w_bit := hwb
    n_bit := hnb
    first_four := hfirst
    lower_one := hl1
    lower_two := hl2
    lower_three := hl3
    lower_four := hl4
    reverse_one := rfl
    reverse_two := rfl
    reverse_three := rfl
    reverse_four := rfl
    reverse_five := rfl
    reverse_six := rfl
    last_reverse := hr5
    alternatives := hcases }⟩

#print axioms common_source_head_eighteen_growing_frame

end Actual196CommonSourceHeadEighteenGrowingFrame
