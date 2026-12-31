import P196.Actual196CommonSourceHeadEighteenGrowingFrame
import P196.GrowingZeroReverseNineTailObstruction
import P196.Direct196Nongrowth.GrowingZeroLowNineTail

/-!
Selected sixteen/nine target ports on the SAME head18 growing source.
The entire supplied six-column frame is retained, together with both admissible
words, all target reflected ports and the two new source reflected ports.
The target sixth bit is zero; five seventh-column alternatives remain.
The two source-nine arms use the exact accepted whole-word tail interfaces.
The reverse/emission copies are attributed to accepted925, and the top-source
scalar copy is attributed to the supplied29d frame, with zero helper novelty.
-/
namespace Actual196CommonSourceHeadEighteenSelectedPorts

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Actual196CommonSourceHeadEighteenGrowingFrame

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

private theorem four_from_five_source_nine
    (p x z w : Nat) (hp : p<2) (hx : x<19) (hz : z<2) (hw : w<2)
    (hvalue : 4=SevenColumn.lowDigit x p+
      SevenColumn.lowDigit (5+9*p) z)
    (hreverse : SevenColumn.carry x w=z) :
    p=1 ∧ z=0 ∧ x=9 ∧ w=0 ∧ SevenColumn.carry x p=1 := by
  have hpCases : p=0 ∨ p=1 := by omega
  have hzCases : z=0 ∨ z=1 := by omega
  have hwCases : w=0 ∨ w=1 := by omega
  rcases hpCases with rfl | rfl <;>
    rcases hzCases with rfl | rfl <;>
    rcases hwCases with rfl | rfl <;>
    simp only [SevenColumn.lowDigit,SevenColumn.carry,
      Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.zero_add,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at * <;>
    first
    | omega
    | have hxNine : x=9 := by omega
      subst x
      decide

private theorem source_nine_output_six
    (x n : Nat) (hx : x<19) (hn : n<2)
    (hvalue : 6=SevenColumn.lowDigit x 0+SevenColumn.lowDigit 9 1)
    (hreverse : SevenColumn.carry x n=1) : x=16 := by
  simp only [SevenColumn.lowDigit,SevenColumn.carry,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceMod] at hvalue hreverse
  omega

theorem head_eighteen_selected_sixth_zero
    (r q : Nat → Nat) (K L c d a b z v w n e : Nat)
    (hs : HeadEighteenGrowingFrame K L c d r q a b z v w n)
    (hq : Admissible L q) (hK : 7≤K)
    (he : e<2) (hq6 : q 6=6+9*e)
    (hqreverse6 : DecimalDigits.carry q (L-6)=e) :
    e=0 := by
  have _he_preserved := he
  have hKL := hs.width_step
  have hem6 := growing_emission r K 6 hs.source_admissible
    (by omega) (by decide) hs.growing
  change nextColumns r K 6=SevenColumn.lowDigit (r 6) (DecimalDigits.carry r 6)+
    SevenColumn.lowDigit (r 5) (DecimalDigits.carry r (K-6)) at hem6
  rw [hs.columns 6 (by omega),hq6,hs.reverse_six] at hem6
  rcases hs.alternatives with h00 | h01 | h10
  · obtain ⟨_hc0,_hd0,hp6,_hl5,hl6⟩ := h00
    have hr5 : r 5=1+9*w := congrArg (fun xs : List Nat => xs.getD 5 0) hp6
    have hprev : SevenColumn.carry (1+9*w) n=w := by
      rw [←hr5]
      exact hs.last_reverse
    rw [hl6,hr5] at hem6
    have hb :=
      Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
        1 w (6+9*e) (r 6) n hs.w_bit hs.n_bit hprev hem6
    omega
  · obtain ⟨_hc0,_hd1,hp6,_hv0,_hw1,hn1,_hl5,hl6⟩ := h01
    have hr5 : r 5=9 := congrArg (fun xs : List Nat => xs.getD 5 0) hp6
    have hback : DecimalDigits.carry r (K-(5+1))=1 :=
      hs.reverse_six.trans hn1
    have hout :=
      P196.Direct196Nongrowth.GrowingZeroLowNineTail.growing_zero_low_nine_output_reverse_zero
        r q K L 5 hs.source_admissible hq hs.width_step.symm
        (by omega) hs.growing hs.columns hr5 hl6 hback
    simpa only [Nat.reduceAdd,hqreverse6] using hout
  · obtain ⟨_hc1,_hd0,hp6,_hz0,_hv1,hw1,_hl5,hl6⟩ := h10
    have hr5 : r 5=12 := congrArg (fun xs : List Nat => xs.getD 5 0) hp6
    have hprev : SevenColumn.carry (3+9*1) n=1 := by
      change SevenColumn.carry 12 n=1
      rw [←hr5]
      exact hs.last_reverse.trans hw1
    rw [hl6,hr5] at hem6
    have hb :=
      Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
        3 1 (6+9*e) (r 6) n (by decide) hs.n_bit hprev hem6
    omega

def HeadEighteenSelectedEightCases (c d f g n o t : Nat) (r : Nat → Nat) : Prop :=
  (c=0 ∧ d=0 ∧ f=0 ∧ n=1 ∧ o=0 ∧ t=0 ∧ g=1 ∧
    r 6=14 ∧ r 7=9 ∧
    DecimalDigits.carry r 7=1 ∧ DecimalDigits.carry r 8=1) ∨
  (c=0 ∧ d=0 ∧ f=1 ∧ r 6=5+9*n ∧ r 7=8+9*o ∧
    DecimalDigits.carry r 7=n ∧ DecimalDigits.carry r 8=o) ∨
  (c=0 ∧ d=1 ∧ f=1 ∧ r 6=16 ∧ r 7=6+9*o ∧
    DecimalDigits.carry r 7=1 ∧ DecimalDigits.carry r 8=o) ∨
  (c=1 ∧ d=0 ∧ f=0 ∧ r 6=3+9*n ∧ r 7=1+9*o ∧
    DecimalDigits.carry r 7=n ∧ DecimalDigits.carry r 8=o) ∨
  (c=1 ∧ d=0 ∧ f=1 ∧ n=0 ∧ o=1 ∧ t=1 ∧ g=0 ∧
    r 6=3 ∧ r 7=9 ∧
    DecimalDigits.carry r 7=0 ∧ DecimalDigits.carry r 8=0)

structure HeadEighteenSelectedEightFrame
    (K L c d : Nat) (r q : Nat → Nat)
    (a b z v w n e f g o t : Nat) : Prop where
  previous : HeadEighteenGrowingFrame K L c d r q a b z v w n
  source_width : 9≤K
  target_admissible : Admissible L q
  e_bit : e<2
  f_bit : f<2
  g_bit : g<2
  target_six : q 6=6+9*e
  target_seven : q 7=4+9*f
  target_reverse_six : DecimalDigits.carry q (L-6)=e
  target_reverse_seven : DecimalDigits.carry q (L-7)=f
  target_reverse_eight : DecimalDigits.carry q (L-8)=g
  e_zero : e=0
  o_bit : o<2
  t_bit : t<2
  source_reverse_seven : DecimalDigits.carry r (K-7)=o
  source_reverse_eight : DecimalDigits.carry r (K-8)=t
  seventh_reverse_relation : SevenColumn.carry (r 6) o=n
  eighth_reverse_relation : SevenColumn.carry (r 7) t=o
  alternatives : HeadEighteenSelectedEightCases c d f g n o t r

theorem refine_head_eighteen_selected_eight_frame
    (r q : Nat → Nat) (K L c d a b z v w n e f g : Nat)
    (hs : HeadEighteenGrowingFrame K L c d r q a b z v w n)
    (hq : Admissible L q) (hK : 9≤K)
    (he : e<2) (hf : f<2) (hg : g<2)
    (hq6 : q 6=6+9*e) (hq7 : q 7=4+9*f)
    (hqreverse6 : DecimalDigits.carry q (L-6)=e)
    (hqreverse7 : DecimalDigits.carry q (L-7)=f)
    (hqreverse8 : DecimalDigits.carry q (L-8)=g) :
    ∃ o t, HeadEighteenSelectedEightFrame K L c d r q a b z v w n e f g o t := by
  have hKL := hs.width_step
  have he0 := head_eighteen_selected_sixth_zero r q K L c d a b z v w n e
    hs hq (by omega) he hq6 hqreverse6
  have hq60 : q 6=6 := by simpa only [he0,Nat.mul_zero,Nat.add_zero] using hq6
  let o := DecimalDigits.carry r (K-7)
  let t := DecimalDigits.carry r (K-8)
  have ho : o<2 := by
    have hb := DecimalDigits.carry_bounded r K hs.source_admissible.2.2.1
      (K-7) (Nat.sub_le K 7)
    dsimp [o]
    omega
  have ht : t<2 := by
    have hb := DecimalDigits.carry_bounded r K hs.source_admissible.2.2.1
      (K-8) (Nat.sub_le K 8)
    dsimp [t]
    omega
  have hr6 := reverse_frame r K 6 hs.source_admissible (by omega)
  change SevenColumn.carry (r 6) o=DecimalDigits.carry r (K-6) at hr6
  rw [hs.reverse_six] at hr6
  have hr7 := reverse_frame r K 7 hs.source_admissible (by omega)
  change SevenColumn.carry (r 7) t=o at hr7
  have hem6 := growing_emission r K 6 hs.source_admissible
    (by omega) (by decide) hs.growing
  change nextColumns r K 6=SevenColumn.lowDigit (r 6) (DecimalDigits.carry r 6)+
    SevenColumn.lowDigit (r 5) (DecimalDigits.carry r (K-6)) at hem6
  rw [hs.columns 6 (by omega),hq60,hs.reverse_six] at hem6
  have hem7 := growing_emission r K 7 hs.source_admissible
    (by omega) (by decide) hs.growing
  change nextColumns r K 7=SevenColumn.lowDigit (r 7) (DecimalDigits.carry r 7)+
    SevenColumn.lowDigit (r 6) o at hem7
  rw [hs.columns 7 (by omega),hq7] at hem7
  have hr6bound : r 6<19 := by
    have hb := hs.source_admissible.2.2.1 6 (by omega)
    omega
  have hr7bound : r 7<19 := by
    have hb := hs.source_admissible.2.2.1 7 (by omega)
    omega
  have hcases : HeadEighteenSelectedEightCases c d f g n o t r := by
    rcases hs.alternatives with h00 | h01 | h10
    · obtain ⟨hc0,hd0,hp6,_hl5,hl6⟩ := h00
      have hr5value : r 5=1+9*w := congrArg (fun xs : List Nat => xs.getD 5 0) hp6
      have hprev6 : SevenColumn.carry (1+9*w) n=w := by
        rw [←hr5value]
        exact hs.last_reverse
      rw [hl6,hr5value] at hem6
      obtain ⟨hr6value,hcarry7⟩ :=
        Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
          1 5 w (r 6) n o (by decide) (by decide) hs.w_bit hr6bound
          hs.n_bit ho hprev6 hem6 hr6
      have hl7 : DecimalDigits.carry r 7=n := by
        change SevenColumn.carry (r 6) (DecimalDigits.carry r 6)=n
        rw [hl6]
        exact hcarry7
      rw [hl7,hr6value] at hem7
      have hfCases : f=0 ∨ f=1 := by omega
      rcases hfCases with hf0 | hf1
      · have hem70 : 4=SevenColumn.lowDigit (r 7) n+
            SevenColumn.lowDigit (5+9*n) o := by
          simpa only [hf0,Nat.mul_zero,Nat.add_zero] using hem7
        obtain ⟨hn1,ho0,hr7value,ht0,hcarry8⟩ :=
          four_from_five_source_nine n (r 7) o t hs.n_bit hr7bound ho ht hem70 hr7
        have hl8 : DecimalDigits.carry r 8=1 := by
          change SevenColumn.carry (r 7) (DecimalDigits.carry r 7)=1
          rw [hl7]
          exact hcarry8
        have hsourceback : DecimalDigits.carry r (K-8)=0 := ht0
        have hg1 : g=1 := by
          by_cases hg0 : g=0
          · exact False.elim
              (GrowingZeroReverseNineTail.growing_zero_reverse_nine_tail_impossible
                r q K L 8 hs.source_admissible hq hs.width_step hs.columns hs.growing
                (by decide) (by omega) hr7value hl8 hsourceback
                (hqreverse8.trans hg0))
          · omega
        have hr614 : r 6=14 := by simpa only [hn1,Nat.mul_one,Nat.reduceAdd] using hr6value
        exact Or.inl ⟨hc0,hd0,hf0,hn1,ho0,ht0,hg1,hr614,hr7value,
          hl7.trans hn1,hl8⟩
      · have hprev7 : SevenColumn.carry (5+9*n) o=n := by
          rw [←hr6value]
          exact hr6
        have hem71 : 5+8=SevenColumn.lowDigit (r 7) n+
            SevenColumn.lowDigit (5+9*n) o := by
          simpa only [hf1,Nat.mul_one,Nat.reduceAdd] using hem7
        obtain ⟨hr7value,hcarry8⟩ :=
          Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
            5 8 n (r 7) o t (by decide) (by decide) hs.n_bit hr7bound
            ho ht hprev7 hem71 hr7
        have hl8 : DecimalDigits.carry r 8=o := by
          change SevenColumn.carry (r 7) (DecimalDigits.carry r 7)=o
          rw [hl7]
          exact hcarry8
        exact Or.inr (Or.inl ⟨hc0,hd0,hf1,hr6value,hr7value,hl7,hl8⟩)
    · obtain ⟨hc0,hd1,hp6,_hv0,_hw1,hn1,_hl5,hl6⟩ := h01
      have hr5value : r 5=9 := congrArg (fun xs : List Nat => xs.getD 5 0) hp6
      rw [hl6,hr5value,hn1] at hem6
      have hr6value : r 6=16 :=
        source_nine_output_six (r 6) o hr6bound ho hem6 (hr6.trans hn1)
      have hl7 : DecimalDigits.carry r 7=1 := by
        change (r 6+DecimalDigits.carry r 6)/10=1
        rw [hr6value,hl6]
      rw [hl7,hr6value] at hem7
      have hprev7 : SevenColumn.carry (7+9*1) o=1 := by
        change SevenColumn.carry 16 o=1
        rw [←hr6value]
        exact hr6.trans hn1
      have hbounds :=
        Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
          7 1 (4+9*f) (r 7) o (by decide) ho hprev7 hem7
      have hf1 : f=1 := by omega
      have hem71 : 7+6=SevenColumn.lowDigit (r 7) 1+
          SevenColumn.lowDigit (7+9*1) o := by
        simpa only [hf1,Nat.mul_one,Nat.reduceAdd] using hem7
      obtain ⟨hr7value,hcarry8⟩ :=
        Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
          7 6 1 (r 7) o t (by decide) (by decide) (by decide) hr7bound
          ho ht hprev7 hem71 hr7
      have hl8 : DecimalDigits.carry r 8=o := by
        change SevenColumn.carry (r 7) (DecimalDigits.carry r 7)=o
        rw [hl7]
        exact hcarry8
      exact Or.inr (Or.inr (Or.inl ⟨hc0,hd1,hf1,hr6value,hr7value,hl7,hl8⟩))
    · obtain ⟨hc1,hd0,hp6,_hz0,_hv1,hw1,_hl5,hl6⟩ := h10
      have hr5value : r 5=12 := congrArg (fun xs : List Nat => xs.getD 5 0) hp6
      have hprev6 : SevenColumn.carry (3+9*1) n=1 := by
        change SevenColumn.carry 12 n=1
        rw [←hr5value]
        exact hs.last_reverse.trans hw1
      rw [hl6,hr5value] at hem6
      obtain ⟨hr6value,hcarry7⟩ :=
        Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
          3 3 1 (r 6) n o (by decide) (by decide) (by decide) hr6bound
          hs.n_bit ho hprev6 hem6 hr6
      have hl7 : DecimalDigits.carry r 7=n := by
        change SevenColumn.carry (r 6) (DecimalDigits.carry r 6)=n
        rw [hl6]
        exact hcarry7
      rw [hl7,hr6value] at hem7
      have hfCases : f=0 ∨ f=1 := by omega
      rcases hfCases with hf0 | hf1
      · have hprev7 : SevenColumn.carry (3+9*n) o=n := by
          rw [←hr6value]
          exact hr6
        have hem70 : 3+1=SevenColumn.lowDigit (r 7) n+
            SevenColumn.lowDigit (3+9*n) o := by
          simpa only [hf0,Nat.mul_zero,Nat.add_zero] using hem7
        obtain ⟨hr7value,hcarry8⟩ :=
          Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
            3 1 n (r 7) o t (by decide) (by decide) hs.n_bit hr7bound
            ho ht hprev7 hem70 hr7
        have hl8 : DecimalDigits.carry r 8=o := by
          change SevenColumn.carry (r 7) (DecimalDigits.carry r 7)=o
          rw [hl7]
          exact hcarry8
        exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hc1,hd0,hf0,hr6value,hr7value,hl7,hl8⟩)))
      · have hem71 : 3+10=SevenColumn.lowDigit (r 7) n+
            SevenColumn.lowDigit (3+9*n) o := by
          simpa only [hf1,Nat.mul_one,Nat.reduceAdd] using hem7
        obtain ⟨hn0,ho1,hr7value,ht1,hcarry8⟩ :=
          growing_top_source_nine 3 n (r 7) o t (by decide) (by decide)
            hs.n_bit hr7bound ho ht hem71 hr7
        have hl8 : DecimalDigits.carry r 8=0 := by
          change SevenColumn.carry (r 7) (DecimalDigits.carry r 7)=0
          rw [hl7]
          exact hcarry8
        have hsourceback : DecimalDigits.carry r (K-(7+1))=1 := ht1
        have hout :=
          P196.Direct196Nongrowth.GrowingZeroLowNineTail.growing_zero_low_nine_output_reverse_zero
            r q K L 7 hs.source_admissible hq hs.width_step.symm
            (by omega) hs.growing hs.columns hr7value hl8 hsourceback
        have hg0 : g=0 := by simpa only [Nat.reduceAdd,hqreverse8] using hout
        have hr63 : r 6=3 := by simpa only [hn0,Nat.mul_zero,Nat.add_zero] using hr6value
        exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hc1,hd0,hf1,hn0,ho1,ht1,hg0,hr63,hr7value,hl7.trans hn0,hl8⟩)))
  exact ⟨o,t,{
    previous := hs
    source_width := hK
    target_admissible := hq
    e_bit := he
    f_bit := hf
    g_bit := hg
    target_six := hq6
    target_seven := hq7
    target_reverse_six := hqreverse6
    target_reverse_seven := hqreverse7
    target_reverse_eight := hqreverse8
    e_zero := he0
    o_bit := ho
    t_bit := ht
    source_reverse_seven := rfl
    source_reverse_eight := rfl
    seventh_reverse_relation := hr6
    eighth_reverse_relation := hr7
    alternatives := hcases }⟩

theorem head_eighteen_selected_eight_preserves_frame
    (K L c d : Nat) (r q : Nat → Nat)
    (a b z v w n e f g o t : Nat)
    (hs : HeadEighteenSelectedEightFrame K L c d r q a b z v w n e f g o t) :
    HeadEighteenGrowingFrame K L c d r q a b z v w n :=
  hs.previous

#print axioms head_eighteen_selected_sixth_zero
#print axioms refine_head_eighteen_selected_eight_frame
#print axioms head_eighteen_selected_eight_preserves_frame

end Actual196CommonSourceHeadEighteenSelectedPorts
