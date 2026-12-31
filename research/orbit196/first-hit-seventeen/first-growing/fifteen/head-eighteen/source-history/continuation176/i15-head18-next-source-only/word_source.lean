import Lean
import P196.Actual196FirstGrowingFifteenTwoMapCoupling
import P196.Actual196CommonSourceHeadEighteenGrowingFrame

/-!
Refine the SAME r -> q -> j -> I history in the selected I6=15 arm.
All three head18 source cases remain. The new consequences are e=0,
q6=5 and q7<=15, with each exact source-sixth alternative retained.
The two frame utilities are referenced from the pinned parent object;
their private proofs are not copied.
-/
namespace Actual196FirstGrowingFifteenHeadEighteenNextPorts

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196BSecondNongrowingRootOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "fifteenHeadFrame%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196CommonSourceHeadEighteenGrowingFrame
    (`Actual196CommonSourceHeadEighteenGrowingFrame ++ n.getId)))

private theorem source_width_nine (K e : Nat) (q : Nat → Nat)
    (hK : 8≤K) (ha : Admissible K q)
    (h1 : q 1=12) (h6 : q 6=5+9*e) : 9≤K := by
  by_cases hk : 9≤K
  · exact hk
  · have hk8 : K=8 := by omega
    have href := ha.2.2.2.1 1 (by omega)
    rw [hk8] at href
    change q 1=q 6 at href
    omega

private theorem predecessor_width_eight (R K : Nat)
    (hRK : R+1=K) (hK : 9≤K) : 8≤R := by
  omega

private theorem low_digit_upper (x p : Nat) :
    SevenColumn.lowDigit x p≤9 := by
  unfold SevenColumn.lowDigit
  omega

private theorem five_parameter_zero (e x : Nat)
    (hx : x=5+9*e) (hupper : x≤13) : e=0 := by
  omega

private theorem source_five_high (x u : Nat)
    (hx : x≤18) (hu : u<2)
    (hreverse : SevenColumn.carry x u=1)
    (hvalue : 5=SevenColumn.lowDigit x 0) : x=15 := by
  have _hx_preserved := hx
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hreverse hvalue
  omega

private theorem fifteen_delayed_upper (u : Nat) (hu : u<2) :
    SevenColumn.lowDigit 15 u≤6 := by
  unfold SevenColumn.lowDigit
  omega

def FifteenHeadNextCases (c d : Nat) (r : Nat → Nat) (n : Nat) : Prop :=
  (c=0 ∧ d=0 ∧ r 6=4+9*n ∧ DecimalDigits.carry r 7=n) ∨
  (c=0 ∧ d=1 ∧ r 6=15 ∧ DecimalDigits.carry r 7=1) ∨
  (c=1 ∧ d=0 ∧ r 6=2+9*n ∧ DecimalDigits.carry r 7=n)

structure FifteenHeadEighteenNextFrame
    (R K S L : Nat) (r q j I : Nat → Nat)
    (a b c d e f g h x y z v w n : Nat) : Prop where
  previous_incoming : FifteenTwoGrowingFrame K S L q j I a b c d e f g h
  previous_ancestor : HeadEighteenGrowingFrame R K c d r q x y z v w n
  ancestor_width : 8≤R
  original_e_zero : e=0
  source_six : q 6=5
  source_seven_upper : q 7≤15
  ancestor_alternatives : FifteenHeadNextCases c d r n

theorem refine_fifteen_head_eighteen_next_ports
    (R K S L : Nat) (r q j I : Nat → Nat)
    (a b c d e f g h x y z v w n : Nat)
    (hi : FifteenTwoGrowingFrame K S L q j I a b c d e f g h)
    (ht : HeadEighteenGrowingFrame R K c d r q x y z v w n) :
    FifteenHeadEighteenNextFrame R K S L r q j I
      a b c d e f g h x y z v w n := by
  have hq1 : q 1=12 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hi.source_seven
  have hq6 : q 6=5+9*e :=
    congrArg (fun xs : List Nat => xs.getD 6 0) hi.source_seven
  have hK9 := source_width_nine K e q hi.source_width hi.q_admissible hq1 hq6
  have hR8 := predecessor_width_eight R K ht.width_step hK9
  have h6R : 6<R := Nat.lt_of_lt_of_le (by decide : 6<8) hR8
  have h7R : 7<R := Nat.lt_of_lt_of_le (by decide : 7<8) hR8
  have h6K : 6<K := Nat.lt_of_lt_of_le (by decide : 6<9) hK9
  have h7K : 7<K := Nat.lt_of_lt_of_le (by decide : 7<9) hK9
  let u := DecimalDigits.carry r (R-7)
  have hu : u<2 :=
    Nat.lt_succ_of_le
      (DecimalDigits.carry_bounded r R ht.source_admissible.2.2.1
        (R-7) (Nat.sub_le R 7))
  have hr6bound := ht.source_admissible.2.2.1 6 h6R
  have hr6reverse :=
    (fifteenHeadFrame% reverse_frame) r R 6 ht.source_admissible h6R
  change SevenColumn.carry (r 6) u=DecimalDigits.carry r (R-6) at hr6reverse
  rw [ht.reverse_six] at hr6reverse
  have hem6 :=
    (fifteenHeadFrame% growing_emission) r R 6 ht.source_admissible h6R
      (by decide) ht.growing
  rw [ht.columns 6 h6K] at hem6
  change q 6=SevenColumn.lowDigit (r 6) (DecimalDigits.carry r 6)+
    SevenColumn.lowDigit (r 5) (DecimalDigits.carry r (R-6)) at hem6
  rw [ht.reverse_six] at hem6
  have hem7 :=
    (fifteenHeadFrame% growing_emission) r R 7 ht.source_admissible h7R
      (by decide) ht.growing
  rw [ht.columns 7 h7K] at hem7
  change q 7=SevenColumn.lowDigit (r 7) (DecimalDigits.carry r 7)+
    SevenColumn.lowDigit (r 6) u at hem7
  have hfields : e=0 ∧ q 6=5 ∧ q 7≤15 ∧ FifteenHeadNextCases c d r n := by
    rcases ht.alternatives with h00 | h01 | h10
    · obtain ⟨hc0,hd0,hprefix,_hl5,hl6⟩ := h00
      have hr5 : r 5=1+9*w :=
        congrArg (fun xs : List Nat => xs.getD 5 0) hprefix
      have hprevious : SevenColumn.carry (1+9*w) n=w := by
        rw [←hr5]
        exact ht.last_reverse
      have hvalue6 : q 6=SevenColumn.lowDigit (r 6) w+
          SevenColumn.lowDigit (1+9*w) n := by
        simpa only [hl6,hr5] using hem6
      have hupper := growing_output_bounds 1 w (q 6) (r 6) n
        ht.w_bit ht.n_bit hprevious hvalue6
      have he0 := five_parameter_zero e (q 6) hq6
        (Nat.le_trans hupper.2 (by decide : 11≤13))
      have hq5 : q 6=5 := by
        simpa only [he0,Nat.mul_zero,Nat.add_zero] using hq6
      have hvalue : 1+4=SevenColumn.lowDigit (r 6) w+
          SevenColumn.lowDigit (1+9*w) n := by
        simpa only [hq5] using hvalue6
      obtain ⟨hr6,hn⟩ := growing_source_balance 1 4 w (r 6) n u
        (by decide) (by decide) ht.w_bit (Nat.lt_succ_of_le hr6bound)
        ht.n_bit hu hprevious hvalue hr6reverse
      have hl7 : DecimalDigits.carry r 7=n := by
        change SevenColumn.carry (r 6) (DecimalDigits.carry r 6)=n
        rw [hl6]
        exact hn
      have hprevious7 : SevenColumn.carry (4+9*n) u=n := by
        rw [←hr6]
        exact hr6reverse
      have hvalue7 : q 7=SevenColumn.lowDigit (r 7) n+
          SevenColumn.lowDigit (4+9*n) u := by
        simpa only [hl7,hr6] using hem7
      have hupper7 := growing_output_bounds 4 n (q 7) (r 7) u
        ht.n_bit hu hprevious7 hvalue7
      exact ⟨he0,hq5,Nat.le_trans hupper7.2 (by decide : 14≤15),
        Or.inl ⟨hc0,hd0,hr6,hl7⟩⟩
    · obtain ⟨hc0,hd1,hprefix,_hv0,_hw1,hn1,_hl5,hl6⟩ := h01
      have hr5 : r 5=9 :=
        congrArg (fun xs : List Nat => xs.getD 5 0) hprefix
      have hvalue6 : q 6=SevenColumn.lowDigit (r 6) 0 := by
        simpa only [hl6,hr5,hn1,SevenColumn.lowDigit,Nat.reduceAdd,
          Nat.reduceMod,Nat.add_zero] using hem6
      have hupper6 : q 6≤9 := by
        rw [hvalue6]
        exact low_digit_upper (r 6) 0
      have he0 := five_parameter_zero e (q 6) hq6
        (Nat.le_trans hupper6 (by decide : 9≤13))
      have hq5 : q 6=5 := by
        simpa only [he0,Nat.mul_zero,Nat.add_zero] using hq6
      have hr6 : r 6=15 := source_five_high (r 6) u hr6bound hu
        (hr6reverse.trans hn1) (hq5.symm.trans hvalue6)
      have hl7 : DecimalDigits.carry r 7=1 := by
        change (r 6+DecimalDigits.carry r 6)/10=1
        rw [hr6,hl6]
      have hvalue7 : q 7=SevenColumn.lowDigit (r 7) 1+
          SevenColumn.lowDigit 15 u := by
        simpa only [hl7,hr6] using hem7
      have hupper7 : q 7≤15 := by
        calc q 7=SevenColumn.lowDigit (r 7) 1+
              SevenColumn.lowDigit 15 u := hvalue7
             _≤9+6 := Nat.add_le_add (low_digit_upper (r 7) 1)
               (fifteen_delayed_upper u hu)
             _=15 := rfl
      exact ⟨he0,hq5,hupper7,Or.inr (Or.inl ⟨hc0,hd1,hr6,hl7⟩)⟩
    · obtain ⟨hc1,hd0,hprefix,_hz0,_hv1,hw1,_hl5,hl6⟩ := h10
      have hr5 : r 5=12 :=
        congrArg (fun xs : List Nat => xs.getD 5 0) hprefix
      have hprevious : SevenColumn.carry (3+9*1) n=1 := by
        have hs := ht.last_reverse
        rw [hr5,hw1] at hs
        exact hs
      have hvalue6 : q 6=SevenColumn.lowDigit (r 6) 1+
          SevenColumn.lowDigit (3+9*1) n := by
        simpa only [hl6,hr5] using hem6
      have hupper := growing_output_bounds 3 1 (q 6) (r 6) n
        (by decide) ht.n_bit hprevious hvalue6
      have he0 := five_parameter_zero e (q 6) hq6 hupper.2
      have hq5 : q 6=5 := by
        simpa only [he0,Nat.mul_zero,Nat.add_zero] using hq6
      have hvalue : 3+2=SevenColumn.lowDigit (r 6) 1+
          SevenColumn.lowDigit (3+9*1) n := by
        simpa only [hq5] using hvalue6
      obtain ⟨hr6,hn⟩ := growing_source_balance 3 2 1 (r 6) n u
        (by decide) (by decide) (by decide) (Nat.lt_succ_of_le hr6bound)
        ht.n_bit hu hprevious hvalue hr6reverse
      have hl7 : DecimalDigits.carry r 7=n := by
        change SevenColumn.carry (r 6) (DecimalDigits.carry r 6)=n
        rw [hl6]
        exact hn
      have hprevious7 : SevenColumn.carry (2+9*n) u=n := by
        rw [←hr6]
        exact hr6reverse
      have hvalue7 : q 7=SevenColumn.lowDigit (r 7) n+
          SevenColumn.lowDigit (2+9*n) u := by
        simpa only [hl7,hr6] using hem7
      have hupper7 := growing_output_bounds 2 n (q 7) (r 7) u
        ht.n_bit hu hprevious7 hvalue7
      exact ⟨he0,hq5,Nat.le_trans hupper7.2 (by decide : 12≤15),
        Or.inr (Or.inr ⟨hc1,hd0,hr6,hl7⟩)⟩
  exact {
    previous_incoming := hi
    previous_ancestor := ht
    ancestor_width := hR8
    original_e_zero := hfields.1
    source_six := hfields.2.1
    source_seven_upper := hfields.2.2.1
    ancestor_alternatives := hfields.2.2.2 }

theorem fifteen_head_eighteen_next_preserves
    (R K S L : Nat) (r q j I : Nat → Nat)
    (a b c d e f g h x y z v w n : Nat)
    (hs : FifteenHeadEighteenNextFrame R K S L r q j I
      a b c d e f g h x y z v w n) :
    FifteenTwoGrowingFrame K S L q j I a b c d e f g h ∧
      HeadEighteenGrowingFrame R K c d r q x y z v w n :=
  ⟨hs.previous_incoming,hs.previous_ancestor⟩

#print axioms refine_fifteen_head_eighteen_next_ports
#print axioms fifteen_head_eighteen_next_preserves

end Actual196FirstGrowingFifteenHeadEighteenNextPorts
