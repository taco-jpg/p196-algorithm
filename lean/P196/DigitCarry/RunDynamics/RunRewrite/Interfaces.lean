import P196.DigitCarry.RunDynamics.RunRewrite.Bonds

/-! All explicit interface simplifications in REPORT_205 D1. -/

namespace PaperRunRewrite

open Agent109

theorem carry_table (s a : Nat) (hs : s≤18) (ha : a≤1) :
    (s≤8 → f s a=0 ∧ g s a=s+a) ∧
    (s=9 → f s a=a ∧ g s a=9*(1-a)) ∧
    (10≤s → f s a=1 ∧ g s a=s+a-10) := by
  unfold f g
  omega

theorem nonneutral_overflow_interface (t s a b : Nat)
    (ht : t≤18) (hs : s≤18) (ht9 : t≠9) (hs9 : s≠9)
    (ha : a≤1) (hb : b≤1) :
    interface t s a b=tOf t+tOf s ∧
      interface t s a b=t+s-9*(kOf t+kOf s) := by
  rw [interface,f_reset t a ht ht9 ha,f_reset s b hs hs9 hb]
  unfold g tOf kOf
  split <;> split <;> omega

theorem nonneutral_zero_interface (t s : Nat)
    (ht : t≤18) (hs : s≤18) (ht9 : t≠9) (hs9 : s≠9) :
    tOf t+g t (kOf s)=2*tOf t+kOf s-kOf t ∧
    g s (kOf t)+tOf s=2*tOf s+kOf t-kOf s := by
  unfold g tOf kOf
  split <;> split <;> omega

theorem zero_interface_four_cases (t s : Nat) (ht : t≤18) (hs : s≤18)
    (_ht9 : t≠9) (_hs9 : s≠9) :
    (t≤8 → s≤8 →
      (tOf t+g t (kOf s),g s (kOf t)+tOf s)=(2*t,2*s)) ∧
    (t≤8 → 10≤s →
      (tOf t+g t (kOf s),g s (kOf t)+tOf s)=(2*t+1,2*s-19)) ∧
    (10≤t → s≤8 →
      (tOf t+g t (kOf s),g s (kOf t)+tOf s)=(2*t-19,2*s+1)) ∧
    (10≤t → 10≤s →
      (tOf t+g t (kOf s),g s (kOf t)+tOf s)=(2*t-18,2*s-18)) := by
  simp only [Prod.mk.injEq]
  unfold g tOf kOf
  split <;> split <;> omega

theorem neutral_left_interface (s a b : Nat) (hs : s≤18) (hs9 : s≠9)
    (ha : a≤1) (hb : b≤1) :
    interface 9 s a b=if s≤8 then 9+s+a else s-10+a := by
  rw [interface,f_nine a ha,f_reset s b hs hs9 hb]
  unfold g kOf
  split <;> split <;> omega

theorem neutral_right_interface (t a b : Nat) (ht : t≤18) (ht9 : t≠9)
    (ha : a≤1) (hb : b≤1) :
    interface t 9 a b=if t≤8 then t+9+b else t-10+b := by
  rw [interface,f_reset t a ht ht9 ha,f_nine b hb]
  unfold g kOf
  split <;> split <;> omega

theorem split_neutral_interface (a b : Nat) (ha : a≤1) (hb : b≤1) :
    interface 9 9 a b=18-9*(a+b) := by
  rw [interface,f_nine a ha,f_nine b hb,neutral_sum a b ha hb]

end PaperRunRewrite

#print axioms PaperRunRewrite.carry_table
#print axioms PaperRunRewrite.nonneutral_overflow_interface
#print axioms PaperRunRewrite.nonneutral_zero_interface
#print axioms PaperRunRewrite.zero_interface_four_cases
#print axioms PaperRunRewrite.neutral_left_interface
#print axioms PaperRunRewrite.neutral_right_interface
#print axioms PaperRunRewrite.split_neutral_interface
