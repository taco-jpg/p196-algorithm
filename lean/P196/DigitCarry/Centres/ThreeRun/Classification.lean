import P196.DigitCarry.Centres.ThreeRun.FoldCounts

/-! The exact joint survivor classification, not only the separate
rewrite equations. Every length denotes an actual nonempty maximal run. -/

namespace PaperThreeRun

open Agent109

def Survivor (a b u v : Nat) : Prop :=
  (a≤9 ∧ b≤9) ∨
  (a≤8 ∧ b=a+10 ∧ ((u=1 ∧ 3≤v) ∨ (2≤u ∧ v=2))) ∨
  (10≤a ∧ a≤17 ∧ b=a-9) ∨
  (10≤a ∧ u=1 ∧ (b=0 ∨ b=9))

/-- Exact one-addition classification at width at least five. The first
alternative is the immediate-palindrome regime. The remaining alternatives
are precisely IIA, IIB, the equal-reduced-symbol family, and the zero-center family. -/
theorem three_survivor_iff (a b u v : Nat) (ha : 1≤a) (ha18 : a≤18)
    (hb18 : b≤18) (hab : a≠b) (hu : 0<u) (hv : 0<v) (hw : 5≤2*u+v) :
    runCount (stepWord (three a b u v))≤3 ↔ Survivor a b u v := by
  obtain ⟨U,rfl⟩ : ∃ U,u=U+1 := ⟨u-1,by omega⟩
  obtain ⟨V,rfl⟩ : ∃ V,v=V+1 := ⟨v-1,by omega⟩
  by_cases ha8 : a≤8
  · by_cases hb9 : b≤9
    · rw [fold_three_low a b (U+1) (V+1) (by omega) hb9,
        runCount_three (2*a) (2*b) (U+1) (V+1) (by omega) (by omega) (by omega)]
      unfold Survivor
      omega
    · have hb : b-10+10=b := by omega
      cases V with
      | zero =>
        have hf := fold_case_II_one a (b-10) U ha8 (by omega)
        rw [hb] at hf
        rw [hf,count_lowHigh_one a (b-10) U (by omega)]
        unfold Survivor
        omega
      | succ V =>
        have hf := fold_case_II a (b-10) U V ha8 (by omega)
        rw [hb] at hf
        rw [hf,lowHigh_survivor_iff a (b-10) U V (by omega)]
        unfold Survivor
        omega
  · by_cases ha9 : a=9
    · subst a
      by_cases hb9 : b≤9
      · rw [fold_three_low 9 b (U+1) (V+1) (by decide) hb9,
          runCount_three 18 (2*b) (U+1) (V+1) (by omega) (by omega) (by omega)]
        unfold Survivor
        omega
      · have hf := fold_case_IV (b-9) U V (by omega) (by omega)
        rw [show b-9+9=b by omega] at hf
        rw [hf]
        have hc := neutralHigh_escape (b-9) U V (by omega) (by omega) hw
        unfold Survivor
        omega
    · have hA : 1≤a-9 := by omega
      have hA9 : a-9≤9 := by omega
      have haEq : a-9+9=a := by omega
      by_cases hb8 : b≤8
      · have hf := fold_case_V (a-9) b U V hA hA9 hb8
        rw [haEq] at hf
        rw [hf,high_survivor_iff (a-9) b U V (by omega) hw]
        unfold Survivor
        omega
      · by_cases hb9 : b=9
        · subst b
          have hf := fold_case_VI (a-9) U V hA hA9
          rw [haEq] at hf
          rw [hf,high_survivor_iff (a-9) 0 U V (by omega) hw]
          unfold Survivor
          omega
        · have hf := fold_case_VII (a-9) (b-9) U V hA hA9 (by omega) (by omega)
          rw [haEq,show b-9+9=b by omega] at hf
          rw [hf,high_survivor_iff (a-9) (b-9) U V (by omega) hw]
          unfold Survivor
          omega

end PaperThreeRun
