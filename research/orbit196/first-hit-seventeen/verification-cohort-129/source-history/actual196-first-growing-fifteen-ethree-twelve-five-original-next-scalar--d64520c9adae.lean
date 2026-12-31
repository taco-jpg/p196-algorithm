import P196.Agent104P620Witness.PrefixInverse

/-!
Correlated next columns for the original C-to-B-to-D-to-R-to-S chain.
Each forward and reverse port is retained. No actual-orbit exclusion is asserted.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextScalar
open SevenColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FiveOriginalRPairs (c9 c10 r8 r9 : Nat) : Prop :=
  (c9=6 ∧ c10=11 ∧ r8=1 ∧ r9=17) ∨
  (c9=6 ∧ c10=12 ∧ r8=1 ∧ (r9=17 ∨ r9=18)) ∨
  (c9=8 ∧ c10=16 ∧ r8=2 ∧ r9=15) ∨
  (c9=9 ∧ c10=9 ∧
    ((r8=0 ∧ r9=18) ∨ (r8=1 ∧ r9=9) ∨ (r8=2 ∧ r9=0)))

def FiveOriginalTailCases (c9 c10 r8 r9 s8 s9 : Nat) : Prop :=
  (c9=6 ∧ c10=11 ∧ r8=1 ∧ r9=17 ∧ s8=1 ∧ s9=9) ∨
  (c9=6 ∧ c10=12 ∧ r8=1 ∧
    ((r9=17 ∧ s8=1 ∧ s9=9) ∨ (r9=18 ∧ s8=1 ∧ s9=10))) ∨
  (c9=8 ∧ c10=16 ∧ r8=2 ∧ r9=15 ∧ s8=2 ∧ s9=8) ∨
  (c9=9 ∧ c10=9 ∧
    ((r8=0 ∧ r9=18 ∧ s8=0 ∧ s9=9) ∨
     (r8=1 ∧ r9=9 ∧ s8=1 ∧ (s9=10 ∨ s9=11)) ∨
     (r8=2 ∧ r9=0 ∧ s8=2 ∧ s9=2)))

private theorem bit_cases (n : Nat) (hn : n<2) : n=0 ∨ n=1 := by
  omega

private theorem low_terminal_r_pairs
    (c9 c10 cr9 cr10 cr11 b8 b9 b10 br9 br10 br11
      d8 d9 d10 dr9 dr10 dr11 r8 r9 : Nat)
    (hc : (c9=6 ∧ (c10=11 ∨ c10=12)) ∨ (c9=8 ∧ c10=16))
    (hcr10 : cr10<2) (hcr11 : cr11<2)
    (hbr11 : br11<2) (hdr11 : dr11<2)
    (hCr9 : carry c9 cr10=cr9)
    (hCr10 : carry c10 cr11=cr10)
    (hB8 : b8=lowDigit 12 0+lowDigit 12 cr9)
    (hB9 : b9=lowDigit c9 1+lowDigit c9 cr10)
    (hB10 : b10=lowDigit c10 (carry c9 1)+lowDigit c10 cr11)
    (hBr9 : carry b9 br10=br9)
    (hBr10 : carry b10 br11=br10)
    (hD8 : d8=lowDigit b8 1+lowDigit b8 br9)
    (hD9 : d9=lowDigit b9 (carry b8 1)+lowDigit b9 br10)
    (hD10 : d10=lowDigit b10 (carry b9 (carry b8 1))+lowDigit b10 br11)
    (hDr9 : carry d9 dr10=dr9)
    (hDr10 : carry d10 dr11=dr10)
    (hR8 : r8=lowDigit d8 1+lowDigit d8 dr9)
    (hR9 : r9=lowDigit d9 (carry d8 1)+lowDigit d9 dr10) :
    FiveOriginalRPairs c9 c10 r8 r9 := by
  have hc9 : c9≤8 := by
    rcases hc with h | h <;> omega
  have hc10 : 10≤c10 ∧ c10≤16 := by
    rcases hc with ⟨_,h | h⟩ | ⟨_,h⟩ <;> omega
  have hcr9zero : cr9=0 := by
    unfold carry at hCr9
    omega
  have hcr10one : cr10=1 := by
    unfold carry at hCr10
    omega
  have hcr11cases := bit_cases cr11 hcr11
  have hbr11cases := bit_cases br11 hbr11
  have hdr11cases := bit_cases dr11 hdr11
  rw [hcr9zero] at hB8
  rw [hcr10one] at hB9
  rcases hc with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hcr11cases with rfl | rfl <;>
    rcases hbr11cases with rfl | rfl <;>
    rcases hdr11cases with rfl | rfl
  all_goals
    simp only [lowDigit,carry,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      at hB8 hB9 hB10
    subst b8 b9 b10
    simp only [carry,Nat.reduceAdd,Nat.reduceDiv] at hBr10
    subst br10
    simp only [carry,Nat.reduceAdd,Nat.reduceDiv] at hBr9
    subst br9
    simp only [lowDigit,carry,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      at hD8 hD9 hD10
    subst d8 d9 d10
    simp only [carry,Nat.reduceAdd,Nat.reduceDiv] at hDr10
    subst dr10
    simp only [carry,Nat.reduceAdd,Nat.reduceDiv] at hDr9
    subst dr9
    simp only [lowDigit,carry,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      at hR8 hR9
    subst r8 r9
    unfold FiveOriginalRPairs
    all_goals decide +kernel

private theorem nine_terminal_r_pairs
    (b8 b9 b10 br9 br10 br11 d8 d9 d10 dr9 dr10 dr11 r8 r9 : Nat)
    (hbr11 : br11<2) (hdr11 : dr11<2)
    (hB8 : b8=lowDigit 12 0+lowDigit 12 0)
    (hB9 : b9=lowDigit 9 1+lowDigit 9 0)
    (hB10 : b10=lowDigit 9 (carry 9 1)+lowDigit 9 0)
    (hBr9 : carry b9 br10=br9)
    (hBr10 : carry b10 br11=br10)
    (hD8 : d8=lowDigit b8 1+lowDigit b8 br9)
    (hD9 : d9=lowDigit b9 (carry b8 1)+lowDigit b9 br10)
    (hD10 : d10=lowDigit b10 (carry b9 (carry b8 1))+lowDigit b10 br11)
    (hDr9 : carry d9 dr10=dr9)
    (hDr10 : carry d10 dr11=dr10)
    (hR8 : r8=lowDigit d8 1+lowDigit d8 dr9)
    (hR9 : r9=lowDigit d9 (carry d8 1)+lowDigit d9 dr10) :
    FiveOriginalRPairs 9 9 r8 r9 := by
  have hb := bit_cases br11 hbr11
  have hd := bit_cases dr11 hdr11
  rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;>
    simp_all [FiveOriginalRPairs,lowDigit,carry] <;> omega

theorem five_original_r_pairs
    (c9 c10 cr9 cr10 cr11 b8 b9 b10 br9 br10 br11
      d8 d9 d10 dr9 dr10 dr11 r8 r9 : Nat)
    (hc : (c9=6 ∧ (c10=11 ∨ c10=12)) ∨ (c9=8 ∧ c10=16) ∨
      (c9=9 ∧ c10=9))
    (hnine : c9=9 → cr9=0 ∧ cr10=0 ∧ cr11=0)
    (hcr10 : cr10<2) (hcr11 : cr11<2)
    (hbr11 : br11<2) (hdr11 : dr11<2)
    (hCr9 : carry c9 cr10=cr9)
    (hCr10 : carry c10 cr11=cr10)
    (hB8 : b8=lowDigit 12 0+lowDigit 12 cr9)
    (hB9 : b9=lowDigit c9 1+lowDigit c9 cr10)
    (hB10 : b10=lowDigit c10 (carry c9 1)+lowDigit c10 cr11)
    (hBr9 : carry b9 br10=br9)
    (hBr10 : carry b10 br11=br10)
    (hD8 : d8=lowDigit b8 1+lowDigit b8 br9)
    (hD9 : d9=lowDigit b9 (carry b8 1)+lowDigit b9 br10)
    (hD10 : d10=lowDigit b10 (carry b9 (carry b8 1))+lowDigit b10 br11)
    (hDr9 : carry d9 dr10=dr9)
    (hDr10 : carry d10 dr11=dr10)
    (hR8 : r8=lowDigit d8 1+lowDigit d8 dr9)
    (hR9 : r9=lowDigit d9 (carry d8 1)+lowDigit d9 dr10) :
    FiveOriginalRPairs c9 c10 r8 r9 := by
  rcases hc with hlow | hmid | hn
  · exact low_terminal_r_pairs c9 c10 cr9 cr10 cr11 b8 b9 b10 br9 br10 br11
      d8 d9 d10 dr9 dr10 dr11 r8 r9 (Or.inl hlow)
      hcr10 hcr11 hbr11 hdr11 hCr9 hCr10 hB8 hB9 hB10 hBr9 hBr10
      hD8 hD9 hD10 hDr9 hDr10 hR8 hR9
  · exact low_terminal_r_pairs c9 c10 cr9 cr10 cr11 b8 b9 b10 br9 br10 br11
      d8 d9 d10 dr9 dr10 dr11 r8 r9 (Or.inr hmid)
      hcr10 hcr11 hbr11 hdr11 hCr9 hCr10 hB8 hB9 hB10 hBr9 hBr10
      hD8 hD9 hD10 hDr9 hDr10 hR8 hR9
  · obtain ⟨h9,h10⟩ := hn
    obtain ⟨hcr9,hcr10zero,hcr11zero⟩ := hnine h9
    subst c9 c10 cr9 cr10 cr11
    exact nine_terminal_r_pairs b8 b9 b10 br9 br10 br11
      d8 d9 d10 dr9 dr10 dr11 r8 r9 hbr11 hdr11
      hB8 hB9 hB10 hBr9 hBr10 hD8 hD9 hD10 hDr9 hDr10 hR8 hR9

theorem five_original_tail_outputs
    (c9 c10 r8 r9 rr8 rr9 rr10 s8 s9 : Nat)
    (hrr10 : rr10<2) (hc : FiveOriginalRPairs c9 c10 r8 r9)
    (hRr8 : carry r8 rr9=rr8)
    (hRr9 : carry r9 rr10=rr9)
    (hS8 : s8=lowDigit r8 0+lowDigit 0 rr8)
    (hS9 : s9=lowDigit r9 (carry r8 0)+lowDigit r8 rr9) :
    FiveOriginalTailCases c9 c10 r8 r9 s8 s9 := by
  have hr := bit_cases rr10 hrr10
  rcases hc with ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl | rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  all_goals
    rcases hr with rfl | rfl
  all_goals
    simp only [carry,Nat.reduceAdd,Nat.reduceDiv] at hRr9
    subst rr9
    simp only [carry,Nat.reduceAdd,Nat.reduceDiv] at hRr8
    subst rr8
    simp only [lowDigit,carry,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      at hS8 hS9
    subst s8 s9
    unfold FiveOriginalTailCases
    all_goals decide +kernel

#print axioms five_original_r_pairs
#print axioms five_original_tail_outputs
end Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextScalar
