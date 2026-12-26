import P196.Agent104P620Witness.PalindromeBridge

namespace SevenColumnKernel.PalindromeBridge
open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! Exact imported statements for established dependency artifact interoperability only. Zero new mathematical endpoint credit. -/

example {n : Nat} {d e : Nat → Nat} {L W : Nat}
    (hd : Canonical n d L) (he : Canonical n e W) :
    L = W ∧ ∀ i, i < L → d i = e i := by
  exact @SevenColumnKernel.PalindromeBridge.canonical_unique n d e L W hd he

#print axioms SevenColumnKernel.PalindromeBridge.canonical_unique

example
    {n P L W : Nat} {d e : Nat → Nat}
    (hsource : Canonical n d L) (htarget : Canonical P e W)
    (hstep : step n = P) (hlead : 1 < e (W - 1)) :
    carry (columnSum d L) L = 0 := by
  exact @SevenColumnKernel.PalindromeBridge.no_overflow_of_target_leading_gt_one n P L W d e hsource htarget hstep hlead

#print axioms SevenColumnKernel.PalindromeBridge.no_overflow_of_target_leading_gt_one

example
    {n P L W : Nat} {d e : Nat → Nat}
    (hsource : Canonical n d L) (htarget : Canonical P e W)
    (hstep : step n = P) (hpal : Palindrome P)
    (hlead : 1 < e (W - 1)) :
    L = W ∧
      (∀ i, i ≤ L → carry (columnSum d L) i = 0) ∧
      (∀ i, i < L → columnSum d L i = e i) ∧
      (∀ i, i < L → columnSum d L i ≤ 9) := by
  exact @SevenColumnKernel.PalindromeBridge.canonical_last_step n P L W d e hsource htarget hstep hpal hlead

#print axioms SevenColumnKernel.PalindromeBridge.canonical_last_step

example
    {n P W : Nat} {e : Nat → Nat}
    (hn : 0 < n) (htarget : Canonical P e W)
    (hstep : step n = P) (hpal : Palindrome P)
    (hlead : 1 < e (W - 1)) :
    ∃ d, Canonical n d W ∧
      (∀ i, i ≤ W → carry (columnSum d W) i = 0) ∧
      (∀ i, i < W → columnSum d W i = e i) ∧
      (∀ i, i < W → columnSum d W i ≤ 9) := by
  exact @SevenColumnKernel.PalindromeBridge.numeric_last_step n P W e hn htarget hstep hpal hlead

#print axioms SevenColumnKernel.PalindromeBridge.numeric_last_step

example
    {n P : Nat} (hn : 0 < n) (hstep : step n = P)
    (hP : PalindromeStarts739 P) :
    ∃ d e W, Canonical n d W ∧ Canonical P e W ∧ 3 ≤ W ∧
      (∀ i, i ≤ W → carry (columnSum d W) i = 0) ∧
      (∀ i, i < W → columnSum d W i = e i) ∧
      columnSum d W 0 = 7 ∧ columnSum d W 1 = 3 ∧
      columnSum d W 2 = 9 := by
  exact @SevenColumnKernel.PalindromeBridge.predecessor_of_739_palindrome n P hn hstep hP

#print axioms SevenColumnKernel.PalindromeBridge.predecessor_of_739_palindrome

example
    (Target : Nat → Prop) (B : Nat) (hB : B ≤ 100)
    (hpal : ∀ P, Target P → Palindrome P)
    (hdepth : ∀ A P t, 0 < A → Target P → orbit A t = P → t ≤ B) :
    ∀ t, ¬ Target (orbit 196 t) := by
  exact @SevenColumnKernel.PalindromeBridge.no_196_target_of_ancestry_bound Target B hB hpal hdepth

#print axioms SevenColumnKernel.PalindromeBridge.no_196_target_of_ancestry_bound

example
    (hdepth : ∀ A P t, 0 < A → PalindromeStarts739 P →
      orbit A t = P → t ≤ 39) :
    ∀ t, ¬ PalindromeStarts739 (orbit 196 t) := by
  exact @SevenColumnKernel.PalindromeBridge.no_196_739_palindrome_of_ancestry_bound39 hdepth

#print axioms SevenColumnKernel.PalindromeBridge.no_196_739_palindrome_of_ancestry_bound39

end SevenColumnKernel.PalindromeBridge
