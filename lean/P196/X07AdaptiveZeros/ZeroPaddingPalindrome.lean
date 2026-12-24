import P196.X07AdaptiveZeros.ZeroPadding
import P196.PaperSharpReserves.Ordinary

/-! Symmetric zero insertion cannot turn an old safe predecessor into a
palindrome predecessor. Every old coefficient remains in the padded row,
and the first coefficient stays at the same outer position. The ordinary
numeric consequence reuses the existing exact BadWord criterion. -/
namespace X07AdaptiveZeros.ZeroPaddingPalindrome

open DecimalDigits FoldedDecimal ZeroPadding

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem coefficient_retained (q : Nat → Nat) (L p d i : Nat)
    (hsep : 2*p≤L) (hi : i<L) :
    ∃ j, j<L+2*d ∧ symmetricPad q L p d j=q i := by
  by_cases hlow : i<p
  · exact ⟨i,by omega,pad_low q L p d i hsep hlow⟩
  by_cases hmid : i<L-p
  · exact ⟨i+d,by omega,pad_middle q L p d i hsep (by omega) hmid⟩
  · exact ⟨i+2*d,by omega,pad_high q L p d i hsep (by omega)⟩

theorem badWord_of_padding (q : Nat → Nat) (L p d : Nat)
    (hp : 1≤p) (hsep : 2*p≤L)
    (hbad : BadWord (L+2*d) (symmetricPad q L p d)) :
    BadWord L q := by
  rcases hbad with hsmall | ⟨houter,hexceptional⟩
  · left
    intro i hi
    obtain ⟨j,hj,he⟩ := coefficient_retained q L p d i hsep hi
    simpa only [he] using hsmall j hj
  · right
    refine ⟨?_,?_⟩
    · simpa only [pad_low q L p d 0 hsep (by omega)] using houter
    · intro i hi
      obtain ⟨j,hj,he⟩ := coefficient_retained q L p d i hsep hi
      simpa only [he] using hexceptional j hj

/-- Both representations are actual canonical numerals. Their next
ordinary steps use the unchanged decimal map, not a separate transducer. -/
theorem step_nonpal_of_padding (n padded : Nat) (a b q : Nat → Nat)
    (L p d : Nat) (hp : 1≤p) (hsep : 2*p≤L)
    (ha : Canonical n a L)
    (hb : Canonical padded b (L+2*d))
    (hqa : ∀ i, i<L → columnSum a L i=q i)
    (hqb : ∀ i, i<L+2*d →
      columnSum b (L+2*d) i=symmetricPad q L p d i)
    (hnonpal : ¬Lychrel196.Palindrome (Lychrel196.step n)) :
    ¬Lychrel196.Palindrome (Lychrel196.step padded) := by
  intro hpal
  apply hnonpal
  apply (PaperSharpReserves.ordinary_palindrome_iff n a q L ha hqa).mpr
  apply badWord_of_padding q L p d hp hsep
  exact (PaperSharpReserves.ordinary_palindrome_iff padded b
    (symmetricPad q L p d) (L+2*d) hb hqb).mp hpal

#print axioms badWord_of_padding
#print axioms step_nonpal_of_padding

end X07AdaptiveZeros.ZeroPaddingPalindrome
