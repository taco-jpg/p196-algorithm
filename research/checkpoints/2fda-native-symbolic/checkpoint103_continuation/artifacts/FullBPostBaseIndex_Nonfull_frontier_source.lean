import P196.Actual196FullBExclusion
import P196.Actual196LateFirstHit

/-! Specialize the existing exhaustive late first-hit interface by removing
only complete B. Every retained witness and coefficient condition stays
on the same actual row. This does not exclude the remaining cases. -/
namespace Actual196LateNonfullBFrontier

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Overflow Direct196Nongrowth.FirstHitReduction

set_option autoImplicit false
set_option Elab.async false

def NonfullB (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ m, 4≤m ∧ 2*m+8≤L ∧
    wordPrefix (columnSum d L) (m+4)=ZeroGapB.target m 11 ∧
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t-1)) e L ∧
      carry (columnSum e L) L=0 ∧
      wordPrefix (columnSum e L) (m+4)=ZeroGapB.source m

theorem remaining_B_nonfull (t L : Nat) (d : Nat → Nat)
    (ht : 105≤t) (hd : Canonical (orbit 196 t) d L)
    (hB : RemainingB t L d) : NonfullB t L d := by
  obtain ⟨m,hm,_hfit,hprefix,e,he,hcarry,hsource,hwidth⟩ := hB
  rcases hwidth with hfull | hnonfull
  · exact False.elim
      (Actual196FullBExclusion.actual_full_B_impossible t L m d
        ht hm hfull.1 hd hprefix)
  · exact ⟨m,hm,hnonfull,hprefix,e,he,hcarry,hsource⟩

theorem late_first_hit_has_nooverflow_or_nonfull_B
    (t L : Nat) (d : Nat → Nat)
    (ht : 129≤t) (hd : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s≤t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t+1))) :
    (carry (columnSum d L) L=0 ∧
      ∀ i, i<L → columnSum d L i≤9) ∨
    (carry (columnSum d L) L=1 ∧ NonfullB t L d) := by
  rcases Actual196LateFirstHit.late_first_hit_has_B_or_nooverflow
    t L d ht hd hfirst hpal with hzero | hone
  · exact Or.inl hzero
  · exact Or.inr ⟨hone.1,remaining_B_nonfull t L d (by omega) hd hone.2⟩

/-- Failure of the original conjecture is equivalent to a retained
late first-hit record in one of these two still-open cases. -/
theorem not_conjecture_iff_late_nooverflow_or_nonfull_B :
    (¬ Decimal196Conjecture) ↔
      ∃ (t L : Nat) (d : Nat → Nat),
        129≤t ∧ Canonical (orbit 196 t) d L ∧
        (∀ s, s≤t → ¬ Palindrome (orbit 196 s)) ∧
        Palindrome (orbit 196 (t+1)) ∧
        ((carry (columnSum d L) L=0 ∧
          ∀ i, i<L → columnSum d L i≤9) ∨
         (carry (columnSum d L) L=1 ∧ NonfullB t L d)) := by
  constructor
  · intro hnot
    obtain ⟨t,L,d,ht,hd,hfirst,hpal,hcases⟩ :=
      Actual196LateFirstHit.not_conjecture_iff_late_B_or_nooverflow.mp hnot
    refine ⟨t,L,d,ht,hd,hfirst,hpal,?_⟩
    rcases hcases with hzero | hone
    · exact Or.inl hzero
    · exact Or.inr ⟨hone.1,remaining_B_nonfull t L d (by omega) hd hone.2⟩
  · rintro ⟨t,_L,_d,_ht,_hd,_hfirst,hpal,_cases⟩ hconjecture
    exact hconjecture (t+1) hpal

#print axioms remaining_B_nonfull
#print axioms late_first_hit_has_nooverflow_or_nonfull_B
#print axioms not_conjecture_iff_late_nooverflow_or_nonfull_B

end Actual196LateNonfullBFrontier
