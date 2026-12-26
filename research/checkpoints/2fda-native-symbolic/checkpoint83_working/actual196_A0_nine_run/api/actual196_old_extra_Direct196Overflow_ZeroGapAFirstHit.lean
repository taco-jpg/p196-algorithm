import P196.Direct196Overflow.ZeroGapAFull
import P196.PaperEvenProfiles.Main

/-! First-hit use of the complete A classification.
The parity-to-palindrome theorem is reused from PaperEvenProfiles.
An actual positive-time fully even profile with outer coefficient>10
cannot be a nonpalindromic image: such an image would need overflow,
whose first paired coefficient is at most10. This removes the zero-filled
complete-A branch only under the explicit no-earlier-palindrome premise. -/
namespace Direct196Overflow.ZeroGapAFirstHit
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open NormalizationBridge SevenColumnProjection
set_option Elab.async false

/-- An actual fully even image with large outer pair is already palindromic.
The existence of its actual ordinary predecessor is essential. -/
theorem actual_even_high_head_palindrome (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hcan : Canonical (orbit 196 t) d L)
    (heven : PaperEvenProfiles.AllEven (columnSum d L) L)
    (hhead : 10 < columnSum d L 0) :
    Palindrome (orbit 196 t) := by
  by_cases hpal : Palindrome (orbit 196 t)
  · exact hpal
  · exfalso
    obtain ⟨e,K,he,hW,hcols⟩ :=
      ZeroGapASecondActual.previous_columns t L d ht hcan
    let q := columnSum e K
    have ha : Admissible K q := canonical_admissible _ _ _ he
    have htime : (t - 1) + 1 = t := by omega
    have hnot : ¬ Palindrome (Lychrel196.step (orbit 196 (t - 1))) := by
      change ¬ Palindrome (orbit 196 ((t - 1) + 1))
      rw [htime]
      exact hpal
    have hprofile : PaperEvenProfiles.EvenProfile
        (Lychrel196.step (orbit 196 (t - 1))) := by
      change PaperEvenProfiles.EvenProfile (orbit 196 ((t - 1) + 1))
      rw [htime]
      exact ⟨d,L,hcan,heven⟩
    have hc : DecimalDigits.carry q K = 1 :=
      (PaperEvenProfiles.nonpal_even_predecessor
        (orbit 196 (t - 1)) e K he hnot hprofile).1
    have hout := folded_emission_overflow q K 0 ha.1 hc
    have hc0 : DecimalDigits.carry q 0 = 0 := rfl
    simp only [Nat.sub_zero, extended, Nat.lt_irrefl, if_false,
      hc, hc0, Nat.add_zero] at hout
    have hzero : nextColumns q K 0 = columnSum d L 0 := hcols 0 hcan.1
    rw [hzero] at hout
    have hmod : q 0 % 10 < 10 := Nat.mod_lt _ (by decide)
    omega

/-- The zero-filled complete A second predecessor is an actual earlier
palindrome whenever it occurs at positive ordinary time. -/
theorem zeroFourteen_actual_palindrome (t m : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hcan : Canonical (orbit 196 t) d (m + 5))
    (hp : wordPrefix (columnSum d (m + 5)) (m + 5) =
      ZeroGapAFull.zeroFourteen m) :
    Palindrome (orbit 196 t) := by
  have hlen : (ZeroGapAFull.zeroFourteen m).length = m + 5 := by
    simp only [ZeroGapAFull.zeroFourteen, List.length_cons,
      List.length_append, List.length_replicate, List.length_nil] <;> omega
  have hlist : ∀ v ∈ ZeroGapAFull.zeroFourteen m, v % 2 = 0 := by
    intro v hv
    simp only [ZeroGapAFull.zeroFourteen, List.mem_cons, List.mem_append,
      List.mem_replicate, List.not_mem_nil, or_false] at hv
    omega
  have heven : PaperEvenProfiles.AllEven (columnSum d (m + 5)) (m + 5) := by
    intro i hi
    have hiw : i < (ZeroGapAFull.zeroFourteen m).length := by omega
    have hv : (ZeroGapAFull.zeroFourteen m)[i] % 2 = 0 :=
      hlist _ (List.mem_of_getElem (rfl :
        (ZeroGapAFull.zeroFourteen m)[i] = (ZeroGapAFull.zeroFourteen m)[i]))
    have hread := ZeroGapBWhole.prefix_value (columnSum d (m + 5))
      (m + 5) (ZeroGapAFull.zeroFourteen m) hp i hi
    rw [hread]
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw] using hv
  have hzero : columnSum d (m + 5) 0 = 14 := by
    simpa [ZeroGapAFull.zeroFourteen] using
      ZeroGapBWhole.prefix_value (columnSum d (m + 5)) (m + 5)
        (ZeroGapAFull.zeroFourteen m) hp 0 (by omega)
  exact actual_even_high_head_palindrome t (m + 5) d ht hcan heven (by omega)

/-- Under the explicit first-hit premise, complete A can only use the
nine-filled second predecessor, with odd gap length and its exact ordinary
preceding value. All canonical time/width and actual carry fields survive. -/
theorem first_hit_full_A_nine (t m : Nat) (d : Nat → Nat)
    (ht : 102 ≤ t) (hm : 1 ≤ m)
    (hcan : Canonical (orbit 196 t) d (m + 6))
    (hp : wordPrefix (columnSum d (m + 6)) (m + 5) = ZeroGapA.target m 0)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) :
    m % 2 = 1 ∧ ∃ f : Nat → Nat,
      Canonical (orbit 196 (t - 2)) f (m + 5) ∧
      DecimalDigits.carry (columnSum f (m + 5)) (m + 5) = 1 ∧
      wordPrefix (columnSum f (m + 5)) (m + 5) = ZeroGapAFull.nineFourteen m ∧
      orbit 196 (t - 1) = 155 * 10 ^ (m + 3) + 54 := by
  obtain ⟨f,hf,hcarry,hcases⟩ :=
    ZeroGapAFull.actual196_full_previous_values t m d ht hm hcan hp
  rcases hcases with ⟨hzero,hvalue⟩ | ⟨hodd,hnine,hvalue⟩
  · have hpal := zeroFourteen_actual_palindrome (t - 2) m f (by omega) hf hzero
    exact False.elim ((hfirst (t - 2) (by omega)) hpal)
  · exact ⟨hodd,f,hf,hcarry,hnine,hvalue⟩

#print axioms actual_even_high_head_palindrome
#print axioms zeroFourteen_actual_palindrome
#print axioms first_hit_full_A_nine
end Direct196Overflow.ZeroGapAFirstHit
