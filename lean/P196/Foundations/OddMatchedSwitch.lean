import P196.Foundations.LychrelDigitSums

/-! A global, original-physical-carry obstruction to changing from
odd matched pair-color to even-or-nine color on a flat clock.
This is not a general phase-color or Lychrel existence theorem. -/
namespace OddMatchedSwitch
open DecimalDigits FoldedDecimal Lychrel196

/-- If the two outgoing carries agree, an odd input label cannot
emit the odd label nine when the two inward carries disagree. -/
theorem equal_inward_of_odd_matched
    (q l h : Nat) (hl : l ≤ 1) (hh : h ≤ 1)
    (hq : q % 2 = 1)
    (hm : (q+l)/10 = (q+h)/10)
    (hout : ((q+l)%10+(q+h)%10)%2 = 1 →
        (q+l)%10+(q+h)%10 = 9) :
    l = h := by
  by_cases he : l = h
  · exact he
  · have hs : l+h=1 := by omega
    have hp : ((q+l)%10+(q+h)%10)%2=1 := by omega
    have hz := hout hp
    omega

/-- Actual no-overflow transition out of odd/matched ordinary labels
into a row whose only possible odd ordinary label is nine requires
all source labels to be low. The true center is included. -/
theorem all_low_of_flat_color_switch
    (L : Nat) (q : Nat → Nat) (hAd : Admissible L q)
    (hc : carry q L = 0)
    (hone : ∀ i, i < L/2 →
       q i % 2 = 1 ∧ carry q (i+1) = carry q (L-i))
    (hzero : ∀ i, i < L/2 →
       (nextColumns q L i)%2 = 1 → nextColumns q L i = 9) :
    ∀ i, i < L → q i ≤ 9 := by
  have hb := carry_bounded q L hAd.2.2.1
  have hsym := hAd.2.2.2.1
  have he : ∀ i, i < L/2 →
      carry q i = carry q (L-1-i) := by
    intro i hi
    have hiL : i < L := by omega
    have ht := folded_carry_transition q L i hiL hsym
    have hm := (hone i hi).2
    rw [ht.1, ht.2] at hm
    apply equal_inward_of_odd_matched (q i)
    · exact hb i (by omega)
    · exact hb (L-1-i) (by omega)
    · exact (hone i hi).1
    · exact hm
    · simpa only [folded_emission_no_overflow q L i hiL hsym hc]
        using hzero i hi
  have hz : ∀ i, i ≤ L/2 →
      carry q i = 0 ∧ carry q (L-i)=0 := by
    intro i
    induction i with
    | zero =>
      intro _
      simp [carry, hc]
    | succ i ih =>
      intro hi
      have hi' : i < L/2 := by omega
      have hprev := ih (by omega)
      constructor
      · rw [(hone i hi').2]
        exact hprev.2
      · have hind : L-(i+1)=L-1-i := by omega
        rw [hind, ← he i hi']
        exact hprev.1
  have hlow : ∀ i, i < L/2 → q i ≤ 9 := by
    intro i hi
    have ht := (folded_carry_transition q L i (by omega) hsym).1
    have h1 := (hz i (by omega)).1
    have h2 := (hz (i+1) (by omega)).1
    omega
  intro i hi
  by_cases hf : i < L/2
  · exact hlow i hf
  · by_cases hb' : L-1-i < L/2
    · rw [hsym i hi]
      exact hlow _ hb'
    · have hm : i=L/2 := by omega
      have hw : L-i=i+1 := by omega
      have hi0 : carry q i=0 := (hz i (by omega)).1
      have hi1 : carry q (i+1)=0 := by
        rw [← hw]
        exact (hz i (by omega)).2
      have ht : carry q (i+1) = (q i+carry q i)/10 := rfl
      omega

theorem bad_of_flat_color_switch
    (L : Nat) (q : Nat → Nat) (hAd : Admissible L q)
    (hc : carry q L = 0)
    (hone : ∀ i, i < L/2 →
       q i % 2 = 1 ∧ carry q (i+1) = carry q (L-i))
    (hzero : ∀ i, i < L/2 →
       (nextColumns q L i)%2 = 1 → nextColumns q L i = 9) :
    BadWord L q :=
  Or.inl (all_low_of_flat_color_switch L q hAd hc hone hzero)

theorem numeric_palindrome_of_flat_color_switch
    (n : Nat) (d : Nat → Nat) (L : Nat) (hcan : Canonical n d L)
    (hc : carry (columnSum d L) L = 0)
    (hone : ∀ i, i < L/2 →
       columnSum d L i % 2 = 1 ∧
       carry (columnSum d L) (i+1) = carry (columnSum d L) (L-i))
    (hzero : ∀ i, i < L/2 →
       (nextColumns (columnSum d L) L i)%2 = 1 →
          nextColumns (columnSum d L) L i = 9) :
    Palindrome (step n) := by
  have hall := all_low_of_flat_color_switch L (columnSum d L)
    (NormalizationBridge.canonical_admissible n d L hcan) hc hone hzero
  rcases hcan with ⟨hL, hd, hlead, hv⟩
  rw [← hv]
  exact (step_palindrome_iff_no_overflow d L hL hd hlead hc).mpr hall

#print axioms equal_inward_of_odd_matched
#print axioms all_low_of_flat_color_switch
#print axioms bad_of_flat_color_switch
#print axioms numeric_palindrome_of_flat_color_switch

end OddMatchedSwitch
