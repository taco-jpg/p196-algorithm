import P196.DigitCarry.Charges.Saturation.Residues
import P196.Bands.SaturatedEightCycle.CertificateCharge

/-! Literal mirrored pairwords carrying the three modular center charges. -/
namespace PaperChargeSaturation

open Agent2Exterior PaperMod11

def sourceHalf (E : List Nat) (padding u v r : Nat) : List Nat :=
  E ++ List.replicate padding 0 ++ [u,v,2*r]

def sourceWord (E : List Nat) (padding u v r : Nat) : List Nat :=
  folded (sourceHalf E padding u v r) []

def oddTail (L : List Nat) (u v r : Nat) : List Nat :=
  folded (L ++ [18-u,18-v]) [18-2*r]

def targetWord (E : List Nat) (padding u v r : Nat) : List Nat :=
  oddTail (E ++ List.replicate padding 18) u v r

def sourceMass (E : List Nat) (u v r : Nat) : Int :=
  E.sum + (u : Int) + v + 2*r

def targetMass (E : List Nat) (padding u v r : Nat) : Int :=
  E.sum + 18*(padding : Int) + 45 - (u : Int) - v - r

theorem source_word_mass (E : List Nat) (padding u v r : Nat) :
    ((sourceWord E padding u v r).sum : Int) = 2 * sourceMass E u v r := by
  simp [sourceWord, sourceHalf, folded, sourceMass,
    Agent110.CertificateBudget.sum_replicate, Int.mul_add]
  omega

theorem target_word_mass (E : List Nat) (padding u v r : Nat)
    (hu : u ≤ 18) (hv : v ≤ 18) (hr : r ≤ 2) :
    ((targetWord E padding u v r).sum : Int) = 2 * targetMass E padding u v r := by
  simp [targetWord, oddTail, folded, targetMass,
    Agent110.CertificateBudget.sum_replicate]
  omega

theorem odd_tail_charge (L : List Nat) (u v r : Nat)
    (hu : u ≤ 18) (hv : v ≤ 18) (hr : r ≤ 2) :
    alternatingSum (oddTail L u v r) = alternatingSum (oddTail L 0 0 0) -
      paritySign L.length * (2*(u : Int)-2*v+2*r) := by
  unfold oddTail
  rw [folded_odd _ _ (by simp), folded_odd _ _ (by simp)]
  simp only [alternatingSum_append, List.length_append, paritySign_add]
  rcases paritySign_cases L.length with h | h <;>
    simp [h, alternatingSum, paritySign] <;> omega

theorem target_word_charge (E : List Nat) (padding u v r : Nat)
    (hu : u ≤ 18) (hv : v ≤ 18) (hr : r ≤ 2) :
    alternatingSum (targetWord E padding u v r) =
      alternatingSum (targetWord E padding 0 0 0) -
      paritySign (E.length + padding) * (2*(u : Int)-2*v+2*r) := by
  have h := odd_tail_charge (E ++ List.replicate padding 18) u v r hu hv hr
  rw [List.length_append, List.length_replicate] at h
  exact h

theorem source_word_length (E : List Nat) (padding u v r : Nat) :
    (sourceWord E padding u v r).length = 2*(E.length + padding + 3) := by
  simp [sourceWord,sourceHalf,folded]
  omega

theorem target_word_length (E : List Nat) (padding u v r : Nat) :
    (targetWord E padding u v r).length = 2*(E.length + padding + 2)+1 := by
  simp [targetWord,oddTail,folded]
  omega

theorem mirrored_words (E F : List Nat) (padding u v r : Nat) :
    (sourceWord E padding u v r).reverse = sourceWord E padding u v r ∧
      (targetWord F padding u v r).reverse = targetWord F padding u v r := by
  simp [sourceWord,targetWord,oddTail,folded,List.reverse_append,List.append_assoc]

theorem legal_words (E F : List Nat) (padding u v r : Nat)
    (hE : ∀ x ∈ E, x ≤ 18) (hF : ∀ x ∈ F, x ≤ 18)
    (hu : u ≤ 18) (hv : v ≤ 18) (hr : r ≤ 2) :
    (∀ x ∈ sourceWord E padding u v r, x ≤ 18) ∧
      (∀ x ∈ targetWord F padding u v r, x ≤ 18) ∧ (18-2*r)%2=0 := by
  have hfold (H C : List Nat) (hH : ∀ x ∈ H, x ≤ 18)
      (hC : ∀ x ∈ C, x ≤ 18) : ∀ x ∈ folded H C, x ≤ 18 := by
    intro x hx
    simp only [folded,List.mem_append,List.mem_reverse] at hx
    rcases hx with (h | h) | h
    · exact hH x h
    · exact hC x h
    · exact hH x h
  have hsource : ∀ x ∈ sourceHalf E padding u v r, x ≤ 18 := by
    intro x hx
    simp only [sourceHalf,List.mem_append] at hx
    rcases hx with (h | h) | h
    · exact hE x h
    · have hh := (List.mem_replicate.mp h).2
      omega
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with h | h | h <;> omega
  have htarget : ∀ x ∈ (F ++ List.replicate padding 18) ++ [18-u,18-v], x ≤ 18 := by
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (h | h) | h
    · exact hF x h
    · have hh := (List.mem_replicate.mp h).2
      omega
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with h | h <;> omega
  refine ⟨hfold _ [] hsource (by intro x hx; simp at hx),hfold _ _ htarget ?_,by omega⟩
  intro x hx
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
  omega

end PaperChargeSaturation
