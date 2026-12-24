import P196.Dynamics.RepunitQuotients.PalindromicSources.Source
import P196.Dynamics.RepunitQuotients.Predecessors.Main

/-! Every member of the unrestricted counter-list source family has its actual
full quotient width and the necessary doubling prefix. -/

namespace PaperX07PalindromicSources

open Agent120.Neutral LatticeBand PaperX07Renewal
open X07GuardBridge PaperX07Predecessors DecimalQuantitativeMass

theorem middle_head (counts : List Nat) (hne : counts ≠ []) :
    (counts.flatMap digitBlock).head? = some 7 := by
  cases counts with
  | nil => contradiction
  | cons a cs => simp [List.flatMap_cons, digitBlock]

theorem middle_last (counts : List Nat) (hne : counts ≠ []) :
    (counts.flatMap digitBlock).getLast? = some 0 := by
  have hd (a : Nat) : (digitBlock a).getLast? = some 0 := by
    unfold digitBlock
    rw [List.getLast?_append, List.getLast?_append]
    rfl
  induction counts with
  | nil => contradiction
  | cons a cs ih =>
    cases cs with
    | nil => simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using hd a
    | cons b cs =>
      rw [List.flatMap_cons, List.getLast?_append, ih (by simp)]
      rfl

theorem source_blocks (counts : List Nat) (hne : counts ≠ []) :
    val 10 (sourceA counts) % 10000 = 7007 + 10 * adjustA counts + 100 * adjustB counts ∧
    val 10 (sourceA counts) / 10 ^ (width counts - 4) =
      10 * (2 + adjustB counts) + 100 * (5 + adjustA counts) := by
  have ha := (adjustment_bounds counts).1
  have hb := (adjustment_bounds counts).2.1
  constructor
  · obtain ⟨tail, htail⟩ := List.head?_eq_some_iff.mp (middle_head counts hne)
    have hs : sourceA counts = [7, adjustA counts, adjustB counts, 7] ++
        (tail ++ [2 + adjustB counts, 5 + adjustA counts, 0]) := by
      simp [sourceA, rawA, htail]
    rw [hs, val_append]
    simp only [val_cons, val_nil, Nat.mul_zero, Nat.add_zero,
      List.length_cons, List.length_nil, Nat.reduceAdd, show 10 ^ 4 = 10000 by decide]
    omega
  · let mid := counts.flatMap digitBlock
    let front := [7, adjustA counts, adjustB counts] ++ mid.take (mid.length - 1)
    have hmid : mid.take (mid.length - 1) ++ [0] = mid := by
      have he := List.take_append_getLast? mid
      simpa only [mid, middle_last counts hne, Option.toList_some] using he
    have hs : sourceA counts = front ++ [0, 2 + adjustB counts, 5 + adjustA counts, 0] := by
      unfold sourceA rawA
      calc
        _ = [7, adjustA counts, adjustB counts] ++ (mid.take (mid.length - 1) ++ [0]) ++
            [2 + adjustB counts, 5 + adjustA counts, 0] :=
          congrArg (fun w => [7, adjustA counts, adjustB counts] ++ w ++
            [2 + adjustB counts, 5 + adjustA counts, 0]) hmid.symm
        _ = _ := by simp [front, List.append_assoc]
    have hl : front.length = width counts - 4 := by
      have h := sourceA_length counts
      rw [hs, List.length_append] at h
      simp only [List.length_cons, List.length_nil] at h
      omega
    have hf : ∀ d ∈ front, d < 10 := by
      intro d hd
      apply sourceA_bounded counts d
      rw [hs]
      exact List.mem_append_left _ hd
    have hv : val 10 front < 10 ^ front.length := by
      have h := comp_value front hf
      omega
    rw [hs, val_append, ← hl, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt hv, Nat.zero_add]
    simp only [val_cons, val_nil, Nat.mul_zero, Nat.add_zero]
    omega

theorem quotient_length (counts : List Nat) (hne : counts ≠ []) :
    decimalLength (quotient counts) = width counts := by
  have hw := width_ge counts hne
  have hq := source_guard counts
  have hlen := guarded_digit_bounds (width counts) (quotient counts) hq
  have hblock := (source_blocks counts hne).2
  have ha := (adjustment_bounds counts).1
  have hb := (adjustment_bounds counts).2.1
  have hd : 0 < 10 ^ (width counts - 4) := Nat.pow_pos (by decide)
  have hA : val 10 (sourceA counts) < 10 ^ (width counts - 1) := by
    have hdiv : val 10 (sourceA counts) / 10 ^ (width counts - 4) < 1000 := by omega
    have hlt := (Nat.div_lt_iff_lt_mul hd).mp hdiv
    have hp : 10 ^ (width counts - 1) = 1000 * 10 ^ (width counts - 4) := by
      rw [show width counts - 1 = (width counts - 4) + 3 by omega, Nat.pow_add]
      simp [Nat.mul_comm]
    omega
  have hp : 10 ^ width counts = 10 * 10 ^ (width counts - 1) := by
    rw [show width counts = (width counts - 1) + 1 by omega, Nat.pow_succ]
    simp [Nat.mul_comm, show width counts - 1 + 1 - 1 = width counts - 1 by omega]
  have hlo : 10 ^ (width counts - 1) ≤ quotient counts := by
    unfold quotient
    rw [hp]
    omega
  by_cases he : decimalLength (quotient counts) = width counts
  · exact he
  · have hle : decimalLength (quotient counts) ≤ width counts - 1 := by omega
    have he := Nat.pow_le_pow_right (by decide : 0 < 10) hle
    omega

theorem quotient_complement (counts : List Nat) (hne : counts ≠ []) :
    complementOf (quotient counts) = val 10 (sourceA counts) := by
  unfold complementOf
  rw [quotient_length counts hne]
  have hv := source_complement_value counts
  unfold quotient
  omega

theorem source_prefix (counts : List Nat) (hne : counts ≠ []) :
    prefixOf (quotient counts) = doubling := by
  have ha := (adjustment_bounds counts).1
  have hb := (adjustment_bounds counts).2.1
  obtain ⟨hl, hh⟩ := source_blocks counts hne
  unfold prefixOf outer
  rw [quotient_length counts hne, quotient_complement counts hne, hl, hh]
  have hA : adjustA counts = 0 ∨ adjustA counts = 1 ∨ adjustA counts = 2 ∨
      adjustA counts = 3 ∨ adjustA counts = 4 := by omega
  have hB : adjustB counts = 0 ∨ adjustB counts = 1 ∨ adjustB counts = 2 ∨
      adjustB counts = 3 ∨ adjustB counts = 4 := by omega
  rcases hA with hA | hA | hA | hA | hA <;>
    rcases hB with hB | hB | hB | hB | hB <;>
    rw [hA, hB] <;> decide +kernel

end PaperX07PalindromicSources
