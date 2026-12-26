import P196.Actual196AZeroTagTwoFourteenInterface
import P196.Foundations.LychrelDigitSums

/-!
# Physical interpretation of the chronological row certificate

Every finite coefficient and high carry is read from its supplied row.
Exact widths, growth bits and full nextColumns links are retained.
This is the generic physical lift, not the actual196 adapter or the
closed finite certificate. Strict compilation remains pending.
The elementary helpers adapt the existing SixClockGapBound proofs.
-/

namespace Actual196AZeroTagTwoFourteenPhysical

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow
open Actual196AZeroTagTwoFourteenClock

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

structure Row where
  width : Nat
  coefficients : Nat → Nat

def physicalCell (q : Nat → Nat) (N g i : Nat) : Cell :=
  ⟨if g = 1 then q (i - 1) else 0,
    carry q i,carry q (N + g - i)⟩

def initialCell (g a y : Nat) : Cell :=
  ⟨if g = 1 then a else 0,a / 10,
    if g = 1 then 1 else y + 10 * (a / 10) - 2 * a⟩

def Compatible (r : Spec) (q : Row) : Prop :=
  Admissible q.width q.coefficients ∧
  (r.grow = 0 ∨ r.grow = 1) ∧
  carry q.coefficients q.width = r.grow ∧
  (∀ i, i < q.width → PrefixOK r i (q.coefficients i))

def chainInput : List Row → (Nat → Nat) → Nat → Nat
  | [], out => out
  | q :: _, _ => q.coefficients

def physicalCells : List Spec → List Row → Nat → List Cell
  | [], [], _ => []
  | r :: rs, q :: qs, i =>
      physicalCell q.coefficients q.width r.grow i ::
        physicalCells rs qs i
  | _, _, _ => []

/-- Rows are chronological, oldest to newest, ending at out. -/
def PhysicalChain : List Spec → List Row → (Nat → Nat) → Prop
  | [], [], _ => True
  | r :: rs, q :: qs, out =>
      Compatible r q ∧
      (∀ i, i < q.width + r.grow →
        nextColumns q.coefficients q.width i = chainInput qs out i) ∧
      PhysicalChain rs qs out
  | _, _, _ => False

private theorem overflow_adjacent_digits
    (q : Nat → Nat) (N i : Nat)
    (ha : Admissible N q) (hc : carry q N = 1)
    (hi0 : 0 < i) (hi : i < N) :
    nextColumns q N i =
      (q i + carry q i) % 10 +
        (q (i - 1) + carry q (N - i)) % 10 := by
  have hd := folded_delay_update q N (i - 1) (by omega) ha.2.2.2.1
  rw [show i - 1 + 1 = i by omega,
    show N - 1 - (i - 1) = N - i by omega] at hd
  rw [folded_emission_overflow q N i hi hc,hd]

private theorem preceding_reverse
    (q : Nat → Nat) (N i : Nat)
    (ha : Admissible N q) (hi0 : 0 < i) (hi : i < N) :
    carry q (N - i + 1) =
      (q (i - 1) + carry q (N - i)) / 10 := by
  have h := (folded_carry_transition q N (i - 1)
    (by omega) ha.2.2.2.1).2
  simpa only [show N - (i - 1) = N - i + 1 by omega,
    show N - 1 - (i - 1) = N - i by omega] using h

private theorem reverse_choice
    (q : Nat → Nat) (N i : Nat)
    (ha : Admissible N q) (hi : i < N) :
    carry q (N - i) = q i / 10 ∨
      carry q (N - i) = (q i + 1) / 10 := by
  have h := (folded_carry_transition q N i hi ha.2.2.2.1).2
  have hb := carry_bounded q N ha.2.2.1 (N - 1 - i) (by omega)
  have hcases : carry q (N - 1 - i) = 0 ∨
      carry q (N - 1 - i) = 1 := by omega
  rcases hcases with hz | ho
  · rw [hz,Nat.add_zero] at h
    exact Or.inl h
  · rw [ho] at h
    exact Or.inr h

private theorem physical_input_bounds
    (q : Nat → Nat) (N g i : Nat)
    (ha : Admissible N q) (hg : g = 0 ∨ g = 1)
    (hi : i < N) :
    q i ≤ 18 ∧ carry q (N + g - 1 - i) ≤ 1 := by
  exact ⟨ha.2.2.1 i hi,
    carry_bounded q N ha.2.2.1 (N + g - 1 - i) (by omega)⟩

/-- All transition equations use this one actual folded row. -/
private theorem physical_equations
    (q : Nat → Nat) (N g i : Nat)
    (ha : Admissible N q) (hg : g = 0 ∨ g = 1)
    (hc : carry q N = g) (hi0 : 0 < i) (hi : i < N) :
    carry q (N + g - i) =
        ((if g = 1 then q (i - 1) else q i) +
          carry q (N + g - 1 - i)) / 10 ∧
      (g = 0 ∨
        carry q (N + g - 1 - i) = q i / 10 ∨
        carry q (N + g - 1 - i) = (q i + 1) / 10) ∧
      nextColumns q N i =
        (q i + carry q i) % 10 +
          ((if g = 1 then q (i - 1) else q i) +
            carry q (N + g - 1 - i)) % 10 := by
  rcases hg with rfl | rfl
  · change carry q (N - i) =
        (q i + carry q (N - 1 - i)) / 10 ∧
      (0 = 0 ∨ carry q (N - 1 - i) = q i / 10 ∨
        carry q (N - 1 - i) = (q i + 1) / 10) ∧
      nextColumns q N i = (q i + carry q i) % 10 +
        (q i + carry q (N - 1 - i)) % 10
    exact ⟨(folded_carry_transition q N i hi ha.2.2.2.1).2,
      Or.inl rfl,folded_emission_no_overflow q N i hi ha.2.2.2.1 hc⟩
  · rw [show N + 1 - i = N - i + 1 by omega,
      show N + 1 - 1 - i = N - i by omega]
    change carry q (N - i + 1) =
        (q (i - 1) + carry q (N - i)) / 10 ∧
      (1 = 0 ∨ carry q (N - i) = q i / 10 ∨
        carry q (N - i) = (q i + 1) / 10) ∧
      nextColumns q N i = (q i + carry q i) % 10 +
        (q (i - 1) + carry q (N - i)) % 10
    exact ⟨preceding_reverse q N i ha hi0 hi,
      Or.inr (reverse_choice q N i ha hi),
      overflow_adjacent_digits q N i ha hc hi0 hi⟩

/-- A finite transition with this row's actual high carry. -/
theorem physical_cell_step (r : Spec) (q : Row) (i : Nat)
    (h : Compatible r q) (hi0 : 0 < i) (hi : i < q.width) :
    stepCell r i (physicalCell q.coefficients q.width r.grow i)
      (q.coefficients i) (carry q.coefficients (q.width + r.grow - 1 - i)) =
    some (nextColumns q.coefficients q.width i,
      physicalCell q.coefficients q.width r.grow (i + 1)) := by
  rcases h with ⟨ha,hg,hc,hprefix⟩
  let b := carry q.coefficients (q.width + r.grow - 1 - i)
  have he := physical_equations q.coefficients q.width r.grow i
    ha hg hc hi0 hi
  have hprev :
      (if r.grow = 1 then
          (physicalCell q.coefficients q.width r.grow i).prev
        else q.coefficients i) =
      (if r.grow = 1 then q.coefficients (i - 1)
        else q.coefficients i) := by
    by_cases h1 : r.grow = 1
    · simp only [physicalCell,h1,if_pos]
    · simp only [physicalCell,h1,if_neg]
  have hguard :
      Guard r i (physicalCell q.coefficients q.width r.grow i)
        (q.coefficients i) b := by
    unfold Guard
    refine ⟨hprefix i hi,?_,he.2.1,?_⟩
    · change carry q.coefficients (q.width + r.grow - i) =
        ((if r.grow = 1 then
            (physicalCell q.coefficients q.width r.grow i).prev
          else q.coefficients i) + b) / 10
      rw [hprev]
      exact he.1
    · change (q.coefficients i + carry q.coefficients i) % 10 +
        ((if r.grow = 1 then
            (physicalCell q.coefficients q.width r.grow i).prev
          else q.coefficients i) + b) % 10 ≤ 18
      omega
  have hout :
      (q.coefficients i +
          (physicalCell q.coefficients q.width r.grow i).low) % 10 +
        ((if r.grow = 1 then
            (physicalCell q.coefficients q.width r.grow i).prev
          else q.coefficients i) + b) % 10 =
      nextColumns q.coefficients q.width i := by
    change (q.coefficients i + carry q.coefficients i) % 10 +
        ((if r.grow = 1 then
            (physicalCell q.coefficients q.width r.grow i).prev
          else q.coefficients i) + b) % 10 =
      nextColumns q.coefficients q.width i
    rw [hprev]
    exact he.2.2.symm
  have hnew :
      (⟨if r.grow = 1 then q.coefficients i else 0,
        (q.coefficients i +
          (physicalCell q.coefficients q.width r.grow i).low) / 10,b⟩ : Cell) =
      physicalCell q.coefficients q.width r.grow (i + 1) := by
    dsimp only [physicalCell]
    rw [show i + 1 - 1 = i by omega,
      show q.width + r.grow - (i + 1) =
        q.width + r.grow - 1 - i by omega]
    rfl
  unfold stepCell
  rw [if_pos hguard,hout,hnew]

private theorem nongrowth_initial_high
    (q : Nat → Nat) (N a y : Nat)
    (ha : Admissible N q) (hc : carry q N = 0)
    (hhead : q 0 = a) (hnext : nextColumns q N 0 = y) :
    carry q (N - 1) = y + 10 * (a / 10) - 2 * a := by
  have hl : carry q 1 = a / 10 := by
    change (q 0 + 0) / 10 = a / 10
    rw [hhead,Nat.add_zero]
  have hz : carry q 0 = 0 := rfl
  have he := next_column_no_overflow q N 0 ha.1 ha.2.2.2.1 hc
  simp only [hnext,Nat.zero_add,Nat.sub_zero,hhead,hl,hc,hz,Nat.add_zero] at he
  omega

/-- Initial ports use the actual source head and next-row head. -/
theorem physical_initial_cell
    (q : Nat → Nat) (N g a y : Nat)
    (ha : Admissible N q) (hg : g = 0 ∨ g = 1)
    (hc : carry q N = g) (hhead : q 0 = a)
    (hnext : nextColumns q N 0 = y) :
    physicalCell q N g 1 = initialCell g a y := by
  have hl : carry q 1 = a / 10 := by
    change (q 0 + 0) / 10 = a / 10
    rw [hhead,Nat.add_zero]
  rcases hg with rfl | rfl
  · have hh := nongrowth_initial_high q N a y ha hc hhead hnext
    change (⟨0,carry q 1,carry q (N - 1)⟩ : Cell) =
      ⟨0,a / 10,y + 10 * (a / 10) - 2 * a⟩
    rw [hl,hh]
  · change (⟨q 0,carry q 1,carry q (N + 1 - 1)⟩ : Cell) =
      ⟨a,a / 10,1⟩
    rw [show N + 1 - 1 = N by omega,hhead,hl,hc]

/-- The finite chronological computation follows the same row list,
with every enumerated carry fixed to its actual value. -/
theorem physical_follow (rs : List Spec) (qs : List Row)
    (out : Nat → Nat) (i : Nat)
    (h : PhysicalChain rs qs out) (hi0 : 0 < i)
    (hwidth : ∀ q, q ∈ qs → i < q.width) :
    (out i,physicalCells rs qs (i + 1)) ∈
      follow rs (physicalCells rs qs i) i (chainInput qs out i) := by
  induction rs generalizing qs with
  | nil =>
      cases qs with
      | nil => simp only [physicalCells,chainInput,follow,List.mem_singleton]
      | cons q qs => cases h
  | cons r rs ih =>
      cases qs with
      | nil => cases h
      | cons q qs =>
          rcases h with ⟨hfit,hlink,hrest⟩
          have hi : i < q.width := hwidth q (by simp)
          have htail :
              (out i,physicalCells rs qs (i + 1)) ∈
                follow rs (physicalCells rs qs i) i (chainInput qs out i) := by
            apply ih qs hrest
            intro a ha
            exact hwidth a (by simp only [List.mem_cons]; exact Or.inr ha)
          let b := carry q.coefficients (q.width + r.grow - 1 - i)
          have hbnd : b ≤ 1 :=
            (physical_input_bounds q.coefficients q.width r.grow i
              hfit.1 hfit.2.1 hi).2
          have hb : b ∈ [0,1] := by
            have hcases : b = 0 ∨ b = 1 := by omega
            rcases hcases with rfl | rfl <;> simp
          have hs := physical_cell_step r q i hfit hi0 hi
          rw [hlink i (by omega)] at hs
          have hf := follow_cons r rs
            (physicalCell q.coefficients q.width r.grow i)
            (physicalCells rs qs i) i (q.coefficients i) b
            (chainInput qs out i) (out i)
            (physicalCell q.coefficients q.width r.grow (i + 1))
            (physicalCells rs qs (i + 1)) hb hs htail
          simpa only [physicalCells,chainInput] using hf

/-- The oldest actual coefficient supplies the required Fin19 input. -/
theorem physical_next (r : Spec) (rs : List Spec) (q : Row) (qs : List Row)
    (out : Nat → Nat) (i : Nat)
    (h : PhysicalChain (r :: rs) (q :: qs) out) (hi0 : 0 < i)
    (hwidth : ∀ a, a ∈ q :: qs → i < a.width) :
    Next (r :: rs) i (out i)
      (physicalCells (r :: rs) (q :: qs) i)
      (physicalCells (r :: rs) (q :: qs) (i + 1)) := by
  have hi : i < q.width := hwidth q (by simp)
  have ha : Admissible q.width q.coefficients := h.1.1
  refine ⟨⟨q.coefficients i,by have hb := ha.2.2.1 i hi; omega⟩,?_⟩
  exact physical_follow (r :: rs) (q :: qs) out i h hi0 hwidth

#print axioms physical_cell_step
#print axioms physical_initial_cell
#print axioms physical_follow
#print axioms physical_next

end Actual196AZeroTagTwoFourteenPhysical
