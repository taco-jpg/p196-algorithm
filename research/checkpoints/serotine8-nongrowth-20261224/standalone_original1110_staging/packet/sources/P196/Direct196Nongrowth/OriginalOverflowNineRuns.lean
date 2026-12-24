import P196.Direct196Nongrowth.OriginalNongrowthEmission

/-!
# Original-only overflow emissions and maximal successor-nine intervals

Inactive source draft: compilation, same-object replay, and axiom audit
remain pending. Every port is fixed by an accepted reset-cut description
of the same original word. The physical output indices are 0 through L.

The scalar relation covers both physical edges and all interior positions.
The maximal-run relation retains every physical emission and both literal
exterior guards, including width one and runs meeting either output edge.
No new carry recurrence or independently selected intermediate word is used.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Exact original-coefficient emission relation for a growing successor.
The outer conjunct provides a physical bound for every emission witness.
The reflected interior cut is L-i, while the touched original coefficient
on that side is r(i-1). -/
def OriginalOverflowEmission (r : Nat → Nat) (L i v : Nat) : Prop :=
  i ≤ L ∧
    (((i = 0 ∨ i = L) ∧ v = r 0 % 10 + 1) ∨
      (0 < i ∧ i < L ∧
        ∃ lo hi, OriginalResetCut r i lo ∧
          OriginalResetCut r (L - i) hi ∧
          v = (r i + lo) % 10 + (r (i - 1) + hi) % 10))

/-- Every original emission is the value of the actual complete growing
successor. Only the literal actual terminal carry is assumed. -/
theorem original_overflow_emission_iff
    (r : Nat → Nat) (L i v : Nat)
    (ha : Admissible L r) (hg : carry r L = 1) (hi : i ≤ L) :
    OriginalOverflowEmission r L i v ↔ nextColumns r L i = v := by
  constructor
  · rintro ⟨_, hcase⟩
    rcases hcase with ⟨hpos, hv⟩ | ⟨hip, hil, lo, back, hleft, hright, hv⟩
    · rcases hpos with hzero | htop
      · have hemit := (congrArg (nextColumns r L) hzero).trans
          (next_overflow_zero r L ha hg)
        exact hemit.trans hv.symm
      · have hemit := (congrArg (nextColumns r L) htop).trans
          (next_overflow_top r L ha hg)
        exact hemit.trans ((Nat.add_comm 1 (r 0 % 10)).trans hv.symm)
    · have hlo : carry r i = lo :=
        (original_reset_cut_iff r L i lo ha (by omega)).mp hleft
      have hback : carry r (L - i) = back :=
        (original_reset_cut_iff r L (L - i) back ha (by omega)).mp hright
      have hemit := next_overflow_pos r L i ha hg hip hil
      rw [hlo, hback] at hemit
      exact hemit.trans hv.symm
  · intro hv
    refine ⟨hi, ?_⟩
    by_cases hzero : i = 0
    · left
      refine ⟨Or.inl hzero, ?_⟩
      calc
        v = nextColumns r L i := hv.symm
        _ = nextColumns r L 0 := congrArg (nextColumns r L) hzero
        _ = r 0 % 10 + 1 := next_overflow_zero r L ha hg
    · by_cases htop : i = L
      · left
        refine ⟨Or.inr htop, ?_⟩
        calc
          v = nextColumns r L i := hv.symm
          _ = nextColumns r L L := congrArg (nextColumns r L) htop
          _ = 1 + r 0 % 10 := next_overflow_top r L ha hg
          _ = r 0 % 10 + 1 := Nat.add_comm 1 (r 0 % 10)
      · right
        have hip : 0 < i := by omega
        have hil : i < L := by omega
        refine ⟨hip, hil, carry r i, carry r (L - i), ?_, ?_, ?_⟩
        · exact (original_reset_cut_iff r L i (carry r i) ha
            (by omega)).mpr rfl
        · exact (original_reset_cut_iff r L (L - i)
            (carry r (L - i)) ha (by omega)).mpr rfl
        · exact hv.symm.trans (next_overflow_pos r L i ha hg hip hil)

/-- A complete successor-nine interval described solely by original
coefficients. Exterior positions are included only when physically present;
every nonboundary exterior is bound by an actual original emission. -/
def OriginalOverflowNineRun (r : Nat → Nat) (L a b : Nat) : Prop :=
  a < b ∧ b ≤ L + 1 ∧
    (∀ i, a ≤ i → i < b → OriginalOverflowEmission r L i 9) ∧
    (a = 0 ∨ ∃ v, OriginalOverflowEmission r L (a - 1) v ∧ v ≠ 9) ∧
    (b = L + 1 ∨ ∃ v, OriginalOverflowEmission r L b v ∧ v ≠ 9)

/-- Exact original-only representation of every maximal nine-run in the
complete growing successor, including reset contacts, neutral descendants,
boundary births, and their possible concatenations. -/
theorem original_overflow_nine_run_iff
    (r : Nat → Nat) (L a b : Nat)
    (ha : Admissible L r) (hg : carry r L = 1) :
    OriginalOverflowNineRun r L a b ↔
      MaximalRun (nextColumns r L) (L + 1) 9 a b := by
  constructor
  · rintro ⟨hab, hbL, hband, hleft, hright⟩
    refine ⟨hab, hbL, ?_, ?_, ?_⟩
    · intro i hai hib
      have hemit := hband i hai hib
      exact (original_overflow_emission_iff r L i 9 ha hg hemit.1).mp hemit
    · rcases hleft with ha0 | ⟨v, hemit, hne⟩
      · exact Or.inl ha0
      · right
        intro hnine
        have hvalue :=
          (original_overflow_emission_iff r L (a - 1) v ha hg hemit.1).mp hemit
        exact hne (hvalue.symm.trans hnine)
    · rcases hright with hbtop | ⟨v, hemit, hne⟩
      · exact Or.inl hbtop
      · right
        intro hnine
        have hvalue :=
          (original_overflow_emission_iff r L b v ha hg hemit.1).mp hemit
        exact hne (hvalue.symm.trans hnine)
  · rintro ⟨hab, hbL, hband, hleft, hright⟩
    refine ⟨hab, hbL, ?_, ?_, ?_⟩
    · intro i hai hib
      exact (original_overflow_emission_iff r L i 9 ha hg
        (by omega)).mpr (hband i hai hib)
    · by_cases ha0 : a = 0
      · exact Or.inl ha0
      · right
        refine ⟨nextColumns r L (a - 1), ?_, hleft.resolve_left ha0⟩
        exact (original_overflow_emission_iff r L (a - 1)
          (nextColumns r L (a - 1)) ha hg (by omega)).mpr rfl
    · by_cases hbtop : b = L + 1
      · exact Or.inl hbtop
      · right
        refine ⟨nextColumns r L b, ?_, hright.resolve_left hbtop⟩
        exact (original_overflow_emission_iff r L b
          (nextColumns r L b) ha hg (by omega)).mpr rfl

#print axioms original_overflow_emission_iff
#print axioms original_overflow_nine_run_iff

end Direct196Nongrowth

