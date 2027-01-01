import P196.Foundations.LychrelDigitSums

/-! Source-only Lean 4.19 candidate. Reuses the ordinary integer map and
canonical digit semantics. No compiler receipt is claimed for this file.
The residue-preserving refinement is separately proved on paper in README.md.
-/
namespace P196.StrictSourceCloning
open Lychrel196 DecimalDigits FoldedDecimal

def StrictSource (r : Nat) : Prop :=
  0 < r ∧ ∀ x : Nat, 0 < x → step x ≠ r

def OuterGate (d : Nat → Nat) (L : Nat) : Prop :=
  d (L-1) = 1 ∨ d (L-1) = d 0 ∨ d (L-1) = d 0 + 1

private theorem outer_sum (d : Nat → Nat) (L : Nat) :
    columnSum d L 0 = d 0 + d (L-1) := by
  simp [columnSum, reflected]

/-- The exact head of either genuine width branch. -/
theorem actual_step_head (n : Nat) (d : Nat → Nat) (L : Nat)
    (h : Canonical n d L) :
    ∃ e W, Canonical (step n) e W ∧ L ≤ W ∧
      ((W = L ∧ columnSum d L 0 ≤ 9 ∧
        e 0 = columnSum d L 0 ∧
        e (W-1) = columnSum d L 0 + carry (columnSum d L) (L-1) ∧
        carry (columnSum d L) (L-1) ≤ 1) ∨
       (W = L+1 ∧ 9 ≤ columnSum d L 0 ∧
        e (W-1) = 1 ∧ e 0 = columnSum d L 0 % 10)) := by
  let q := columnSum d L
  have hL := h.1
  have hb := carry_bounded q L (columnSum_bounded d L h.2.1)
  have hs : q 0 = q (L-1) := by
    simpa [q] using columnSum_symmetric d L 0 hL
  have hi : L-1+1 = L := by omega
  have he := column_equation q (L-1)
  rw [hi, ← hs] at he
  have htop := output_bounded q (L-1)
  have hcarry := hb L (by omega)
  have hin := hb (L-1) (by omega)
  by_cases hz : carry q L = 0
  · have hsmall : q 0 < 10 := by omega
    have hf : output q 0 = q 0 := by
      simp [output, carry, Nat.mod_eq_of_lt hsmall]
    refine ⟨output q, L, canonical_next_no_overflow n d L h hz,
      Nat.le_refl _, Or.inl ⟨rfl, ?_, hf, ?_, hin⟩⟩
    · change q 0 ≤ 9
      omega
    · change output q (L-1) = q 0 + carry q (L-1)
      omega
  · have hg : carry q L = 1 := by omega
    have hlarge : 9 ≤ q 0 := by omega
    have hf : extended q L 0 = q 0 % 10 := by
      simp [extended, hL, output, carry]
    have ht : extended q L (L+1-1) = 1 := by
      simp [extended, hg]
    exact ⟨extended q L, L+1, canonical_next_overflow n d L h hg,
      by omega, Or.inr ⟨rfl, hlarge, ht, hf⟩⟩

/-- Necessary condition on the outer digits of every actual step output. -/
theorem image_outer_gate (x n : Nat) (d : Nat → Nat) (L : Nat)
    (hx : 0 < x) (hstep : step x = n) (hcan : Canonical n d L) :
    OuterGate d L := by
  obtain ⟨a,V,ha⟩ := canonical_exists x hx
  obtain ⟨e,W,he,_,hbranch⟩ := actual_step_head x a V ha
  rw [hstep] at he
  have hw1 := DecimalQuantitativeMass.decimalLength_of_canonical n d L hcan
  have hw2 := DecimalQuantitativeMass.decimalLength_of_canonical n e W he
  have hLW : L = W := hw1.symm.trans hw2
  subst W
  have heq := value_injective d e L hcan.2.1 he.2.1
    (hcan.2.2.2.trans he.2.2.2.symm)
  have hf := heq 0 hcan.1
  have ht := heq (L-1) (by have h := hcan.1; omega)
  unfold OuterGate
  rcases hbranch with h | h
  · rcases h with ⟨_, h₁, h₂, h₃, h₄⟩
    omega
  · rcases h with ⟨_, h₁, h₂, h₃⟩
    omega

/-- This gate certifies roots, not just nonpalindromicity. -/
theorem root_of_outer_gate_failure (r : Nat) (d : Nat → Nat) (L : Nat)
    (h : Canonical r d L) (hgate : ¬ OuterGate d L) : StrictSource r := by
  constructor
  · rw [← h.2.2.2]
    exact value_positive d L h.1 h.2.2.1
  · intro x hx hstep
    exact hgate (image_outer_gate x r d L hx hstep h)

/-- Explicit physical outer splits for every nonexceptional sum. -/
theorem good_split (q : Nat) (hlo : 2 ≤ q) (hhi : q ≤ 17) :
    ∃ a b : Nat, a ≤ 9 ∧ b ≤ 9 ∧ 2 ≤ a ∧ a + b = q ∧
      a ≠ b ∧ a ≠ b + 1 := by
  by_cases h : q ≤ 9
  · exact ⟨q,0,by omega,by omega,by omega,by omega,by omega,by omega⟩
  by_cases ht : q = 10
  · exact ⟨2,8,by omega,by omega,by omega,by omega,by omega,by omega⟩
  · exact ⟨q-9,9,by omega,by omega,by omega,by omega,by omega,by omega⟩

/-- Change only the two physical exterior digits; keep every pair sum
and the true optional center unchanged. -/
theorem clone_of_good_outer_sum (n : Nat) (d : Nat → Nat) (L : Nat)
    (h : Canonical n d L) (hL : 2 ≤ L)
    (hlo : 2 ≤ columnSum d L 0) (hhi : columnSum d L 0 ≤ 17) :
    ∃ r e, Canonical r e L ∧ StrictSource r ∧
      ¬ Palindrome r ∧ step r = step n := by
  obtain ⟨a,b,ha,hb,hapos,hsum,hab,hab1⟩ :=
    good_split (columnSum d L 0) hlo hhi
  let e : Nat → Nat := fun i =>
    if i = 0 then b else if i = L-1 then a else d i
  have hlastne : L-1 ≠ 0 := by omega
  have he0 : e 0 = b := by simp [e]
  have het : e (L-1) = a := by simp [e, hlastne]
  have heb : ∀ i, i < L → e i ≤ 9 := by
    intro i hi
    by_cases h0 : i = 0
    · simp [e,h0,hb]
    by_cases ht : i = L-1
    · simp [e,h0,ht,ha]
    · simp [e,h0,ht,h.2.1 i hi]
  have hep : 0 < e (L-1) := by rw [het]; omega
  have he : Canonical (value e L) e L := ⟨by omega,heb,hep,rfl⟩
  have hgate : ¬ OuterGate e L := by
    unfold OuterGate
    rw [he0,het]
    omega
  have hp : ¬ Palindrome (value e L) := by
    intro hp
    have hz := (palindrome_value_iff e L heb (Or.inr hep)).mp hp 0 (by omega)
    rw [Nat.sub_zero,he0,het] at hz
    exact hab hz.symm
  have hsame : ∀ i, i < L → columnSum e L i = columnSum d L i := by
    intro i hi
    have hsum' : a + b = d 0 + d (L-1) := by
      simpa [outer_sum] using hsum
    by_cases h0 : i = 0
    · subst i
      simp only [columnSum,reflected,Nat.sub_zero,he0,het]
      omega
    by_cases ht : i = L-1
    · have hr : L-1-i = 0 := by omega
      simp only [columnSum,reflected,hr,ht,he0,het]
      omega
    · have hr0 : L-1-i ≠ 0 := by omega
      have hrt : L-1-i ≠ L-1 := by omega
      simp [columnSum,reflected,e,h0,ht,hr0,hrt]
  exact ⟨value e L,e,he,root_of_outer_gate_failure _ _ _ he hgate,hp,
    (ReverseAddInverse.same_width_step_eq_iff_pair_sums _ _ _ _ _ he h).mpr hsame⟩

/-- The two exceptional sums cannot occur at consecutive ordinary clocks. -/
theorem good_outer_or_next (n : Nat) (d : Nat → Nat) (L : Nat)
    (h : Canonical n d L) :
    (2 ≤ columnSum d L 0 ∧ columnSum d L 0 ≤ 17) ∨
    ∃ e W, Canonical (step n) e W ∧ L ≤ W ∧
      2 ≤ columnSum e W 0 ∧ columnSum e W 0 ≤ 17 := by
  let q := columnSum d L 0
  have hd0 := h.2.1 0 h.1
  have hdt := h.2.1 (L-1) (by have hL := h.1; omega)
  have hp := h.2.2.1
  have hq : q = d 0 + d (L-1) := outer_sum d L
  by_cases hg : 2 ≤ q ∧ q ≤ 17
  · exact Or.inl hg
  · obtain ⟨e,W,he,hw,hb⟩ := actual_step_head n d L h
    have houter := outer_sum e W
    refine Or.inr ⟨e,W,he,hw,?_⟩
    rcases hb with hb | hb
    · rcases hb with ⟨_,h₁,h₂,h₃,h₄⟩
      change q ≤ 9 at h₁
      change e 0 = q at h₂
      change e (W-1) = q + carry (columnSum d L) (L-1) at h₃
      omega
    · rcases hb with ⟨_,h₁,h₂,h₃⟩
      change 9 ≤ q at h₁
      change e 0 = q % 10 at h₃
      omega

theorem lychrel_of_nonpal_same_step {r n : Nat}
    (hr : ¬ Palindrome r) (he : step r = step n)
    (hn : IsLychrel n) : IsLychrel r := by
  intro t
  cases t with
  | zero => exact hr
  | succ k =>
    rw [← orbit_from_step,he,orbit_from_step]
    exact hn (k+1)

private theorem lychrel_orbit {n : Nat} (h : IsLychrel n) (t : Nat) :
    IsLychrel (orbit n t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact lychrel_step ih

/-- One positive Lychrel seed forces predecessor-free Lychrel seeds of
arbitrarily large canonical widths, with no growing-root limit argument.
This is a consequence of existence, not a witness for existence. -/
theorem arbitrarily_wide_strict_sources {n : Nat}
    (hn : 0 < n) (hly : IsLychrel n) (B : Nat) :
    ∃ r, StrictSource r ∧ IsLychrel r ∧
      B ≤ DecimalQuantitativeMass.decimalLength r := by
  obtain ⟨d,L,hc⟩ := canonical_exists n hn
  have hinit := hc.1
  let t := 4*B+8
  obtain ⟨e,W,he,hlower,_⟩ :=
    DecimalWidthGrowth.numeric_width_bounds n d L t hc
  have hL : 2 ≤ W := by dsimp [t] at hlower; omega
  have hB : B ≤ W := by dsimp [t] at hlower; omega
  have hs := lychrel_orbit hly t
  rcases good_outer_or_next (orbit n t) e W he with hgood | hnext
  · obtain ⟨r,a,ha,hr,hp,hstep⟩ :=
      clone_of_good_outer_sum (orbit n t) e W he hL hgood.1 hgood.2
    refine ⟨r,hr,lychrel_of_nonpal_same_step hp hstep hs,?_⟩
    rw [DecimalQuantitativeMass.decimalLength_of_canonical r a W ha]
    exact hB
  · obtain ⟨f,V,hf,hW,hlo,hhi⟩ := hnext
    obtain ⟨r,a,ha,hr,hp,hstep⟩ :=
      clone_of_good_outer_sum (step (orbit n t)) f V hf (by omega) hlo hhi
    refine ⟨r,hr,lychrel_of_nonpal_same_step hp hstep (lychrel_step hs),?_⟩
    rw [DecimalQuantitativeMass.decimalLength_of_canonical r a V ha]
    omega

#print axioms actual_step_head
#print axioms image_outer_gate
#print axioms root_of_outer_gate_failure
#print axioms clone_of_good_outer_sum
#print axioms good_outer_or_next
#print axioms arbitrarily_wide_strict_sources
end P196.StrictSourceCloning
