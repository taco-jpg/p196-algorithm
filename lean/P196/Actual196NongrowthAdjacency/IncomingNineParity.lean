import P196.Foundations.LychrelDigitSums

/-!
Original-source pullback of a post-overflow nine prefix.
The alternating classes and midpoint parity concern the SAME actual carry
scan, not a freely chosen inverse predecessor or an independent successor.
-/
namespace P196.Actual196NongrowthAdjacency.IncomingNineParity
open DecimalDigits FoldedDecimal Lychrel196
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def OneClass (x : Nat) : Prop := x = 1 ∨ x = 10
def EightClass (x : Nat) : Prop := x = 8 ∨ x = 17
def Alternates (i x : Nat) : Prop :=
  if i % 2 = 0 then OneClass x else EightClass x
instance (x : Nat) : Decidable (OneClass x) := by unfold OneClass; infer_instance
instance (x : Nat) : Decidable (EightClass x) := by unfold EightClass; infer_instance

def emission (p x c : Nat) : Nat :=
  (x + p/10)%10 + (p + (x+c)/10)%10

private theorem class_carry (p e : Nat)
    (hp : OneClass p ∨ EightClass p) (he : e ≤ 1) :
    (p+e)/10 = p/10 := by
  rcases hp with (h | h) | (h | h) <;> subst p <;> omega

private theorem finite_one : ∀ x : Fin 19, ∀ c : Fin 2,
    (emission 1 x.val c.val = 9 → EightClass x.val) ∧
    (emission 10 x.val c.val = 9 → EightClass x.val) := by decide
private theorem finite_eight : ∀ x : Fin 19, ∀ c : Fin 2,
    (emission 8 x.val c.val = 9 → OneClass x.val) ∧
    (emission 17 x.val c.val = 9 → OneClass x.val) := by decide

theorem emission_one_to_eight (p x c : Nat)
    (hp : OneClass p) (hx : x < 19) (hc : c < 2)
    (h : emission p x c = 9) : EightClass x := by
  rcases hp with rfl | rfl
  · exact (finite_one ⟨x,hx⟩ ⟨c,hc⟩).1 h
  · exact (finite_one ⟨x,hx⟩ ⟨c,hc⟩).2 h

theorem emission_eight_to_one (p x c : Nat)
    (hp : EightClass p) (hx : x < 19) (hc : c < 2)
    (h : emission p x c = 9) : OneClass x := by
  rcases hp with rfl | rfl
  · exact (finite_eight ⟨x,hx⟩ ⟨c,hc⟩).1 h
  · exact (finite_eight ⟨x,hx⟩ ⟨c,hc⟩).2 h

private theorem alternates_step (i p x c : Nat)
    (hp : Alternates i p) (hx : x < 19) (hc : c < 2)
    (h : emission p x c = 9) : Alternates (i+1) x := by
  by_cases he : i%2 = 0
  · have hn : (i+1)%2 ≠ 0 := by omega
    simp only [Alternates, he, if_true] at hp
    simp only [Alternates, hn, if_false]
    exact emission_one_to_eight p x c hp hx hc h
  · have hn : (i+1)%2 = 0 := by omega
    simp only [Alternates, he, if_false] at hp
    simp only [Alternates, hn, if_true]
    exact emission_eight_to_one p x c hp hx hc h

theorem original_outer_ten (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (houter : nextColumns q L 0 = 1) : q 0 = 10 := by
  have h := next_column_overflow_outer q L ha.1 hg
  rw [houter] at h
  have hpos := ha.2.1
  have hbound := ha.2.2.1 0 ha.1
  omega

/-- The next coefficient is an exact emission from the original predecessor.
The inner high carry remains the actual carry at L-1-i. -/
theorem next_eq_emission (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hi0 : 0 < i) (hi : i < L)
    (hp : OneClass (q (i-1)) ∨ EightClass (q (i-1))) :
    nextColumns q L i =
      emission (q (i-1)) (q i) (carry q (L-1-i)) := by
  have hlo : carry q i = q (i-1)/10 := by
    have hidx : i = (i-1)+1 := by omega
    calc
      carry q i = carry q ((i-1)+1) := congrArg (carry q) hidx
      _ = (q (i-1) + carry q (i-1))/10 := rfl
      _ = q (i-1)/10 := class_carry _ _ hp
        (carry_bounded q L ha.2.2.1 (i-1) (by omega))
  have hsym : q (L-i) = q (i-1) := by
    have h := ha.2.2.2.1 (L-i) (by omega)
    have hidx : L-1-(L-i) = i-1 := by omega
    simpa only [hidx] using h
  have hhi : carry q (L-i) = (q i + carry q (L-1-i))/10 := by
    have hidx : L-i = (L-1-i)+1 := by omega
    calc
      carry q (L-i) = carry q ((L-1-i)+1) := congrArg (carry q) hidx
      _ = (q (L-1-i) + carry q (L-1-i))/10 := rfl
      _ = _ := by rw [← ha.2.2.2.1 i hi]
  simp only [nextColumns, hg, Nat.one_ne_zero, if_false, columnSum, reflected]
  have hidx : L+1-1-i = L-i := by omega
  rw [hidx]
  simp only [extended, hi, show L-i < L by omega, if_true, DecimalDigits.output]
  rw [hlo, hsym, hhi]
  rfl

/-- Arbitrary nine-prefix length: original coefficients alternate two classes. -/
theorem original_prefix_alternates (q : Nat → Nat) (L k : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hk : k < L) (houter : nextColumns q L 0 = 1)
    (hnine : ∀ i, 1 ≤ i → i ≤ k → nextColumns q L i = 9) :
    ∀ i, i ≤ k → Alternates i (q i) := by
  have hzero := original_outer_ten q L ha hg houter
  intro i
  induction i with
  | zero =>
    intro _
    simp [Alternates, OneClass, hzero]
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    have hclasses : OneClass (q i) ∨ EightClass (q i) := by
      by_cases he : i%2 = 0
      · exact Or.inl (by simpa only [Alternates, he, if_true] using hprev)
      · exact Or.inr (by simpa only [Alternates, he, if_false] using hprev)
    have he := next_eq_emission q L (i+1) ha hg (by omega) (by omega)
      (by simpa only [Nat.add_sub_cancel] using hclasses)
    have hem : emission (q i) (q (i+1)) (carry q (L-1-(i+1))) = 9 := by
      have hh := hnine (i+1) (by omega) (by omega)
      rw [he] at hh
      simpa only [Nat.add_sub_cancel] using hh
    exact alternates_step i (q i) (q (i+1)) (carry q (L-1-(i+1))) hprev
      (by have := ha.2.2.1 (i+1) (by omega); omega)
      (by have := carry_bounded q L ha.2.2.1 (L-1-(i+1)) (by omega); omega) hem

/-- For an even original width, the single post-growth midpoint is forced:
two for an even nine-run length, sixteen for an odd nine-run length. -/
theorem post_midpoint_parity (q : Nat → Nat) (k : Nat)
    (ha : Admissible (2*k+2) q) (hg : carry q (2*k+2) = 1)
    (houter : nextColumns q (2*k+2) 0 = 1)
    (hnine : ∀ i, 1 ≤ i → i ≤ k → nextColumns q (2*k+2) i = 9) :
    nextColumns q (2*k+2) (k+1) = if k%2 = 0 then 2 else 16 := by
  have hp := original_prefix_alternates q (2*k+2) k ha hg
    (by omega) houter hnine k (Nat.le_refl k)
  have hclasses : OneClass (q k) ∨ EightClass (q k) := by
    by_cases he : k%2 = 0
    · exact Or.inl (by simpa only [Alternates, he, if_true] using hp)
    · exact Or.inr (by simpa only [Alternates, he, if_false] using hp)
  have hc : carry q (k+1) = q k / 10 :=
    class_carry _ _ hclasses (carry_bounded q (2*k+2) ha.2.2.1 k (by omega))
  have hsym : q (k+1) = q k := by
    have h := ha.2.2.2.1 (k+1) (by omega)
    have hidx : 2*k+2-1-(k+1) = k := by omega
    simpa only [hidx] using h
  have hm : nextColumns q (2*k+2) (k+1) = 2*((q k+q k/10)%10) := by
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false, columnSum, reflected]
    have hidx : 2*k+2+1-1-(k+1) = k+1 := by omega
    rw [hidx]
    simp only [extended, show k+1 < 2*k+2 by omega, if_true, DecimalDigits.output]
    rw [hc, hsym]
    omega
  rw [hm]
  by_cases he : k%2 = 0
  · simp only [he, if_true]
    have hx : OneClass (q k) := by simpa only [Alternates, he, if_true] using hp
    rcases hx with h | h <;> rw [h] <;> decide
  · simp only [he, if_false]
    have hx : EightClass (q k) := by simpa only [Alternates, he, if_false] using hp
    rcases hx with h | h <;> rw [h] <;> decide

theorem midpoint_sixteen_forces_odd (q : Nat → Nat) (k : Nat)
    (ha : Admissible (2*k+2) q) (hg : carry q (2*k+2) = 1)
    (houter : nextColumns q (2*k+2) 0 = 1)
    (hnine : ∀ i, 1 ≤ i → i ≤ k → nextColumns q (2*k+2) i = 9)
    (hcenter : nextColumns q (2*k+2) (k+1) = 16) :
    k%2 = 1 := by
  have h := post_midpoint_parity q k ha hg houter hnine
  rw [hcenter] at h
  split at h <;> omega

#print axioms emission_one_to_eight
#print axioms emission_eight_to_one
#print axioms original_outer_ten
#print axioms next_eq_emission
#print axioms original_prefix_alternates
#print axioms post_midpoint_parity
#print axioms midpoint_sixteen_forces_odd
end P196.Actual196NongrowthAdjacency.IncomingNineParity

