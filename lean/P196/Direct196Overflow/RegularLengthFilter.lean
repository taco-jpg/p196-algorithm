import P196.Direct196Overflow.RegularInverse

/-! Exact minimum-length filtering for the existing LongCompatible relation.
The finite implementation stores a remaining-length counter, decremented at
each symbol and saturated at zero. These generic theorems identify its
language and show that filtering a saved inverse language is identical to
filtering the original target before any number of prefix inverses.
No numerical automaton or complete-word ancestry claim is made here. -/
namespace Direct196Overflow.RegularLengthFilter
open SevenColumn
open Direct196Overflow.RegularInverse
universe u
variable {Q : Type u}

def step (δ : Q → Nat → Q → Prop)
    (q : Q × Nat) (a : Nat) (r : Q × Nat) : Prop :=
  δ q.1 a r.1 ∧ r.2 = q.2 - 1

def final (F : Q → Prop) (q : Q × Nat) : Prop :=
  F q.1 ∧ q.2 = 0

def minimum (n : Nat) (L : List Nat → Prop) (p : List Nat) : Prop :=
  n ≤ p.length ∧ L p

def preimage (L : List Nat → Prop) (s : List Nat) : Prop :=
  ∃ p, L p ∧ LongCompatible p s

def iterate (L : List Nat → Prop) : Nat → List Nat → Prop
  | 0 => L
  | k + 1 => preimage (iterate L k)

private theorem run_iff (δ : Q → Nat → Q → Prop)
    (p : List Nat) (q r : Q) (n m : Nat) :
    Run (step δ) (q, n) p (r, m) ↔
      Run δ q p r ∧ m = n - p.length := by
  induction p generalizing q n with
  | nil =>
      change ((q, n) = (r, m)) ↔ q = r ∧ m = n - 0
      constructor
      · intro h
        have hq := congrArg Prod.fst h
        have hn := congrArg Prod.snd h
        exact ⟨hq, by simpa using hn.symm⟩
      · rintro ⟨hq, hn⟩
        simp only [Nat.sub_zero] at hn
        cases hq
        cases hn
        rfl
  | cons a p ih =>
      constructor
      · rintro ⟨⟨q', n'⟩, hedge, htail⟩
        rcases hedge with ⟨he, hn⟩
        rcases (ih q' n').mp htail with ⟨hr, hm⟩
        refine ⟨⟨q', he, hr⟩, ?_⟩
        simp only [List.length_cons]
        omega
      · rintro ⟨⟨q', he, hr⟩, hm⟩
        refine ⟨(q', n - 1), ⟨he, rfl⟩, ?_⟩
        apply (ih q' (n - 1)).mpr
        refine ⟨hr, ?_⟩
        simp only [List.length_cons] at hm
        omega

/-- The counter product accepts exactly the words of the required length. -/
theorem accepts_iff (δ : Q → Nat → Q → Prop) (F : Q → Prop)
    (q : Q) (n : Nat) (p : List Nat) :
    Accepts (step δ) (final F) (q, n) p ↔
      n ≤ p.length ∧ Accepts δ F q p := by
  constructor
  · rintro ⟨⟨r, m⟩, hrun, hfinal⟩
    rcases (run_iff δ p q r n m).mp hrun with ⟨hr, hm⟩
    rcases hfinal with ⟨hf, hz⟩
    exact ⟨by omega, r, hr, hf⟩
  · rintro ⟨hlen, r, hr, hf⟩
    refine ⟨(r, 0), (run_iff δ p q r n 0).mpr ?_, hf, rfl⟩
    exact ⟨hr, by omega⟩

/-- A prefix inverse preserves the length filter exactly. -/
theorem preimage_iff (n : Nat) (L : List Nat → Prop) (s : List Nat) :
    preimage (minimum n L) s ↔ minimum n (preimage L) s := by
  constructor
  · rintro ⟨p, ⟨hlen, hp⟩, hc⟩
    refine ⟨?_, p, hp, hc⟩
    rw [hc.length_eq]
    exact hlen
  · rintro ⟨hlen, p, hp, hc⟩
    refine ⟨p, ⟨?_, hp⟩, hc⟩
    rw [← hc.length_eq]
    exact hlen

/-- The filter may be applied after any saved number of exact prefix inverses. -/
theorem iterated_preimage_iff (n k : Nat) (L : List Nat → Prop)
    (s : List Nat) :
    iterate (minimum n L) k s ↔ minimum n (iterate L k) s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
      change preimage (iterate (minimum n L) k) s ↔
        minimum n (preimage (iterate L k)) s
      have hfun : iterate (minimum n L) k = minimum n (iterate L k) :=
        funext fun p => propext (ih p)
      rw [hfun]
      exact preimage_iff n (iterate L k) s

/-- The executable counter product commutes with the regular inverse contract. -/
theorem preAccept_iff (δ : Q → Nat → Q → Prop) (F : Q → Prop)
    (q : Q) (n : Nat) (s : List Nat) :
    preAccept (step δ) (final F) (q, n) s ↔
      n ≤ s.length ∧ preAccept δ F q s := by
  constructor
  · intro h
    obtain ⟨p, hp, hc⟩ :=
      (Direct196Overflow.RegularInverse.preAccept_iff
        (step δ) (final F) (q, n) s).mp h
    obtain ⟨hlen, ha⟩ := (accepts_iff δ F q n p).mp hp
    refine ⟨?_, (Direct196Overflow.RegularInverse.preAccept_iff
      δ F q s).mpr ⟨p, ha, hc⟩⟩
    rw [hc.length_eq]
    exact hlen
  · rintro ⟨hlen, h⟩
    obtain ⟨p, hp, hc⟩ :=
      (Direct196Overflow.RegularInverse.preAccept_iff δ F q s).mp h
    apply (Direct196Overflow.RegularInverse.preAccept_iff
      (step δ) (final F) (q, n) s).mpr
    refine ⟨p, (accepts_iff δ F q n p).mpr ⟨?_, hp⟩, hc⟩
    rw [← hc.length_eq]
    exact hlen

#print axioms accepts_iff
#print axioms preimage_iff
#print axioms iterated_preimage_iff
#print axioms preAccept_iff
end Direct196Overflow.RegularLengthFilter
