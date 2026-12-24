import P196.Direct196Overflow.RegularQuotient
import P196.Direct196Overflow.ForwardPrefix

/-! Exact first-three source-word filtering of an existing epsilon-free NFA.
The guard is not commuted through LongCompatible preimages. Its actual196
consumer retains the same canonical source, first-three projection and time.
Finite unrolling tables require the explicit projection/lifting contract. -/
namespace Direct196Overflow.RegularPrefixGuard
open Direct196Overflow.RegularInverse
universe u v

inductive GuardState where
  | start
  | one (a : Nat)
  | two (a b : Nat)
  | accepted
  deriving DecidableEq

def guardStep (G : List Nat → Prop) : GuardState → Nat → GuardState → Prop
  | .start, a, r => r = .one a
  | .one x, a, r => r = .two x a
  | .two x y, a, r => r = .accepted ∧ G [x,y,a]
  | .accepted, _, r => r = .accepted

def guardFinal (r : GuardState) : Prop := r = .accepted

def guardLanguage (G : List Nat → Prop) : List Nat → Prop
  | a :: b :: c :: _ => G [a,b,c]
  | _ => False

def productStep {Q : Type u} {R : Type v}
    (δ : Q → Nat → Q → Prop) (ε : R → Nat → R → Prop)
    (q : Q × R) (a : Nat) (r : Q × R) : Prop :=
  δ q.1 a r.1 ∧ ε q.2 a r.2

def productFinal {Q : Type u} {R : Type v}
    (F : Q → Prop) (H : R → Prop) (q : Q × R) : Prop :=
  F q.1 ∧ H q.2

private theorem product_run_iff {Q : Type u} {R : Type v}
    (δ : Q → Nat → Q → Prop) (ε : R → Nat → R → Prop)
    (s : List Nat) (q q' : Q) (r r' : R) :
    Run (productStep δ ε) (q,r) s (q',r') ↔
      Run δ q s q' ∧ Run ε r s r' := by
  induction s generalizing q r with
  | nil => simp [Run, Prod.mk.injEq]
  | cons a s ih =>
      constructor
      · rintro ⟨⟨q₁,r₁⟩, ⟨he, hf⟩, ht⟩
        rcases (ih q₁ r₁).mp ht with ⟨hq,hr⟩
        exact ⟨⟨q₁,he,hq⟩,⟨r₁,hf,hr⟩⟩
      · rintro ⟨⟨q₁,he,hq⟩,⟨r₁,hf,hr⟩⟩
        exact ⟨(q₁,r₁),⟨he,hf⟩,(ih q₁ r₁).mpr ⟨hq,hr⟩⟩

private theorem product_accepts_iff {Q : Type u} {R : Type v}
    (δ : Q → Nat → Q → Prop) (F : Q → Prop)
    (ε : R → Nat → R → Prop) (H : R → Prop)
    (q : Q) (r : R) (s : List Nat) :
    Accepts (productStep δ ε) (productFinal F H) (q,r) s ↔
      Accepts δ F q s ∧ Accepts ε H r s := by
  constructor
  · rintro ⟨⟨q',r'⟩,hpath,⟨hf,hh⟩⟩
    rcases (product_run_iff δ ε s q q' r r').mp hpath with ⟨hq,hr⟩
    exact ⟨⟨q',hq,hf⟩,⟨r',hr,hh⟩⟩
  · rintro ⟨⟨q',hq,hf⟩,⟨r',hr,hh⟩⟩
    exact ⟨(q',r'),(product_run_iff δ ε s q q' r r').mpr ⟨hq,hr⟩,hf,hh⟩

private theorem accepted_run (G : List Nat → Prop)
    (s : List Nat) (r : GuardState) :
    Run (guardStep G) .accepted s r ↔ r = .accepted := by
  induction s with
  | nil => simp [Run, eq_comm]
  | cons a s ih =>
      constructor
      · rintro ⟨r',he,ht⟩
        change r' = .accepted at he
        subst r'
        exact ih.mp ht
      · intro hr
        subst r
        exact ⟨.accepted,rfl,ih.mpr rfl⟩

private theorem guard_accepts_iff (G : List Nat → Prop) (s : List Nat) :
    Accepts (guardStep G) guardFinal .start s ↔ guardLanguage G s := by
  cases s with
  | nil => simp [Accepts, Run, guardStep, guardFinal, guardLanguage]
  | cons a s =>
      cases s with
      | nil => simp [Accepts, Run, guardStep, guardFinal, guardLanguage]
      | cons b s =>
          cases s with
          | nil => simp [Accepts, Run, guardStep, guardFinal, guardLanguage]
          | cons c s =>
              change (∃ r, Run (guardStep G) .start (a :: b :: c :: s) r ∧
                r = .accepted) ↔ G [a,b,c]
              constructor
              · rintro ⟨r,⟨r₁,h₁,⟨r₂,h₂,⟨r₃,h₃,ht⟩⟩⟩,hr⟩
                change r₁ = .one a at h₁
                subst r₁
                change r₂ = .two a b at h₂
                subst r₂
                change r₃ = .accepted ∧ G [a,b,c] at h₃
                exact h₃.2
              · intro hg
                refine ⟨.accepted,?_,rfl⟩
                exact ⟨.one a,rfl,⟨.two a b,rfl,
                  ⟨.accepted,⟨rfl,hg⟩,(accepted_run G s .accepted).mpr rfl⟩⟩⟩

theorem guard_language_iff (G : List Nat → Prop) (s : List Nat) :
    guardLanguage G s ↔ 3 ≤ s.length ∧ G (s.take 3) := by
  cases s with
  | nil => simp [guardLanguage]
  | cons a s =>
      cases s with
      | nil => simp [guardLanguage]
      | cons b s =>
          cases s with
          | nil => simp [guardLanguage]
          | cons c s =>
              simp only [guardLanguage, List.length_cons,
                List.take_succ_cons, List.take_zero]
              exact ⟨fun h => ⟨by omega,h⟩,fun h => h.2⟩

/-- Exact source-language intersection; no predecessor or time shift occurs. -/
theorem filtered_accepts_iff {Q : Type u}
    (δ : Q → Nat → Q → Prop) (F : Q → Prop)
    (G : List Nat → Prop) (q : Q) (s : List Nat) :
    Accepts (productStep δ (guardStep G))
      (productFinal F guardFinal) (q,.start) s ↔
      3 ≤ s.length ∧ G (s.take 3) ∧ Accepts δ F q s := by
  rw [product_accepts_iff, guard_accepts_iff, guard_language_iff]
  constructor
  · rintro ⟨ha,hlen,hg⟩
    exact ⟨hlen,hg,ha⟩
  · rintro ⟨hlen,hg,ha⟩
    exact ⟨ha,hlen,hg⟩

/-- A finite unrolling may omit unreachable product states. It must project
and lift every edge from every supplied representative, with matching finals. -/
theorem unrolling_accepts_iff {Q : Type u} {S : Type v}
    (δ : Q → Nat → Q → Prop) (F : Q → Prop) (G : List Nat → Prop)
    (γ : S → Nat → S → Prop) (H : S → Prop)
    (π : S → Q × GuardState) (q : Q) (initial : S)
    (hinit : π initial = (q,.start))
    (hfinal : ∀ x, H x ↔ productFinal F guardFinal (π x))
    (hforward : ∀ x a y, γ x a y →
      productStep δ (guardStep G) (π x) a (π y))
    (hback : ∀ x a y, productStep δ (guardStep G) (π x) a y →
      ∃ r, γ x a r ∧ π r = y)
    (s : List Nat) :
    Accepts γ H initial s ↔
      3 ≤ s.length ∧ G (s.take 3) ∧ Accepts δ F q s := by
  have h := Direct196Overflow.RegularQuotient.accepts_iff
    γ H (productStep δ (guardStep G)) (productFinal F guardFinal)
    π hfinal hforward hback initial s
  rw [hinit] at h
  exact h.trans (filtered_accepts_iff δ F G q s)

open Lychrel196 DecimalDigits FoldedDecimal
open OverflowCarryNormalization NormalizationBridge SevenColumnProjection

/-- The forward guard is applied only to this actual source at time at least100.
The caller retains the exact first-three equality and the source-word length. -/
theorem late_canonical_guard (t L : Nat) (d : Nat → Nat) (s : List Nat)
    (hcan : Canonical (orbit 196 t) d L) (ht : 100 ≤ t)
    (hlen : 3 ≤ s.length)
    (hfirst : s.take 3 = wordPrefix (columnSum d L) 3) :
    3 ≤ s.length ∧ Agent124.Forward.Mem Agent124.FwdW3.fset (s.take 3) := by
  refine ⟨hlen,?_⟩
  rw [hfirst]
  exact (Direct196Overflow.ForwardPrefix.late_prefix_mem t L d hcan ht).2

#print axioms guard_language_iff
#print axioms filtered_accepts_iff
#print axioms unrolling_accepts_iff
#print axioms late_canonical_guard
end Direct196Overflow.RegularPrefixGuard
