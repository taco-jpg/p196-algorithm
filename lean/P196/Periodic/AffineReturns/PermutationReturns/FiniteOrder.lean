import P196.Periodic.AffineReturns.AffineDynamics.Finite

/-! Actual finite coordinate permutations have a positive common order. -/

namespace PaperPermutationReturns

open PaperAffineRuns PaperAffineDynamics

theorem iter_injective {α : Type} (f : α → α)
    (hf : ∀ x y, f x = f y → x = y) (n : Nat) (x y : α)
    (he : iter f x n = iter f y n) : x = y := by
  induction n with
  | zero => exact he
  | succ n ih => exact ih (hf _ _ he)

theorem point_period {r : Nat} (σ : Fin r → Fin r)
    (hσ : ∀ i j, σ i = σ j → i = j) (i : Fin r) :
    ∃ p, 0 < p ∧ iter σ i p = i := by
  obtain ⟨a,b,hab,hbr,he⟩ := finite_repeat r (iter σ i)
  have he' : iter σ (iter σ i (b-a)) a = iter σ i a := by
    rw [← iter_add,show b-a+a=b by omega]
    exact he.symm
  exact ⟨b-a,by omega,iter_injective σ hσ a _ _ he'⟩

noncomputable def pointPeriod {r : Nat} (σ : Fin r → Fin r)
    (hσ : ∀ i j, σ i = σ j → i = j) (i : Fin r) : Nat :=
  Classical.choose (point_period σ hσ i)

theorem pointPeriod_spec {r : Nat} (σ : Fin r → Fin r)
    (hσ : ∀ i j, σ i = σ j → i = j) (i : Fin r) :
    0 < pointPeriod σ hσ i ∧ iter σ i (pointPeriod σ hσ i) = i :=
  Classical.choose_spec (point_period σ hσ i)

noncomputable def periodEntry {r : Nat} (σ : Fin r → Fin r)
    (hσ : ∀ i j, σ i = σ j → i = j) (i : Nat) : Nat :=
  if hi : i < r then pointPeriod σ hσ ⟨i,hi⟩ else 1

noncomputable def commonOrder {r : Nat} (σ : Fin r → Fin r)
    (hσ : ∀ i j, σ i = σ j → i = j) : Nat := prefixProduct (periodEntry σ hσ) r

theorem commonOrder_spec {r : Nat} (σ : Fin r → Fin r)
    (hσ : ∀ i j, σ i = σ j → i = j) :
    0 < commonOrder σ hσ ∧ ∀ i, iter σ i (commonOrder σ hσ) = i := by
  constructor
  · apply product_positive
    intro i hi
    simp only [periodEntry,dif_pos hi]
    exact (pointPeriod_spec σ hσ _).1
  · intro i
    have hd := term_dvd_product (periodEntry σ hσ) r i.val i.isLt
    change periodEntry σ hσ i.val ∣ commonOrder σ hσ at hd
    have he : periodEntry σ hσ i.val = pointPeriod σ hσ i := by
      simp [periodEntry,i.isLt]
    rw [he] at hd
    obtain ⟨k,hk⟩ := hd
    rw [hk]
    exact iter_period_mul σ i _ k (pointPeriod_spec σ hσ i).2

structure PermutationData (r : Nat) (A : Nat → Nat → Int) where
  permutation : Fin r → Fin r
  injective : ∀ i j, permutation i = permutation j → i = j
  surjective : ∀ j, ∃ i, permutation i = j
  matrix : ∀ i j : Fin r, A i.val j.val = if j = permutation i then 1 else 0

noncomputable def fromMatrix {r : Nat} {w : Nat → Int} {A : Nat → Nat → Int}
    (h : PermutationMatrix r w A) : PermutationData r A :=
  let σ := Classical.choose h
  let hs := Classical.choose_spec h
  ⟨σ,hs.1,hs.2.1,hs.2.2.1⟩

end PaperPermutationReturns
