import Std

/-! Zero rank is allowed only after an exact retained-ID lookup.
Every complete edge check must use certifiedRank itself. -/
namespace P196.CertifiedKeptRank
set_option autoImplicit false
set_option Elab.async false

def checkedLookup {n k : Nat} (kept : Fin k → Fin n)
    (candidate : Fin n → Option (Fin k)) (i : Fin n) : Option (Fin k) :=
  match candidate i with
  | none => none
  | some j => if kept j=i then some j else none

theorem checkedLookup_sound {n k : Nat} (kept : Fin k → Fin n)
    (candidate : Fin n → Option (Fin k)) (i : Fin n) (j : Fin k)
    (h : checkedLookup kept candidate i=some j) : kept j=i := by
  cases hc : candidate i with
  | none => simp [checkedLookup,hc] at h
  | some q =>
      by_cases he : kept q=i
      · have hq : q=j := by simpa [checkedLookup,hc,he] using h
        simpa only [hq] using he
      · simp [checkedLookup,hc,he] at h

theorem checkedLookup_inverse {n k : Nat} (kept : Fin k → Fin n)
    (candidate : Fin n → Option (Fin k)) (j : Fin k)
    (h : candidate (kept j)=some j) :
    checkedLookup kept candidate (kept j)=some j := by
  simp [checkedLookup,h]

def certifiedRank {n k : Nat} (rawRank : Fin n → Nat)
    (kept : Fin k → Fin n) (candidate : Fin n → Option (Fin k))
    (i : Fin n) : Nat :=
  if rawRank i=0 then
    match checkedLookup kept candidate i with
    | none => 1
    | some _ => 0
  else rawRank i

theorem certifiedRank_zero_cover {n k : Nat} (rawRank : Fin n → Nat)
    (kept : Fin k → Fin n) (candidate : Fin n → Option (Fin k)) :
    ∀ i, certifiedRank rawRank kept candidate i=0 → ∃ j, kept j=i := by
  intro i h
  by_cases hz : rawRank i=0
  · cases hc : checkedLookup kept candidate i with
    | none => simp [certifiedRank,hz,hc] at h
    | some j => exact ⟨j,checkedLookup_sound kept candidate i j hc⟩
  · have he : rawRank i=0 := by simpa [certifiedRank,hz] using h
    exact False.elim (hz he)

#print axioms checkedLookup_sound
#print axioms checkedLookup_inverse
#print axioms certifiedRank_zero_cover
end P196.CertifiedKeptRank
