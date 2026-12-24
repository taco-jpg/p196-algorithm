import P196.NeutralNineBoundaryClock.NineteenLiteral.Domain

/-! The complete eighteen-tail literal domain has 19 * 19 * 76 starts.
Each word is `[a,b] ++ replicate 18 9`, with both coefficients below 19.
Every start uses the accepted original trajectory predicate unchanged.
No carry, charge, or boundary-clock restriction narrows this domain.
The only result here is conditional on the exact survivor list being empty. -/
namespace NeutralNineBoundaryClock.EighteenLiteral

set_option autoImplicit false
set_option Elab.async false

/-- Every coefficient pair and every literal exterior phase. -/
def literalStarts : List (Nat × Nat × Nat) :=
  (List.range 19).flatMap fun a =>
    (List.range 19).flatMap fun b =>
      (List.range 76).map fun t => (a,b,t)

/-- Keep precisely those starts passing all 228 original guarded edges. -/
def survivors : List (Nat × Nat × Nat) :=
  literalStarts.filter fun abt =>
    NeutralNineBoundaryClock.NineteenLiteral.originalFollows 228 abt.2.2
      ([abt.1,abt.2.1]++List.replicate 18 9)

/-- Extract the original rejection from an explicit empty-list certificate.
No numerical emptiness assertion is made by this conditional theorem. -/
theorem rejects_of_survivors_nil (hempty : survivors = [])
    (a b t : Nat) (ha : a < 19) (hb : b < 19) (ht : t < 76) :
    NeutralNineBoundaryClock.NineteenLiteral.originalFollows 228 t
      ([a,b]++List.replicate 18 9) = false := by
  cases hf : NeutralNineBoundaryClock.NineteenLiteral.originalFollows 228 t
      ([a,b]++List.replicate 18 9) with
  | false => rfl
  | true =>
    have hstart : (a,b,t) ∈ literalStarts := by
      exact List.mem_flatMap.mpr
        ⟨a, List.mem_range.mpr ha, List.mem_flatMap.mpr
          ⟨b, List.mem_range.mpr hb,
            List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩⟩⟩
    have hsurvive : (a,b,t) ∈ survivors := by
      exact List.mem_filter.mpr ⟨hstart,hf⟩
    rw [hempty] at hsurvive
    exact False.elim (List.not_mem_nil hsurvive)

#print axioms rejects_of_survivors_nil

end NeutralNineBoundaryClock.EighteenLiteral
