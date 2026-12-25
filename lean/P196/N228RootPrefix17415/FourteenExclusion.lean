import P196.N228RootPrefix17415.NinePairs
import P196.N228ClosingPrefix17415.FourteenNineExclusion
import P196.N228ClosingPrefix17415.FourteenTenExclusion

namespace N228RootPrefix17415

/-- The checked physical pair cover and both same-root fifth exclusions remove fourth14. -/
theorem first228_no_prefix1741514 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [17,4,15,14]++T := by
  intro hroot
  obtain ⟨a,b,U,hT,hab⟩ :=
    first228_prefix17415_nine_pairs Q h k (14::T) (by simpa using hroot)
  simp only [List.cons.injEq] at hT
  rcases hT with ⟨ha,hT⟩
  subst a
  subst T
  have hb : b=9 ∨ b=10 := by
    simp only [closingCompatiblePairs,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at hab
    omega
  rcases hb with rfl|rfl
  · exact N228ClosingPrefix17415.first228_no_prefix17415149 Q h k U
      (by simpa using hroot)
  · exact N228ClosingPrefix17415.first228_no_prefix174151410 Q h k U
      (by simpa using hroot)

#print axioms first228_no_prefix1741514
end N228RootPrefix17415
