import P196.Actual196NongrowthAdjacency.NineRuns

/-!
Every positive number of neutral-nine edges has exactly the same finite
product-state relation. This is the explicit converse to run contraction.
The constructed intermediate states are finite-relation witnesses only;
there is no claim that they are realized by an ordinary integer profile.
-/
namespace P196.Actual196NongrowthAdjacency
open P196.Agent9.InverseFibers
set_option Elab.async false

/-- Expand one nine edge to any prescribed positive length, retaining both
endpoints. The proof reuses the accepted two-edge factorization. -/
theorem nine_chain_expand (n : Nat) (hn : 0 < n)
    (p q : ProductState) (hpq : edgeB 9 p q = true) :
    ∃ v : Nat → ProductState,
      v 0 = p ∧ v n = q ∧
      ∀ i, i < n → edgeB 9 (v i) (v (i + 1)) = true := by
  induction n generalizing p q with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      refine ⟨fun i => if i = 0 then p else q, ?_, ?_, ?_⟩
      · simp
      · simp
      · intro i hi
        have hi0 : i = 0 := by omega
        subst i
        simpa using hpq
    · obtain ⟨r, hpr, hrq⟩ := (nine_edge_idempotent p q).mpr hpq
      obtain ⟨v, hv0, hvn, hv⟩ := ih (by omega) r q hrq
      let w : Nat → ProductState
        | 0 => p
        | j + 1 => v j
      refine ⟨w, rfl, ?_, ?_⟩
      · exact hvn
      · intro i hi
        cases i with
        | zero => simpa only [w, hv0] using hpr
        | succ j =>
          have hj : j < n := by omega
          exact hv j hj

/-- The exact endpoint relation is independent of every positive run length. -/
theorem nine_positive_chain_iff (n : Nat) (hn : 0 < n)
    (p q : ProductState) :
    (∃ v : Nat → ProductState,
      v 0 = p ∧ v n = q ∧
      ∀ i, i < n → edgeB 9 (v i) (v (i + 1)) = true) ↔
      edgeB 9 p q = true := by
  constructor
  · rintro ⟨v, hv0, hvn, hv⟩
    have h := nine_chain_contract v n hn hv
    simpa only [hv0, hvn] using h
  · intro h
    exact nine_chain_expand n hn p q h

/-- The saved108-pair table is exact for every positive run length in the
finite product relation, with the SAME states at both flank interfaces. -/
theorem nine_flanks_run_iff (x y : Symbol) (n : Nat) (hn : 0 < n) :
    NineFlanks x.val y.val ↔
      ∃ (p s : ProductState) (v : Nat → ProductState),
        edgeB x p (v 0) = true ∧
        (∀ i, i < n → edgeB 9 (v i) (v (i + 1)) = true) ∧
        edgeB y (v n) s = true := by
  constructor
  · intro h
    obtain ⟨p, q, r, s, hx, h9, hy⟩ := (nine_flanks_iff x y).mp h
    obtain ⟨v, hv0, hvn, hv⟩ := nine_chain_expand n hn q r h9
    refine ⟨p, s, v, ?_, hv, ?_⟩
    · simpa only [hv0] using hx
    · simpa only [hvn] using hy
  · rintro ⟨p, s, v, hx, h9, hy⟩
    exact nine_run_flanks x y p s v n hn hx h9 hy

#print axioms nine_chain_expand
#print axioms nine_positive_chain_iff
#print axioms nine_flanks_run_iff

end P196.Actual196NongrowthAdjacency
