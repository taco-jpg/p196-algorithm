import P196.N228SpatialEightB.Peeling

/-! The precise consumer of the depth-seven retained literal domains.
Domain membership and the finite head test remain explicit premises;
the complete accepted-cycle condition is supplied by the preceding
physical prefix-certificate theorem. -/
namespace N228SpatialEightB
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The retained nonempty prefix determines the actual free head. -/
theorem bulkHead228_of_prefix_domains (R : Nat → List Nat) (s : Nat)
    (domains : Nat → List (List Nat))
    (hmem : ∀ t, t<228 → (R t).take 7 ∈ domains t)
    (hheads : ∀ t, t<228 → (domains t).all
      (fun p => decide (p.head?=some (cell t s)))=true) : BulkHead228 R s := by
  intro t ht
  have hp : ((R t).take 7).head?=some (cell t s) :=
    of_decide_eq_true (List.all_eq_true.mp (hheads t ht) _ (hmem t ht))
  cases hr : R t with
  | nil => simp only [hr,List.take_nil,List.head?_nil] at hp; contradiction
  | cons a T =>
    have ha : a=cell t s := by simpa only [hr,List.take_succ_cons,List.head?_cons,Option.some.injEq] using hp
    simp only [hr,List.tail_cons,ha]

#print axioms bulkHead228_of_prefix_domains
end N228SpatialEightB
