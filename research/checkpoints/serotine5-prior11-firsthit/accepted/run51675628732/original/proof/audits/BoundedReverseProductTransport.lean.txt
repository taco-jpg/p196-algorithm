import P196.Actual196NongrowthAdjacency.BoundedReverseProductTransport

set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.BoundedReverseProductTransport.orbit_mul_of_reverse_product :
    ∀ (n c T : Nat),
      (∀ j : Nat, j ≤ T →
        Lychrel196.reverse10 (Lychrel196.orbit n j * c) =
          Lychrel196.reverse10 (Lychrel196.orbit n j) * c) →
      ∀ j : Nat, j ≤ T →
        Lychrel196.orbit (n * c) j = Lychrel196.orbit n j * c)

#check (P196.Actual196NongrowthAdjacency.BoundedReverseProductTransport.palindrome_iff_of_reverse_product :
    ∀ (n c T : Nat),
      (∀ j : Nat, j ≤ T →
        Lychrel196.reverse10 (Lychrel196.orbit n j * c) =
          Lychrel196.reverse10 (Lychrel196.orbit n j) * c) →
      0 < c →
      ∀ j : Nat, j ≤ T →
        (Lychrel196.Palindrome (Lychrel196.orbit (n * c) j) ↔
          Lychrel196.Palindrome (Lychrel196.orbit n j)))

#check (P196.Actual196NongrowthAdjacency.BoundedReverseProductTransport.first_hit_iff_of_reverse_product :
    ∀ (n c T : Nat),
      (∀ j : Nat, j ≤ T →
        Lychrel196.reverse10 (Lychrel196.orbit n j * c) =
          Lychrel196.reverse10 (Lychrel196.orbit n j) * c) →
      0 < c →
      ((Lychrel196.Palindrome (Lychrel196.orbit (n * c) T) ∧
        ∀ j : Nat, j < T →
          ¬ Lychrel196.Palindrome (Lychrel196.orbit (n * c) j)) ↔
       (Lychrel196.Palindrome (Lychrel196.orbit n T) ∧
        ∀ j : Nat, j < T →
          ¬ Lychrel196.Palindrome (Lychrel196.orbit n j))))

#print axioms P196.Actual196NongrowthAdjacency.BoundedReverseProductTransport.orbit_mul_of_reverse_product
#print axioms P196.Actual196NongrowthAdjacency.BoundedReverseProductTransport.palindrome_iff_of_reverse_product
#print axioms P196.Actual196NongrowthAdjacency.BoundedReverseProductTransport.first_hit_iff_of_reverse_product
