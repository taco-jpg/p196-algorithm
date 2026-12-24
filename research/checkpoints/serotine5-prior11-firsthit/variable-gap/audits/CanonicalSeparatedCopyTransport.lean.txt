import P196.Actual196NongrowthAdjacency.CanonicalSeparatedCopyTransport

set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.CanonicalSeparatedCopyTransport.reverse_mul_ten_pow_add_one :
    ∀ (n : Nat) (d : Nat → Nat) (L g : Nat),
      (0 < L ∧ (∀ i : Nat, i < L → d i ≤ 9) ∧
        0 < d (L - 1) ∧ DecimalDigits.value d L = n) →
      L ≤ g →
      Lychrel196.reverse10 (n * (10 ^ g + 1)) =
        Lychrel196.reverse10 n * (10 ^ g + 1))

#check (P196.Actual196NongrowthAdjacency.CanonicalSeparatedCopyTransport.first_hit_mul_ten_pow_add_one_of_canonical :
    ∀ (n g T : Nat),
      (∀ j : Nat, j ≤ T →
        ∃ (d : Nat → Nat) (L : Nat),
          (0 < L ∧ (∀ i : Nat, i < L → d i ≤ 9) ∧
            0 < d (L - 1) ∧ DecimalDigits.value d L = Lychrel196.orbit n j) ∧
          L ≤ g) →
      (Lychrel196.reverse10 (Lychrel196.orbit n T) = Lychrel196.orbit n T ∧
        ∀ j : Nat, j < T →
          ¬ (Lychrel196.reverse10 (Lychrel196.orbit n j) = Lychrel196.orbit n j)) →
      (Lychrel196.reverse10 (Lychrel196.orbit (n * (10 ^ g + 1)) T) =
          Lychrel196.orbit (n * (10 ^ g + 1)) T ∧
        ∀ j : Nat, j < T →
          ¬ (Lychrel196.reverse10 (Lychrel196.orbit (n * (10 ^ g + 1)) j) =
            Lychrel196.orbit (n * (10 ^ g + 1)) j)))

#print axioms P196.Actual196NongrowthAdjacency.CanonicalSeparatedCopyTransport.reverse_mul_ten_pow_add_one
#print axioms P196.Actual196NongrowthAdjacency.CanonicalSeparatedCopyTransport.first_hit_mul_ten_pow_add_one_of_canonical
