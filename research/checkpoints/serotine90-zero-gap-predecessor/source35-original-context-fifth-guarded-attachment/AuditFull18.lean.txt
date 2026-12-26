import P196.Actual196NongrowthAdjacency.ZeroGapOriginal88RetainedDonorFifthZero

open DecimalDigits FoldedDecimal Lychrel196 SevenColumnProjection
open P196Research82.Source35OriginalRowIdentification
set_option autoImplicit false
set_option Elab.async false

example
    (t K e13 f13 u17c v17c w17c H17c : Nat)
    (x13 p14c q15c r16c a17c : Nat → Nat)
    (hK : 28 ≤ K)
    (hRows : DonorNongrowingRows t ((K-1)-1) x13 p14c q15c r16c a17c
      u17c v17c w17c H17c)
    (he : e13 ≤ 1)
    (hPrefix : wordPrefix (columnSum x13 ((K-1)-1)) 6 =
      [10,4,4,12,2+9*e13,8+9*f13])
    (hwOne : w17c = 1) :
    DonorNongrowingRows t ((K-1)-1) x13 p14c q15c r16c a17c u17c v17c w17c H17c ∧ columnSum p14c ((K-1)-1) 4 = 1 + 4 * e13 ∧ carry ( columnSum p14c ((K-1)-1) ) 5 = 0 ∧ carry ( columnSum p14c ((K-1)-1) ) ( ((K-1)-1) - 5 ) = e13 ∧ columnSum q15c ((K-1)-1) 4 = 2 * e13 ∧ carry ( columnSum q15c ((K-1)-1) ) 5 = 0 ∧ carry ( columnSum q15c ((K-1)-1) ) ( ((K-1)-1) - 5 ) = 0 ∧ columnSum r16c ((K-1)-1) 4 = e13 ∧ carry ( columnSum r16c ((K-1)-1) ) 5 = 0 ∧ carry ( columnSum r16c ((K-1)-1) ) ( ((K-1)-1) - 5 ) = 0 ∧ columnSum a17c ( ((K-1)-1) - 1 ) 4 = 9 + e13 ∧ carry ( columnSum a17c ( ((K-1)-1) - 1 ) ) 5 = 1 ∧ ( e13 = 0 → carry ( columnSum a17c ( ((K-1)-1) - 1 ) ) ( ( ((K-1)-1) - 1 ) - 5 ) = 1 ) ∧
    (u17c = 0 →
      ∃ d : Nat → Nat,
        Canonical (orbit 196 (t-18)) d (((K-1)-1)-1) ∧
        Admissible (((K-1)-1)-1) (columnSum d (((K-1)-1)-1)) ∧
        carry (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) = 0 ∧
        nextWidth (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) = (((K-1)-1)-1) ∧
        (∀ i, i < (((K-1)-1)-1) → nextColumns (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) i =
          columnSum a17c (((K-1)-1)-1) i) ∧
        [columnSum d (((K-1)-1)-1) 0, columnSum d (((K-1)-1)-1) 1,
          columnSum d (((K-1)-1)-1) 2, columnSum d (((K-1)-1)-1) 3] = [5,2,7,9] ∧
        [carry (columnSum d (((K-1)-1)-1)) 0, carry (columnSum d (((K-1)-1)-1)) 1,
          carry (columnSum d (((K-1)-1)-1)) 2, carry (columnSum d (((K-1)-1)-1)) 3,
          carry (columnSum d (((K-1)-1)-1)) 4] = [0,0,0,0,0] ∧
        [carry (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1), carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-1),
          carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-2), carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-3),
          carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-4)] = [0,0,0,1,1] ∧
        e13 = 0 ∧
        columnSum a17c (((K-1)-1)-1) 4 = 9 ∧
        columnSum x13 ((K-1)-1) 4 = 2 ∧
        columnSum d (((K-1)-1)-1) 4 = 9 ∧
        carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-5) = 1) := by
  exact P196.Actual196NongrowthAdjacency.ZeroGapOriginal88RetainedDonorFifthZero.original88_retained_donor_fifth_zero_of_first_bit_zero
    t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c
    hK hRows he hPrefix hwOne

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapOriginal88RetainedDonorFifthZero.original88_retained_donor_fifth_zero_of_first_bit_zero
