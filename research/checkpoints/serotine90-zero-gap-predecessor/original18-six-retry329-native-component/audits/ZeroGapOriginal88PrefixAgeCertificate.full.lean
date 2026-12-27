import P196.Actual196NongrowthAdjacency.ZeroGapOriginal88PrefixAgeCertificate

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open P196Research82.Source35OriginalRowIdentification
open P196.Actual196NongrowthAdjacency.ZeroGapOriginal88PrefixAgeCertificate

set_option autoImplicit false
set_option Elab.async false

example :
    EarlyHeadFourWordCertificate earlyDigits := by
  exact P196.Actual196NongrowthAdjacency.ZeroGapOriginal88PrefixAgeCertificate.actual196_early_head_four_word_certificate

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapOriginal88PrefixAgeCertificate.actual196_early_head_four_word_certificate

example
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 n) d L)
    (hL : 4 ≤ L)
    (hPrefix : wordPrefix (columnSum d L) 4 = [10,4,4,12]) :
    97 ≤ n := by
  exact P196.Actual196NongrowthAdjacency.ZeroGapOriginal88PrefixAgeCertificate.actual196_ten_four_four_twelve_prefix_time_ge97 n d L hd hL hPrefix

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapOriginal88PrefixAgeCertificate.actual196_ten_four_four_twelve_prefix_time_ge97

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
    DonorNongrowingRows t ((K-1)-1) x13 p14c q15c r16c a17c
      u17c v17c w17c H17c ∧
    e13 ≤ 1 ∧
    wordPrefix (columnSum x13 ((K-1)-1)) 6 =
      [10,4,4,12,2+9*e13,8+9*f13] ∧
    w17c = 1 ∧
    Canonical (orbit 196 ((t-14)+1)) x13 ((K-1)-1) ∧
    4 ≤ (K-1)-1 ∧
    wordPrefix (columnSum x13 ((K-1)-1)) 4 = [10,4,4,12] ∧
    (97 ≤ (t-14)+1 → 110 ≤ t) ∧
    97 ≤ (t-14)+1 ∧
    110 ≤ t := by
  exact P196.Actual196NongrowthAdjacency.ZeroGapOriginal88PrefixAgeCertificate.original88_retained_head_four_forces_late_time t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c hK hRows he hPrefix hwOne

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapOriginal88PrefixAgeCertificate.original88_retained_head_four_forces_late_time

