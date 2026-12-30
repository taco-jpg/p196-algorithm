import P196.Direct196Nongrowth.Earlier000TenOneSixZeroAncestorSeventh
open DecimalDigits FoldedDecimal NormalizationBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (q u : Nat → Nat) (K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u)
    (hK : 8 ≤ K) (hLK : L = K + 1)
    (hGrow : carry q K = 1)
    (hMap : ∀ i, i < L → nextColumns q K i = u i)
    (hQ6 : q 6 = 0) (hQL7 : carry q 7 = 0)
    (hUB7 : carry u (L - 7) = 1) :
    q 7 = 9 ∨ q 7 = 18 :=
  P196.Direct196Nongrowth.Earlier000TenOneSixZeroAncestorSeventh.physical_zero_source_high_output_seventh q u K L hq hu hK hLK hGrow hMap hQ6 hQL7 hUB7

#print axioms P196.Direct196Nongrowth.Earlier000TenOneSixZeroAncestorSeventh.physical_zero_source_high_output_seventh

example
    (s q : Nat → Nat) (J K : Nat)
    (hs : Admissible J s) (hJ : 8 ≤ J) (hKJ : K = J)
    (hFlat : carry s J = 0)
    (hMap : ∀ i, i < K → nextColumns s J i = q i)
    (hS5 : s 5 = 11) (hSB6 : carry s (J - 6) = 1)
    (hQ6 : q 6 = 0) (hQ7 : q 7 = 9 ∨ q 7 = 18) :
    s 6 = 9 ∧ carry s 7 = 1 ∧ carry s (J - 7) = 1 ∧
    ((q 7 = 9 ∧ s 7 = 14 ∧ carry s (J - 8) = 0) ∨
     (q 7 = 18 ∧ s 7 = 18 ∧ carry s (J - 8) = 1)) ∧
    14 ≤ s 7 :=
  P196.Direct196Nongrowth.Earlier000TenOneSixZeroAncestorSeventh.physical_eleven_zero_ancestor_seventh_lower s q J K hs hJ hKJ hFlat hMap hS5 hSB6 hQ6 hQ7

#print axioms P196.Direct196Nongrowth.Earlier000TenOneSixZeroAncestorSeventh.physical_eleven_zero_ancestor_seventh_lower

