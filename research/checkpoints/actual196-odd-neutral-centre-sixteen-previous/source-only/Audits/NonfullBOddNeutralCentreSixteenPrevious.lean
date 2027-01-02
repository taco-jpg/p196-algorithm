import P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreFourExcluded
import P196.Actual196NongrowthAdjacency.NonfullBSimultaneousShiftedCentres
import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.OddNeutralCentreGrowthArithmetic
import P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreNextBand
import P196.Actual196NongrowthAdjacency.OddNeutralCentreSixteenArithmetic
import P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreSixteenPrevious



namespace P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages.ImportedAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBActualLowOneAncestry
open P196.Actual196NongrowthAdjacency.NonfullBGlobalPalindromeConstraints
open P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages

set_option autoImplicit false
set_option Elab.async false

theorem imported_contract_0 (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18) :
    ∀ i, i ≤ L → carry q i ≤ 1 :=
  DecimalDigits.carry_bounded q L hq

example (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18) :
    ∀ i, i ≤ L → carry q i ≤ 1 := by
  exact imported_contract_0 q L hq

#check imported_contract_0
#print axioms imported_contract_0

theorem imported_contract_1 (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) : Admissible L (columnSum d L) :=
  NormalizationBridge.canonical_admissible n d L hc

example (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) : Admissible L (columnSum d L) := by
  exact imported_contract_1 n d L hc

#check imported_contract_1
#print axioms imported_contract_1

theorem imported_contract_2 (q : Nat → Nat) (L k : Nat)
    (ha : Admissible L q) (hk : k ≤ L) :
    forwardPrefix (wordPrefix q k) (DecimalDigits.carry q (L - k)) =
      wordPrefix (nextColumns q L) k :=
  SevenColumnProjection.actual_forwardPrefix q L k ha hk

example (q : Nat → Nat) (L k : Nat)
    (ha : Admissible L q) (hk : k ≤ L) :
    forwardPrefix (wordPrefix q k) (DecimalDigits.carry q (L - k)) =
      wordPrefix (nextColumns q L) k := by
  exact imported_contract_2 q L k ha hk

#check imported_contract_2
#print axioms imported_contract_2

theorem imported_contract_3 (q : Nat → Nat) (L : Nat) :
    DecimalDigits.carry q (L - L) = 0 :=
  SevenColumnProjection.actual_full_width_inner_carry q L

example (q : Nat → Nat) (L : Nat) :
    DecimalDigits.carry q (L - L) = 0 := by
  exact imported_contract_3 q L

#check imported_contract_3
#print axioms imported_contract_3

theorem imported_contract_4
    (p : Nat → Nat) (L i lo hi y : Nat)
    (ha : Admissible L p) (hfit : i < L) (hng : carry p L = 0)
    (hl : carry p i = lo) (hh : carry p (L-i) = hi)
    (hy : nextColumns p L i = y) :
    globalPostOriginal[NgCell] (p i) lo hi y (carry p (i+1)) (carry p (L-(i+1))) :=
  globalPostOriginal[ng_cell] p L i lo hi y ha hfit hng hl hh hy

example
    (p : Nat → Nat) (L i lo hi y : Nat)
    (ha : Admissible L p) (hfit : i < L) (hng : carry p L = 0)
    (hl : carry p i = lo) (hh : carry p (L-i) = hi)
    (hy : nextColumns p L i = y) :
    globalPostOriginal[NgCell] (p i) lo hi y (carry p (i+1)) (carry p (L-(i+1))) := by
  exact imported_contract_4 p L i lo hi y ha hfit hng hl hh hy

#check imported_contract_4
#print axioms imported_contract_4

theorem imported_contract_5 (x a b : Nat)
    (h : globalPostOriginal[NgCell] x 0 0 0 a b) : x=0 ∧ a=0 ∧ b=0 :=
  globalPostOriginal[ng_zero_zero_zero] x a b h

example (x a b : Nat)
    (h : globalPostOriginal[NgCell] x 0 0 0 a b) : x=0 ∧ a=0 ∧ b=0 := by
  exact imported_contract_5 x a b h

#check imported_contract_5
#print axioms imported_contract_5

theorem imported_contract_6 (x a b : Nat)
    (h : globalPostOriginal[NgCell] x 0 1 0 a b) : x=10 ∧ a=1 ∧ b=0 :=
  globalPostOriginal[ng_zero_one_zero] x a b h

example (x a b : Nat)
    (h : globalPostOriginal[NgCell] x 0 1 0 a b) : x=10 ∧ a=1 ∧ b=0 := by
  exact imported_contract_6 x a b h

#check imported_contract_6
#print axioms imported_contract_6

theorem imported_contract_7 (x a b : Nat)
    (h : globalPostOriginal[NgCell] x 1 1 0 a b) : x=9 ∧ a=1 ∧ b=1 :=
  globalPostOriginal[ng_one_one_zero] x a b h

example (x a b : Nat)
    (h : globalPostOriginal[NgCell] x 1 1 0 a b) : x=9 ∧ a=1 ∧ b=1 := by
  exact imported_contract_7 x a b h

#check imported_contract_7
#print axioms imported_contract_7

theorem imported_contract_8
    (x lo hi y a b : Nat) (h : globalPostOriginal[NgCell] x lo hi y a b)
    (positive : 1≤y) (bound : y≤17) (notNine : y≠9) (lobit : lo<2) :
    x=10*hi+(y-lo)/2 ∧ b=(y-lo)%2 ∧ a=hi :=
  globalPostOriginal[ng_old_inverse] x lo hi y a b h positive bound notNine lobit

example
    (x lo hi y a b : Nat) (h : globalPostOriginal[NgCell] x lo hi y a b)
    (positive : 1≤y) (bound : y≤17) (notNine : y≠9) (lobit : lo<2) :
    x=10*hi+(y-lo)/2 ∧ b=(y-lo)%2 ∧ a=hi := by
  exact imported_contract_8 x lo hi y a b h positive bound notNine lobit

#check imported_contract_8
#print axioms imported_contract_8

theorem imported_contract_9
    (t L m : Nat) (d e f g u v : Nat → Nat)
    (history : NonfullBActualHistory t L m d e f g u v) :
    NonfullBActualHistory t L m d e f g u v ∧
      columnSum d L 0 = 11 ∧
      ∀ i, i < L → columnSum d L i = 0 ∨ columnSum d L i = 11 :=
  P196.Actual196NongrowthAdjacency.NonfullBGlobalPalindromeConstraints.supplied_nonfull_B_full_column_palindrome t L m d e f g u v history

example
    (t L m : Nat) (d e f g u v : Nat → Nat)
    (history : NonfullBActualHistory t L m d e f g u v) :
    NonfullBActualHistory t L m d e f g u v ∧
      columnSum d L 0 = 11 ∧
      ∀ i, i < L → columnSum d L i = 0 ∨ columnSum d L i = 11 := by
  exact imported_contract_9 t L m d e f g u v history

#check imported_contract_9
#print axioms imported_contract_9

example (x lo hi y a b : Nat) : globalPostOriginal[NgCell] x lo hi y a b =
    (x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧
  a = (x + lo) / 10 ∧ hi = (x + b) / 10 ∧
  y + 10 * (a + hi) = 2 * x + lo + b) := rfl

end P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages.ImportedAudit

namespace P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages.FullAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBActualLowOneAncestry
open P196.Actual196NongrowthAdjacency.NonfullBGlobalPalindromeConstraints
open P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages

set_option autoImplicit false
set_option Elab.async false

macro "globalPostOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

example (K : Nat) (S T : Nat → Nat) : P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages.FullColumnImage K S T =
    ((∀ n, n≤K →
    forwardPrefix (wordPrefix S n) (carry S (K-n)) = wordPrefix T n) ∧
  forwardPrefix (wordPrefix S K) 0 = wordPrefix T K) := rfl

#check P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages.FullColumnImage
#print axioms P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages.FullColumnImage

theorem audit_segment_same
    (S T : Nat → Nat) (start n : Nat)
    (same : ∀ j, j<n → S (start+j)=T (start+j)) :
    segment S start n = segment T start n :=
  globalPostOwn[segment_same] S T start n same

example
    (S T : Nat → Nat) (start n : Nat)
    (same : ∀ j, j<n → S (start+j)=T (start+j)) :
    segment S start n = segment T start n := by
  exact audit_segment_same S T start n same

#check audit_segment_same
#print axioms audit_segment_same

example
    (K W : Nat) (S T : Nat → Nat)
    (admissible : Admissible K S) (wide : K≤W)
    (mapped : ∀ i, i<W → nextColumns S K i=T i) :
    FullColumnImage K S T := by
  exact P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages.same_actual_full_column_image K W S T admissible wide mapped

#check P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages.same_actual_full_column_image
#print axioms P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages.same_actual_full_column_image

theorem audit_zero_eleven_preimage
    (x lo hi y a b : Nat)
    (lowBit : lo≤1) (highBit : hi≤1)
    (cell : globalPostOriginal[NgCell] x lo hi y a b)
    (letter : y=0 ∨ y=11) :
    (y=0 ∧ (x=0 ∨ x=9 ∨ x=10)) ∨
      (y=11 ∧ (x=5 ∨ x=15)) :=
  globalPostOwn[zero_eleven_preimage] x lo hi y a b lowBit highBit cell letter

example
    (x lo hi y a b : Nat)
    (lowBit : lo≤1) (highBit : hi≤1)
    (cell : globalPostOriginal[NgCell] x lo hi y a b)
    (letter : y=0 ∨ y=11) :
    (y=0 ∧ (x=0 ∨ x=9 ∨ x=10)) ∨
      (y=11 ∧ (x=5 ∨ x=15)) := by
  exact audit_zero_eleven_preimage x lo hi y a b lowBit highBit cell letter

#check audit_zero_eleven_preimage
#print axioms audit_zero_eleven_preimage

theorem audit_post_terminal_two_zero_cells_impossible
    (E O E1 O1 el er ol orr el1 er1 ol1 or1 : Nat)
    (first : globalPostOriginal[NgCell] E 0 0 0 el er)
    (second : globalPostOriginal[NgCell] O 0 1 E ol orr)
    (followingFirst : globalPostOriginal[NgCell] E1 el er 0 el1 er1)
    (followingSecond : globalPostOriginal[NgCell] O1 ol orr E1 ol1 or1) : False :=
  globalPostOwn[post_terminal_two_zero_cells_impossible] E O E1 O1 el er ol orr el1 er1 ol1 or1 first second followingFirst followingSecond

example
    (E O E1 O1 el er ol orr el1 er1 ol1 or1 : Nat)
    (first : globalPostOriginal[NgCell] E 0 0 0 el er)
    (second : globalPostOriginal[NgCell] O 0 1 E ol orr)
    (followingFirst : globalPostOriginal[NgCell] E1 el er 0 el1 er1)
    (followingSecond : globalPostOriginal[NgCell] O1 ol orr E1 ol1 or1) : False := by
  exact audit_post_terminal_two_zero_cells_impossible E O E1 O1 el er ol orr el1 er1 ol1 or1 first second followingFirst followingSecond

#check audit_post_terminal_two_zero_cells_impossible
#print axioms audit_post_terminal_two_zero_cells_impossible

example
    (t L m : Nat) (d e f g u v : Nat → Nat)
    (history : NonfullBActualHistory t L m d e f g u v) :
    NonfullBActualHistory t L m d e f g u v ∧
    (columnSum d L 0=11 ∧
      ∀ i, i<L → columnSum d L i=0 ∨ columnSum d L i=11) ∧
    FullColumnImage L (columnSum e L) (columnSum d L) ∧
    FullColumnImage L (columnSum f L) (columnSum e L) ∧
    FullColumnImage L (columnSum g L) (columnSum f L) ∧
    FullColumnImage (L-1) (columnSum u (L-1)) (columnSum g L) ∧
    FullColumnImage (L-2) (columnSum v (L-2)) (columnSum u (L-1)) ∧
    (∀ i, i<L →
      (columnSum d L i=0 ∧
        (columnSum e L i=0 ∨ columnSum e L i=9 ∨ columnSum e L i=10)) ∨
      (columnSum d L i=11 ∧
        (columnSum e L i=5 ∨ columnSum e L i=15))) ∧
    (∀ i, i+1<L →
      carry (columnSum e L) i=0 →
      carry (columnSum e L) (L-i)=0 →
      carry (columnSum f L) i=0 →
      carry (columnSum f L) (L-i)=1 →
      columnSum d L i=11 ∨ columnSum d L (i+1)=11) := by
  exact P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages.supplied_nonfull_B_global_preimages t L m d e f g u v history

#check P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages.supplied_nonfull_B_global_preimages
#print axioms P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages.supplied_nonfull_B_global_preimages

example
    (t L m J : Nat) (d e f g u v e6 e7 e8 q : Nat → Nat)
    (history : NonfullBActualHistory t L m d e f g u v)
    (earlier : NineSeventeenOneEarlier (t-5) (L-2) J v e6 e7 e8 q) :
    (NonfullBActualHistory t L m d e f g u v ∧
    (columnSum d L 0=11 ∧
      ∀ i, i<L → columnSum d L i=0 ∨ columnSum d L i=11) ∧
    FullColumnImage L (columnSum e L) (columnSum d L) ∧
    FullColumnImage L (columnSum f L) (columnSum e L) ∧
    FullColumnImage L (columnSum g L) (columnSum f L) ∧
    FullColumnImage (L-1) (columnSum u (L-1)) (columnSum g L) ∧
    FullColumnImage (L-2) (columnSum v (L-2)) (columnSum u (L-1)) ∧
    (∀ i, i<L →
      (columnSum d L i=0 ∧
        (columnSum e L i=0 ∨ columnSum e L i=9 ∨ columnSum e L i=10)) ∨
      (columnSum d L i=11 ∧
        (columnSum e L i=5 ∨ columnSum e L i=15))) ∧
    (∀ i, i+1<L →
      carry (columnSum e L) i=0 →
      carry (columnSum e L) (L-i)=0 →
      carry (columnSum f L) i=0 →
      carry (columnSum f L) (L-i)=1 →
      columnSum d L i=11 ∨ columnSum d L (i+1)=11)) ∧
    NineSeventeenOneEarlier (t-5) (L-2) J v e6 e7 e8 q ∧
    Canonical (orbit 196 (t-6)) e6 (L-2) ∧
    Canonical (orbit 196 (t-7)) e7 (L-2) ∧
    Canonical (orbit 196 (t-8)) e8 (L-2) ∧
    Canonical (orbit 196 (t-9)) q J ∧
    FullColumnImage (L-2) (columnSum e6 (L-2)) (columnSum v (L-2)) ∧
    FullColumnImage (L-2) (columnSum e7 (L-2)) (columnSum e6 (L-2)) ∧
    FullColumnImage (L-2) (columnSum e8 (L-2)) (columnSum e7 (L-2)) ∧
    FullColumnImage J (columnSum q J) (columnSum e8 (L-2)) := by
  exact P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages.supplied_nonfull_B_same_earlier_global_images t L m J d e f g u v e6 e7 e8 q history earlier

#check P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages.supplied_nonfull_B_same_earlier_global_images
#print axioms P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages.supplied_nonfull_B_same_earlier_global_images

end P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages.FullAudit

namespace P196.Actual196NongrowthAdjacency.NonfullBGlobalEarlierTripleImages.FullAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBActualLowOneAncestry
open P196.Actual196NongrowthAdjacency.NonfullBGlobalPalindromeConstraints
open P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBGlobalEarlierTripleImages

set_option autoImplicit false
set_option Elab.async false

example
    (t L m J b n C A D : Nat)
    (d e f g u v e6 e7 e8 q ee ff gg : Nat → Nat)
    (history : NonfullBActualHistory t L m d e f g u v)
    (earlier : NineSeventeenOneEarlier (t-5) (L-2) J v e6 e7 e8 q)
    (oldest : LargeEighteenEarlier ((t-5)-4) J b n C A D q ee ff gg) :
    ((NonfullBActualHistory t L m d e f g u v ∧
    (columnSum d L 0=11 ∧
      ∀ i, i<L → columnSum d L i=0 ∨ columnSum d L i=11) ∧
    FullColumnImage L (columnSum e L) (columnSum d L) ∧
    FullColumnImage L (columnSum f L) (columnSum e L) ∧
    FullColumnImage L (columnSum g L) (columnSum f L) ∧
    FullColumnImage (L-1) (columnSum u (L-1)) (columnSum g L) ∧
    FullColumnImage (L-2) (columnSum v (L-2)) (columnSum u (L-1)) ∧
    (∀ i, i<L →
      (columnSum d L i=0 ∧
        (columnSum e L i=0 ∨ columnSum e L i=9 ∨ columnSum e L i=10)) ∨
      (columnSum d L i=11 ∧
        (columnSum e L i=5 ∨ columnSum e L i=15))) ∧
    (∀ i, i+1<L →
      carry (columnSum e L) i=0 →
      carry (columnSum e L) (L-i)=0 →
      carry (columnSum f L) i=0 →
      carry (columnSum f L) (L-i)=1 →
      columnSum d L i=11 ∨ columnSum d L (i+1)=11)) ∧
    NineSeventeenOneEarlier (t-5) (L-2) J v e6 e7 e8 q ∧
    Canonical (orbit 196 (t-6)) e6 (L-2) ∧
    Canonical (orbit 196 (t-7)) e7 (L-2) ∧
    Canonical (orbit 196 (t-8)) e8 (L-2) ∧
    Canonical (orbit 196 (t-9)) q J ∧
    FullColumnImage (L-2) (columnSum e6 (L-2)) (columnSum v (L-2)) ∧
    FullColumnImage (L-2) (columnSum e7 (L-2)) (columnSum e6 (L-2)) ∧
    FullColumnImage (L-2) (columnSum e8 (L-2)) (columnSum e7 (L-2)) ∧
    FullColumnImage J (columnSum q J) (columnSum e8 (L-2))) ∧
    LargeEighteenEarlier ((t-5)-4) J b n C A D q ee ff gg ∧
    Canonical (orbit 196 (t-10)) ee J ∧
    Canonical (orbit 196 (t-11)) ff J ∧
    Canonical (orbit 196 (t-12)) gg J ∧
    FullColumnImage J (columnSum ee J) (columnSum q J) ∧
    FullColumnImage J (columnSum ff J) (columnSum ee J) ∧
    FullColumnImage J (columnSum gg J) (columnSum ff J) := by
  exact P196.Actual196NongrowthAdjacency.NonfullBGlobalEarlierTripleImages.supplied_nonfull_B_same_older_triple_images t L m J b n C A D d e f g u v e6 e7 e8 q ee ff gg history earlier oldest

#check P196.Actual196NongrowthAdjacency.NonfullBGlobalEarlierTripleImages.supplied_nonfull_B_same_older_triple_images
#print axioms P196.Actual196NongrowthAdjacency.NonfullBGlobalEarlierTripleImages.supplied_nonfull_B_same_older_triple_images

end P196.Actual196NongrowthAdjacency.NonfullBGlobalEarlierTripleImages.FullAudit

namespace P196.Actual196NongrowthAdjacency.NonfullBSimultaneousShiftedCentres.ImportedCentres

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open P196.Actual196NongrowthAdjacency.NonfullBActualLowOneAncestry
open P196.Actual196NongrowthAdjacency.NonfullBGlobalPalindromeConstraints
open P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages
open P196.Actual196NongrowthAdjacency.NonfullBGlobalEarlierTripleImages
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry


set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (k : Nat) :
    carry q k = carry q (2 * k - k) := by
  exact FoldedDecimal.even_center_carry q k

#check FoldedDecimal.even_center_carry
#print axioms FoldedDecimal.even_center_carry

example (q : Nat → Nat) (k : Nat) :
    carry q (2 * k + 1 - k) = (q k + carry q k) / 10 := by
  exact FoldedDecimal.odd_center_carry q k

#check FoldedDecimal.odd_center_carry
#print axioms FoldedDecimal.odd_center_carry

example (q : Nat → Nat) (k : Nat)
    (hc : carry q (2 * k + 1) = 0) :
    nextColumns q (2 * k + 1) k = 2 * ((q k + carry q k) % 10) := by
  exact FoldedDecimal.odd_center_no_overflow q k hc

#check FoldedDecimal.odd_center_no_overflow
#print axioms FoldedDecimal.odd_center_no_overflow

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =
      2 * q i + carry q i + carry q (L - 1 - i) := by
  exact FoldedDecimal.next_column_no_overflow q L i hi hs hc

#check FoldedDecimal.next_column_no_overflow
#print axioms FoldedDecimal.next_column_no_overflow

example (q : Nat → Nat) (k : Nat)
    (hc : carry q (2 * k) = 1) :
    nextColumns q (2 * k) k = 2 * extended q (2 * k) k := by
  exact FoldedDecimal.even_center_overflow q k hc

#check FoldedDecimal.even_center_overflow
#print axioms FoldedDecimal.even_center_overflow

example (q : Nat → Nat) (k : Nat)
    (hc : carry q (2 * k + 1) = 1) :
    nextColumns q (2 * k + 1) k =
      (q k + carry q k) % 10 + extended q (2 * k + 1) (k + 1) := by
  exact FoldedDecimal.odd_center_overflow q k hc

#check FoldedDecimal.odd_center_overflow
#print axioms FoldedDecimal.odd_center_overflow

example
    (t L m : Nat) (d e f g u v : Nat → Nat)
    (history : NonfullBActualHistory t L m d e f g u v) :
    (NonfullBActualHistory t L m d e f g u v ∧
      columnSum d L 0 = 11 ∧
      ∀ i, i < L → columnSum d L i = 0 ∨ columnSum d L i = 11) ∧
    (∀ h, L = 2 * h + 1 →
      columnSum d L h = 0 ∧
      carry (columnSum e L) h = 0 ∧
      ((columnSum e L h = 0 ∧ columnSum f L h = 0 ∧
          carry (columnSum f L) h = 0 ∧
          (columnSum g L h = 0 ∨ columnSum g L h = 10) ∧
          carry (columnSum g L) h = 0) ∨
       (columnSum e L h = 0 ∧ columnSum f L h = 10 ∧
          carry (columnSum f L) h = 0 ∧
          (columnSum g L h = 4 ∨ columnSum g L h = 14) ∧
          carry (columnSum g L) h = 1) ∨
       (columnSum e L h = 10 ∧ columnSum f L h = 4 ∧
          carry (columnSum f L) h = 1 ∧
          (columnSum g L h = 2 ∨ columnSum g L h = 12) ∧
          carry (columnSum g L) h = 0) ∨
       (columnSum e L h = 10 ∧ columnSum f L h = 14 ∧
          carry (columnSum f L) h = 1 ∧
          (columnSum g L h = 6 ∨ columnSum g L h = 16) ∧
          carry (columnSum g L) h = 1))) ∧
    (∀ h, L = 2 * h →
      (columnSum d L (h-1) = 0 ∧ columnSum e L (h-1) = 0 ∧
        carry (columnSum e L) (h-1) = 0 ∧
        carry (columnSum e L) h = 0 ∧
        carry (columnSum e L) (h+1) = 0) ∨
      (columnSum d L (h-1) = 0 ∧ columnSum e L (h-1) = 9 ∧
        carry (columnSum e L) (h-1) = 1 ∧
        carry (columnSum e L) h = 1 ∧
        carry (columnSum e L) (h+1) = 1) ∨
      (columnSum d L (h-1) = 11 ∧ columnSum e L (h-1) = 5 ∧
        carry (columnSum e L) (h-1) = 1 ∧
        carry (columnSum e L) h = 0 ∧
        carry (columnSum e L) (h+1) = 0) ∨
      (columnSum d L (h-1) = 11 ∧ columnSum e L (h-1) = 15 ∧
        carry (columnSum e L) (h-1) = 0 ∧
        carry (columnSum e L) h = 1 ∧
        carry (columnSum e L) (h+1) = 1)) := by
  exact P196.Actual196NongrowthAdjacency.NonfullBGlobalPalindromeConstraints.supplied_nonfull_B_global_centres t L m d e f g u v history

#check P196.Actual196NongrowthAdjacency.NonfullBGlobalPalindromeConstraints.supplied_nonfull_B_global_centres
#print axioms P196.Actual196NongrowthAdjacency.NonfullBGlobalPalindromeConstraints.supplied_nonfull_B_global_centres

end P196.Actual196NongrowthAdjacency.NonfullBSimultaneousShiftedCentres.ImportedCentres

namespace P196.Actual196NongrowthAdjacency.NonfullBSimultaneousShiftedCentres.FullAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open P196.Actual196NongrowthAdjacency.NonfullBActualLowOneAncestry
open P196.Actual196NongrowthAdjacency.NonfullBGlobalPalindromeConstraints
open P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages
open P196.Actual196NongrowthAdjacency.NonfullBGlobalEarlierTripleImages
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry

open P196.Actual196NongrowthAdjacency.NonfullBSimultaneousShiftedCentres

set_option autoImplicit false
set_option Elab.async false

macro "shiftedCentreOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBSimultaneousShiftedCentres
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBSimultaneousShiftedCentres
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

example (K : Nat) (S : Nat → Nat) : P196.Actual196NongrowthAdjacency.NonfullBSimultaneousShiftedCentres.SourceCentre K S =
    ((∀ h, K=2*h →
    S (h-1)=S h ∧
    carry S h=carry S (K-h) ∧
    carry S h=(S (h-1)+carry S (h-1))/10 ∧
    carry S (h+1)=(S (h-1)+carry S h)/10) ∧
  (∀ h, K=2*h+1 →
    S h%2=0 ∧
    carry S (K-h)=(S h+carry S h)/10)) := rfl

#check P196.Actual196NongrowthAdjacency.NonfullBSimultaneousShiftedCentres.SourceCentre
#print axioms P196.Actual196NongrowthAdjacency.NonfullBSimultaneousShiftedCentres.SourceCentre

example (K : Nat) (S T : Nat → Nat) : P196.Actual196NongrowthAdjacency.NonfullBSimultaneousShiftedCentres.CentreImage K S T =
    ((∀ h, K=2*h+1 → carry S K=0 →
    T h=2*((S h+carry S h)%10)) ∧
  (∀ h, K=2*h → carry S K=0 →
    T (h-1)+10*(carry S h+carry S (h+1)) =
      2*S (h-1)+carry S (h-1)+carry S h) ∧
  (∀ h, K=2*h → carry S K=1 →
    T h=2*((S h+carry S h)%10)) ∧
  (∀ h, K=2*h+1 → carry S K=1 →
    T h=(S h+carry S h)%10+extended S K (h+1))) := rfl

#check P196.Actual196NongrowthAdjacency.NonfullBSimultaneousShiftedCentres.CentreImage
#print axioms P196.Actual196NongrowthAdjacency.NonfullBSimultaneousShiftedCentres.CentreImage

theorem audit_source_centre
    (K : Nat) (S : Nat → Nat) (admissible : Admissible K S) :
    SourceCentre K S :=
  shiftedCentreOwn[source_centre] K S admissible

example
    (K : Nat) (S : Nat → Nat) (admissible : Admissible K S) :
    SourceCentre K S := by
  exact audit_source_centre K S admissible

#check audit_source_centre
#print axioms audit_source_centre

theorem audit_same_actual_centre_image
    (K W : Nat) (S T : Nat → Nat)
    (admissible : Admissible K S) (wide : K≤W)
    (mapped : ∀ i, i<W → nextColumns S K i=T i) :
    CentreImage K S T :=
  shiftedCentreOwn[same_actual_centre_image] K W S T admissible wide mapped

example
    (K W : Nat) (S T : Nat → Nat)
    (admissible : Admissible K S) (wide : K≤W)
    (mapped : ∀ i, i<W → nextColumns S K i=T i) :
    CentreImage K S T := by
  exact audit_same_actual_centre_image K W S T admissible wide mapped

#check audit_same_actual_centre_image
#print axioms audit_same_actual_centre_image

example (L J : Nat)
    (d e f g u v e6 e7 e8 q ee ff gg : Nat → Nat) : P196.Actual196NongrowthAdjacency.NonfullBSimultaneousShiftedCentres.SimultaneousCentreData L J d e f g u v e6 e7 e8 q ee ff gg =
    (J+3=L ∧
  SourceCentre L (columnSum d L) ∧
  SourceCentre L (columnSum e L) ∧
  SourceCentre L (columnSum f L) ∧
  SourceCentre L (columnSum g L) ∧
  SourceCentre (L-1) (columnSum u (L-1)) ∧
  SourceCentre (L-2) (columnSum v (L-2)) ∧
  SourceCentre (L-2) (columnSum e6 (L-2)) ∧
  SourceCentre (L-2) (columnSum e7 (L-2)) ∧
  SourceCentre (L-2) (columnSum e8 (L-2)) ∧
  SourceCentre J (columnSum q J) ∧
  SourceCentre J (columnSum ee J) ∧
  SourceCentre J (columnSum ff J) ∧
  SourceCentre J (columnSum gg J) ∧
  CentreImage L (columnSum e L) (columnSum d L) ∧
  CentreImage L (columnSum f L) (columnSum e L) ∧
  CentreImage L (columnSum g L) (columnSum f L) ∧
  CentreImage (L-1) (columnSum u (L-1)) (columnSum g L) ∧
  CentreImage (L-2) (columnSum v (L-2)) (columnSum u (L-1)) ∧
  CentreImage (L-2) (columnSum e6 (L-2)) (columnSum v (L-2)) ∧
  CentreImage (L-2) (columnSum e7 (L-2)) (columnSum e6 (L-2)) ∧
  CentreImage (L-2) (columnSum e8 (L-2)) (columnSum e7 (L-2)) ∧
  CentreImage J (columnSum q J) (columnSum e8 (L-2)) ∧
  CentreImage J (columnSum ee J) (columnSum q J) ∧
  CentreImage J (columnSum ff J) (columnSum ee J) ∧
  CentreImage J (columnSum gg J) (columnSum ff J)) := rfl

#check P196.Actual196NongrowthAdjacency.NonfullBSimultaneousShiftedCentres.SimultaneousCentreData
#print axioms P196.Actual196NongrowthAdjacency.NonfullBSimultaneousShiftedCentres.SimultaneousCentreData

example
    (t L m J b n C A D : Nat)
    (d e f g u v e6 e7 e8 q ee ff gg : Nat → Nat)
    (history : NonfullBActualHistory t L m d e f g u v)
    (earlier : NineSeventeenOneEarlier (t-5) (L-2) J v e6 e7 e8 q)
    (oldest : LargeEighteenEarlier ((t-5)-4) J b n C A D q ee ff gg) :
    (((NonfullBActualHistory t L m d e f g u v ∧
    (columnSum d L 0=11 ∧
      ∀ i, i<L → columnSum d L i=0 ∨ columnSum d L i=11) ∧
    FullColumnImage L (columnSum e L) (columnSum d L) ∧
    FullColumnImage L (columnSum f L) (columnSum e L) ∧
    FullColumnImage L (columnSum g L) (columnSum f L) ∧
    FullColumnImage (L-1) (columnSum u (L-1)) (columnSum g L) ∧
    FullColumnImage (L-2) (columnSum v (L-2)) (columnSum u (L-1)) ∧
    (∀ i, i<L →
      (columnSum d L i=0 ∧
        (columnSum e L i=0 ∨ columnSum e L i=9 ∨ columnSum e L i=10)) ∨
      (columnSum d L i=11 ∧
        (columnSum e L i=5 ∨ columnSum e L i=15))) ∧
    (∀ i, i+1<L →
      carry (columnSum e L) i=0 →
      carry (columnSum e L) (L-i)=0 →
      carry (columnSum f L) i=0 →
      carry (columnSum f L) (L-i)=1 →
      columnSum d L i=11 ∨ columnSum d L (i+1)=11)) ∧
    NineSeventeenOneEarlier (t-5) (L-2) J v e6 e7 e8 q ∧
    Canonical (orbit 196 (t-6)) e6 (L-2) ∧
    Canonical (orbit 196 (t-7)) e7 (L-2) ∧
    Canonical (orbit 196 (t-8)) e8 (L-2) ∧
    Canonical (orbit 196 (t-9)) q J ∧
    FullColumnImage (L-2) (columnSum e6 (L-2)) (columnSum v (L-2)) ∧
    FullColumnImage (L-2) (columnSum e7 (L-2)) (columnSum e6 (L-2)) ∧
    FullColumnImage (L-2) (columnSum e8 (L-2)) (columnSum e7 (L-2)) ∧
    FullColumnImage J (columnSum q J) (columnSum e8 (L-2))) ∧
    LargeEighteenEarlier ((t-5)-4) J b n C A D q ee ff gg ∧
    Canonical (orbit 196 (t-10)) ee J ∧
    Canonical (orbit 196 (t-11)) ff J ∧
    Canonical (orbit 196 (t-12)) gg J ∧
    FullColumnImage J (columnSum ee J) (columnSum q J) ∧
    FullColumnImage J (columnSum ff J) (columnSum ee J) ∧
    FullColumnImage J (columnSum gg J) (columnSum ff J)) ∧
    SimultaneousCentreData L J d e f g u v e6 e7 e8 q ee ff gg := by
  exact P196.Actual196NongrowthAdjacency.NonfullBSimultaneousShiftedCentres.supplied_nonfull_B_same_shifted_centres t L m J b n C A D d e f g u v e6 e7 e8 q ee ff gg history earlier oldest

#check P196.Actual196NongrowthAdjacency.NonfullBSimultaneousShiftedCentres.supplied_nonfull_B_same_shifted_centres
#print axioms P196.Actual196NongrowthAdjacency.NonfullBSimultaneousShiftedCentres.supplied_nonfull_B_same_shifted_centres

example
    (t L m h : Nat) (d e f g u v : Nat → Nat)
    (history : NonfullBActualHistory t L m d e f g u v)
    (odd : L=2*h+1)
    (eZero : columnSum e L h=0)
    (fTen : columnSum f L h=10) :
    (NonfullBActualHistory t L m d e f g u v ∧
    (columnSum d L 0=11 ∧
      ∀ i, i<L → columnSum d L i=0 ∨ columnSum d L i=11) ∧
    FullColumnImage L (columnSum e L) (columnSum d L) ∧
    FullColumnImage L (columnSum f L) (columnSum e L) ∧
    FullColumnImage L (columnSum g L) (columnSum f L) ∧
    FullColumnImage (L-1) (columnSum u (L-1)) (columnSum g L) ∧
    FullColumnImage (L-2) (columnSum v (L-2)) (columnSum u (L-1)) ∧
    (∀ i, i<L →
      (columnSum d L i=0 ∧
        (columnSum e L i=0 ∨ columnSum e L i=9 ∨ columnSum e L i=10)) ∨
      (columnSum d L i=11 ∧
        (columnSum e L i=5 ∨ columnSum e L i=15))) ∧
    (∀ i, i+1<L →
      carry (columnSum e L) i=0 →
      carry (columnSum e L) (L-i)=0 →
      carry (columnSum f L) i=0 →
      carry (columnSum f L) (L-i)=1 →
      columnSum d L i=11 ∨ columnSum d L (i+1)=11)) ∧
    columnSum d L (h-1)=11 ∧
    columnSum e L (h-1)=5 ∧
    columnSum f L (h-1)=2 ∧
    carry (columnSum e L) (h-1)=1 ∧
    carry (columnSum f L) (h-1)=0 ∧
    ((columnSum g L h=4 ∧ columnSum g L (h-1)=11 ∧
        carry (columnSum g L) (h-1)=0 ∧
        ((columnSum u (L-1) h=2 ∧ carry (columnSum u (L-1)) h=0) ∨
         (columnSum u (L-1) h=11 ∧ carry (columnSum u (L-1)) h=1))) ∨
     (columnSum g L h=14 ∧ columnSum g L (h-1)=10 ∧
        carry (columnSum g L) (h-1)=1 ∧
        ((columnSum u (L-1) h=7 ∧ carry (columnSum u (L-1)) h=0) ∨
         (columnSum u (L-1) h=16 ∧ carry (columnSum u (L-1)) h=1)))) := by
  exact P196.Actual196NongrowthAdjacency.NonfullBSimultaneousShiftedCentres.supplied_nonfull_B_odd_neutral_centre_band t L m h d e f g u v history odd eZero fTen

#check P196.Actual196NongrowthAdjacency.NonfullBSimultaneousShiftedCentres.supplied_nonfull_B_odd_neutral_centre_band
#print axioms P196.Actual196NongrowthAdjacency.NonfullBSimultaneousShiftedCentres.supplied_nonfull_B_odd_neutral_centre_band

end P196.Actual196NongrowthAdjacency.NonfullBSimultaneousShiftedCentres.FullAudit

namespace NonfullBOddNeutralCentreFourExcludedAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open P196.Actual196NongrowthAdjacency.NonfullBActualLowOneAncestry
open P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages
open P196.Actual196NongrowthAdjacency.NonfullBGlobalEarlierTripleImages
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBSimultaneousShiftedCentres
open P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreFourExcluded
set_option autoImplicit false
set_option Elab.async false

macro "centreFourOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreFourExcluded
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreFourExcluded
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

theorem audited_second_neighbour_small
    (d x o g el eh ol oh gl gh : Nat)
    (eCell : globalPostOriginal[NgCell] x el eh d 1 0)
    (oCell : globalPostOriginal[NgCell] o ol oh x 0 0)
    (gCell : globalPostOriginal[NgCell] g gl gh o 0 1)
    (eBit : el≤1) (oBit : ol≤1) (gBit : gl≤1)
    (letter : d=0 ∨ d=11) : g≤3 :=
  centreFourOwn[second_neighbour_small] d x o g el eh ol oh gl gh eCell oCell gCell eBit oBit gBit letter

theorem audited_adjacent_growth_gap
    (x y low before far beyond out : Nat)
    (xBound : x≤18) (lowBit : low≤1)
    (beforeBit : before≤1) (farBit : far≤1)
    (central : x+before=9+10*far)
    (ordinary : before=(x+low)/10)
    (reflected : beyond=(y+far)/10)
    (mapped : out+10*(before+beyond)=x+y+low+far)
    (small : out≤3) : False :=
  centreFourOwn[adjacent_growth_gap] x y low before far beyond out xBound lowBit beforeBit farBit central ordinary reflected mapped small

example
    (t L m h : Nat) (d e f g u v : Nat → Nat)
    (history : NonfullBActualHistory t L m d e f g u v)
    (odd : L=2*h+1)
    (eZero : columnSum e L h=0)
    (fTen : columnSum f L h=10) :
    ((NonfullBActualHistory t L m d e f g u v ∧
    (columnSum d L 0=11 ∧
      ∀ i, i<L → columnSum d L i=0 ∨ columnSum d L i=11) ∧
    FullColumnImage L (columnSum e L) (columnSum d L) ∧
    FullColumnImage L (columnSum f L) (columnSum e L) ∧
    FullColumnImage L (columnSum g L) (columnSum f L) ∧
    FullColumnImage (L-1) (columnSum u (L-1)) (columnSum g L) ∧
    FullColumnImage (L-2) (columnSum v (L-2)) (columnSum u (L-1)) ∧
    (∀ i, i<L →
      (columnSum d L i=0 ∧
        (columnSum e L i=0 ∨ columnSum e L i=9 ∨ columnSum e L i=10)) ∨
      (columnSum d L i=11 ∧
        (columnSum e L i=5 ∨ columnSum e L i=15))) ∧
    (∀ i, i+1<L →
      carry (columnSum e L) i=0 →
      carry (columnSum e L) (L-i)=0 →
      carry (columnSum f L) i=0 →
      carry (columnSum f L) (L-i)=1 →
      columnSum d L i=11 ∨ columnSum d L (i+1)=11)) ∧
    columnSum d L (h-1)=11 ∧
    columnSum e L (h-1)=5 ∧
    columnSum f L (h-1)=2 ∧
    carry (columnSum e L) (h-1)=1 ∧
    carry (columnSum f L) (h-1)=0 ∧
    ((columnSum g L h=4 ∧ columnSum g L (h-1)=11 ∧
        carry (columnSum g L) (h-1)=0 ∧
        ((columnSum u (L-1) h=2 ∧ carry (columnSum u (L-1)) h=0) ∨
         (columnSum u (L-1) h=11 ∧ carry (columnSum u (L-1)) h=1))) ∨
     (columnSum g L h=14 ∧ columnSum g L (h-1)=10 ∧
        carry (columnSum g L) (h-1)=1 ∧
        ((columnSum u (L-1) h=7 ∧ carry (columnSum u (L-1)) h=0) ∨
         (columnSum u (L-1) h=16 ∧ carry (columnSum u (L-1)) h=1))))) ∧
    columnSum g L h=14 ∧ columnSum g L (h-1)=10 ∧
    carry (columnSum g L) (h-1)=1 ∧
    ((columnSum u (L-1) h=7 ∧ carry (columnSum u (L-1)) h=0) ∨
     (columnSum u (L-1) h=16 ∧ carry (columnSum u (L-1)) h=1)) :=
  supplied_nonfull_B_odd_neutral_centre_fourteen t L m h d e f g u v history odd eZero fTen

example
    (t L m J b n C A D : Nat)
    (d e f g u v e6 e7 e8 q ee ff gg : Nat → Nat)
    (history : NonfullBActualHistory t L m d e f g u v)
    (earlier : NineSeventeenOneEarlier (t-5) (L-2) J v e6 e7 e8 q)
    (oldest : LargeEighteenEarlier ((t-5)-4) J b n C A D q ee ff gg) :
    ((((NonfullBActualHistory t L m d e f g u v ∧
    (columnSum d L 0=11 ∧
      ∀ i, i<L → columnSum d L i=0 ∨ columnSum d L i=11) ∧
    FullColumnImage L (columnSum e L) (columnSum d L) ∧
    FullColumnImage L (columnSum f L) (columnSum e L) ∧
    FullColumnImage L (columnSum g L) (columnSum f L) ∧
    FullColumnImage (L-1) (columnSum u (L-1)) (columnSum g L) ∧
    FullColumnImage (L-2) (columnSum v (L-2)) (columnSum u (L-1)) ∧
    (∀ i, i<L →
      (columnSum d L i=0 ∧
        (columnSum e L i=0 ∨ columnSum e L i=9 ∨ columnSum e L i=10)) ∨
      (columnSum d L i=11 ∧
        (columnSum e L i=5 ∨ columnSum e L i=15))) ∧
    (∀ i, i+1<L →
      carry (columnSum e L) i=0 →
      carry (columnSum e L) (L-i)=0 →
      carry (columnSum f L) i=0 →
      carry (columnSum f L) (L-i)=1 →
      columnSum d L i=11 ∨ columnSum d L (i+1)=11)) ∧
    NineSeventeenOneEarlier (t-5) (L-2) J v e6 e7 e8 q ∧
    Canonical (orbit 196 (t-6)) e6 (L-2) ∧
    Canonical (orbit 196 (t-7)) e7 (L-2) ∧
    Canonical (orbit 196 (t-8)) e8 (L-2) ∧
    Canonical (orbit 196 (t-9)) q J ∧
    FullColumnImage (L-2) (columnSum e6 (L-2)) (columnSum v (L-2)) ∧
    FullColumnImage (L-2) (columnSum e7 (L-2)) (columnSum e6 (L-2)) ∧
    FullColumnImage (L-2) (columnSum e8 (L-2)) (columnSum e7 (L-2)) ∧
    FullColumnImage J (columnSum q J) (columnSum e8 (L-2))) ∧
    LargeEighteenEarlier ((t-5)-4) J b n C A D q ee ff gg ∧
    Canonical (orbit 196 (t-10)) ee J ∧
    Canonical (orbit 196 (t-11)) ff J ∧
    Canonical (orbit 196 (t-12)) gg J ∧
    FullColumnImage J (columnSum ee J) (columnSum q J) ∧
    FullColumnImage J (columnSum ff J) (columnSum ee J) ∧
    FullColumnImage J (columnSum gg J) (columnSum ff J)) ∧
    SimultaneousCentreData L J d e f g u v e6 e7 e8 q ee ff gg) ∧
    ∀ h, L=2*h+1 → columnSum e L h=0 → columnSum f L h=10 →
    (((NonfullBActualHistory t L m d e f g u v ∧
    (columnSum d L 0=11 ∧
      ∀ i, i<L → columnSum d L i=0 ∨ columnSum d L i=11) ∧
    FullColumnImage L (columnSum e L) (columnSum d L) ∧
    FullColumnImage L (columnSum f L) (columnSum e L) ∧
    FullColumnImage L (columnSum g L) (columnSum f L) ∧
    FullColumnImage (L-1) (columnSum u (L-1)) (columnSum g L) ∧
    FullColumnImage (L-2) (columnSum v (L-2)) (columnSum u (L-1)) ∧
    (∀ i, i<L →
      (columnSum d L i=0 ∧
        (columnSum e L i=0 ∨ columnSum e L i=9 ∨ columnSum e L i=10)) ∨
      (columnSum d L i=11 ∧
        (columnSum e L i=5 ∨ columnSum e L i=15))) ∧
    (∀ i, i+1<L →
      carry (columnSum e L) i=0 →
      carry (columnSum e L) (L-i)=0 →
      carry (columnSum f L) i=0 →
      carry (columnSum f L) (L-i)=1 →
      columnSum d L i=11 ∨ columnSum d L (i+1)=11)) ∧
    columnSum d L (h-1)=11 ∧
    columnSum e L (h-1)=5 ∧
    columnSum f L (h-1)=2 ∧
    carry (columnSum e L) (h-1)=1 ∧
    carry (columnSum f L) (h-1)=0 ∧
    ((columnSum g L h=4 ∧ columnSum g L (h-1)=11 ∧
        carry (columnSum g L) (h-1)=0 ∧
        ((columnSum u (L-1) h=2 ∧ carry (columnSum u (L-1)) h=0) ∨
         (columnSum u (L-1) h=11 ∧ carry (columnSum u (L-1)) h=1))) ∨
     (columnSum g L h=14 ∧ columnSum g L (h-1)=10 ∧
        carry (columnSum g L) (h-1)=1 ∧
        ((columnSum u (L-1) h=7 ∧ carry (columnSum u (L-1)) h=0) ∨
         (columnSum u (L-1) h=16 ∧ carry (columnSum u (L-1)) h=1))))) ∧
    columnSum g L h=14 ∧ columnSum g L (h-1)=10 ∧
    carry (columnSum g L) (h-1)=1 ∧
    ((columnSum u (L-1) h=7 ∧ carry (columnSum u (L-1)) h=0) ∨
     (columnSum u (L-1) h=16 ∧ carry (columnSum u (L-1)) h=1))) ∧
    L-1=2*h ∧
    nextColumns (columnSum u (L-1)) (L-1) (h-2)=columnSum g L (h-2) ∧
    nextColumns (columnSum u (L-1)) (L-1) (h-1)=columnSum g L (h-1) ∧
    columnSum g L (h-2)+
        10*(carry (columnSum u (L-1)) (h-1)+carry (columnSum u (L-1)) (h+3)) =
      columnSum u (L-1) (h-2)+columnSum u (L-1) (h-3)+
        carry (columnSum u (L-1)) (h-2)+carry (columnSum u (L-1)) (h+2) :=
  supplied_nonfull_B_same_shifted_centres_refined t L m J b n C A D d e f g u v e6 e7 e8 q ee ff gg history earlier oldest

#check audited_second_neighbour_small
#print axioms audited_second_neighbour_small
#check audited_adjacent_growth_gap
#print axioms audited_adjacent_growth_gap
#check P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreFourExcluded.supplied_nonfull_B_odd_neutral_centre_fourteen
#print axioms P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreFourExcluded.supplied_nonfull_B_odd_neutral_centre_fourteen
#check P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreFourExcluded.supplied_nonfull_B_same_shifted_centres_refined
#print axioms P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreFourExcluded.supplied_nonfull_B_same_shifted_centres_refined
end NonfullBOddNeutralCentreFourExcludedAudit

namespace NonfullBOddNeutralCentreAdditionalContracts
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
set_option autoImplicit false
set_option Elab.async false

theorem exact_folded_carry_transition (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :
    carry q (i + 1) = (q i + carry q i) / 10 ∧
    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 :=
  FoldedDecimal.folded_carry_transition q L i hi hs

#check exact_folded_carry_transition
#print axioms exact_folded_carry_transition

theorem exact_next_column_overflow_interior (q : Nat → Nat) (L i : Nat)
    (hi0 : 0 < i) (hi : i < L)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) =
      q i + q (i - 1) + carry q i + carry q (L - i) :=
  FoldedDecimal.next_column_overflow_interior q L i hi0 hi hs hc

#check exact_next_column_overflow_interior
#print axioms exact_next_column_overflow_interior

end NonfullBOddNeutralCentreAdditionalContracts


namespace OddNeutralCentreGrowthArithmeticAudit

open P196.Actual196NongrowthAdjacency.OddNeutralCentreGrowthArithmetic
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
example
    (x y z low before prior far beyond after : Nat)
    (lowBit : low≤1) (beforeBit : before≤1)
    (priorBit : prior≤1) (farBit : far≤1)
    (central : x+before=3+10*far)
    (ordinary : before=(x+low)/10)
    (previous : low=(y+prior)/10)
    (reflected : beyond=(y+far)/10)
    (outer : after=(z+beyond)/10)
    (twelve : 12+10*(before+beyond)=x+y+low+far)
    (zero : 10*(low+after)=y+z+prior+beyond) : False :=
  twelve_followed_zero_impossible x y z low before prior far beyond after lowBit beforeBit priorBit farBit central ordinary previous reflected outer twelve zero
#check P196.Actual196NongrowthAdjacency.OddNeutralCentreGrowthArithmetic.twelve_followed_zero_impossible
#print axioms P196.Actual196NongrowthAdjacency.OddNeutralCentreGrowthArithmetic.twelve_followed_zero_impossible
example
    (x y low before prior far beyond : Nat)
    (yBound : y≤18)
    (lowBit : low≤1) (beforeBit : before≤1)
    (priorBit : prior≤1) (farBit : far≤1)
    (central : x+before=3+10*far)
    (ordinary : before=(x+low)/10)
    (previous : low=(y+prior)/10)
    (reflected : beyond=(y+far)/10)
    (thirteen : 13+10*(before+beyond)=x+y+low+far) :
    x=3 ∧ y=9 ∧ low=1 ∧ before=0 ∧ prior=1 ∧ far=0 ∧ beyond=0 :=
  thirteen_forces_opposite_nine x y low before prior far beyond yBound lowBit beforeBit priorBit farBit central ordinary previous reflected thirteen
#check P196.Actual196NongrowthAdjacency.OddNeutralCentreGrowthArithmetic.thirteen_forces_opposite_nine
#print axioms P196.Actual196NongrowthAdjacency.OddNeutralCentreGrowthArithmetic.thirteen_forces_opposite_nine
end OddNeutralCentreGrowthArithmeticAudit


namespace NonfullBOddNeutralCentreNextBandAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open P196.Actual196NongrowthAdjacency.NonfullBActualLowOneAncestry
open P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages
open P196.Actual196NongrowthAdjacency.NonfullBGlobalEarlierTripleImages
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBSimultaneousShiftedCentres
open P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreFourExcluded
open P196.Actual196NongrowthAdjacency.OddNeutralCentreGrowthArithmetic
open P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreNextBand
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
example (L h : Nat) (d e f g u : Nat → Nat) : ForcedNeutralOuterBand L h d e f g u ↔ (columnSum d L (h-2)=11 ∧
  columnSum e L (h-2)=15 ∧
  columnSum f L (h-2)=7 ∧
  columnSum g L (h-2)=13 ∧
  carry (columnSum e L) (h-2)=1 ∧
  carry (columnSum f L) (h-2)=1 ∧
  carry (columnSum g L) (h-2)=0 ∧
  columnSum u (L-1) (h-2)=3 ∧
  columnSum u (L-1) (h-3)=9 ∧
  carry (columnSum u (L-1)) (h-3)=1 ∧
  carry (columnSum u (L-1)) (h-2)=1 ∧
  carry (columnSum u (L-1)) (h-1)=0 ∧
  carry (columnSum u (L-1)) (h+2)=0 ∧
  carry (columnSum u (L-1)) (h+3)=0) := Iff.rfl
#check P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreNextBand.ForcedNeutralOuterBand
#print axioms P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreNextBand.ForcedNeutralOuterBand
example
    (t L m h : Nat) (d e f g u v : Nat → Nat)
    (history : NonfullBActualHistory t L m d e f g u v)
    (odd : L=2*h+1)
    (eZero : columnSum e L h=0)
    (fTen : columnSum f L h=10) :
    (((NonfullBActualHistory t L m d e f g u v ∧
    (columnSum d L 0=11 ∧
      ∀ i, i<L → columnSum d L i=0 ∨ columnSum d L i=11) ∧
    FullColumnImage L (columnSum e L) (columnSum d L) ∧
    FullColumnImage L (columnSum f L) (columnSum e L) ∧
    FullColumnImage L (columnSum g L) (columnSum f L) ∧
    FullColumnImage (L-1) (columnSum u (L-1)) (columnSum g L) ∧
    FullColumnImage (L-2) (columnSum v (L-2)) (columnSum u (L-1)) ∧
    (∀ i, i<L →
      (columnSum d L i=0 ∧
        (columnSum e L i=0 ∨ columnSum e L i=9 ∨ columnSum e L i=10)) ∨
      (columnSum d L i=11 ∧
        (columnSum e L i=5 ∨ columnSum e L i=15))) ∧
    (∀ i, i+1<L →
      carry (columnSum e L) i=0 →
      carry (columnSum e L) (L-i)=0 →
      carry (columnSum f L) i=0 →
      carry (columnSum f L) (L-i)=1 →
      columnSum d L i=11 ∨ columnSum d L (i+1)=11)) ∧
    columnSum d L (h-1)=11 ∧
    columnSum e L (h-1)=5 ∧
    columnSum f L (h-1)=2 ∧
    carry (columnSum e L) (h-1)=1 ∧
    carry (columnSum f L) (h-1)=0 ∧
    ((columnSum g L h=4 ∧ columnSum g L (h-1)=11 ∧
        carry (columnSum g L) (h-1)=0 ∧
        ((columnSum u (L-1) h=2 ∧ carry (columnSum u (L-1)) h=0) ∨
         (columnSum u (L-1) h=11 ∧ carry (columnSum u (L-1)) h=1))) ∨
     (columnSum g L h=14 ∧ columnSum g L (h-1)=10 ∧
        carry (columnSum g L) (h-1)=1 ∧
        ((columnSum u (L-1) h=7 ∧ carry (columnSum u (L-1)) h=0) ∨
         (columnSum u (L-1) h=16 ∧ carry (columnSum u (L-1)) h=1))))) ∧
    columnSum g L h=14 ∧ columnSum g L (h-1)=10 ∧
    carry (columnSum g L) (h-1)=1 ∧
    ((columnSum u (L-1) h=7 ∧ carry (columnSum u (L-1)) h=0) ∨
     (columnSum u (L-1) h=16 ∧ carry (columnSum u (L-1)) h=1))) ∧
    ForcedNeutralOuterBand L h d e f g u :=
  supplied_nonfull_B_odd_neutral_next_band t L m h d e f g u v history odd eZero fTen
#check P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreNextBand.supplied_nonfull_B_odd_neutral_next_band
#print axioms P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreNextBand.supplied_nonfull_B_odd_neutral_next_band
example
    (t L m J b n C A D : Nat)
    (d e f g u v e6 e7 e8 q ee ff gg : Nat → Nat)
    (history : NonfullBActualHistory t L m d e f g u v)
    (earlier : NineSeventeenOneEarlier (t-5) (L-2) J v e6 e7 e8 q)
    (oldest : LargeEighteenEarlier ((t-5)-4) J b n C A D q ee ff gg) :
    (((((NonfullBActualHistory t L m d e f g u v ∧
    (columnSum d L 0=11 ∧
      ∀ i, i<L → columnSum d L i=0 ∨ columnSum d L i=11) ∧
    FullColumnImage L (columnSum e L) (columnSum d L) ∧
    FullColumnImage L (columnSum f L) (columnSum e L) ∧
    FullColumnImage L (columnSum g L) (columnSum f L) ∧
    FullColumnImage (L-1) (columnSum u (L-1)) (columnSum g L) ∧
    FullColumnImage (L-2) (columnSum v (L-2)) (columnSum u (L-1)) ∧
    (∀ i, i<L →
      (columnSum d L i=0 ∧
        (columnSum e L i=0 ∨ columnSum e L i=9 ∨ columnSum e L i=10)) ∨
      (columnSum d L i=11 ∧
        (columnSum e L i=5 ∨ columnSum e L i=15))) ∧
    (∀ i, i+1<L →
      carry (columnSum e L) i=0 →
      carry (columnSum e L) (L-i)=0 →
      carry (columnSum f L) i=0 →
      carry (columnSum f L) (L-i)=1 →
      columnSum d L i=11 ∨ columnSum d L (i+1)=11)) ∧
    NineSeventeenOneEarlier (t-5) (L-2) J v e6 e7 e8 q ∧
    Canonical (orbit 196 (t-6)) e6 (L-2) ∧
    Canonical (orbit 196 (t-7)) e7 (L-2) ∧
    Canonical (orbit 196 (t-8)) e8 (L-2) ∧
    Canonical (orbit 196 (t-9)) q J ∧
    FullColumnImage (L-2) (columnSum e6 (L-2)) (columnSum v (L-2)) ∧
    FullColumnImage (L-2) (columnSum e7 (L-2)) (columnSum e6 (L-2)) ∧
    FullColumnImage (L-2) (columnSum e8 (L-2)) (columnSum e7 (L-2)) ∧
    FullColumnImage J (columnSum q J) (columnSum e8 (L-2))) ∧
    LargeEighteenEarlier ((t-5)-4) J b n C A D q ee ff gg ∧
    Canonical (orbit 196 (t-10)) ee J ∧
    Canonical (orbit 196 (t-11)) ff J ∧
    Canonical (orbit 196 (t-12)) gg J ∧
    FullColumnImage J (columnSum ee J) (columnSum q J) ∧
    FullColumnImage J (columnSum ff J) (columnSum ee J) ∧
    FullColumnImage J (columnSum gg J) (columnSum ff J)) ∧
    SimultaneousCentreData L J d e f g u v e6 e7 e8 q ee ff gg) ∧
    ∀ h, L=2*h+1 → columnSum e L h=0 → columnSum f L h=10 →
    (((NonfullBActualHistory t L m d e f g u v ∧
    (columnSum d L 0=11 ∧
      ∀ i, i<L → columnSum d L i=0 ∨ columnSum d L i=11) ∧
    FullColumnImage L (columnSum e L) (columnSum d L) ∧
    FullColumnImage L (columnSum f L) (columnSum e L) ∧
    FullColumnImage L (columnSum g L) (columnSum f L) ∧
    FullColumnImage (L-1) (columnSum u (L-1)) (columnSum g L) ∧
    FullColumnImage (L-2) (columnSum v (L-2)) (columnSum u (L-1)) ∧
    (∀ i, i<L →
      (columnSum d L i=0 ∧
        (columnSum e L i=0 ∨ columnSum e L i=9 ∨ columnSum e L i=10)) ∨
      (columnSum d L i=11 ∧
        (columnSum e L i=5 ∨ columnSum e L i=15))) ∧
    (∀ i, i+1<L →
      carry (columnSum e L) i=0 →
      carry (columnSum e L) (L-i)=0 →
      carry (columnSum f L) i=0 →
      carry (columnSum f L) (L-i)=1 →
      columnSum d L i=11 ∨ columnSum d L (i+1)=11)) ∧
    columnSum d L (h-1)=11 ∧
    columnSum e L (h-1)=5 ∧
    columnSum f L (h-1)=2 ∧
    carry (columnSum e L) (h-1)=1 ∧
    carry (columnSum f L) (h-1)=0 ∧
    ((columnSum g L h=4 ∧ columnSum g L (h-1)=11 ∧
        carry (columnSum g L) (h-1)=0 ∧
        ((columnSum u (L-1) h=2 ∧ carry (columnSum u (L-1)) h=0) ∨
         (columnSum u (L-1) h=11 ∧ carry (columnSum u (L-1)) h=1))) ∨
     (columnSum g L h=14 ∧ columnSum g L (h-1)=10 ∧
        carry (columnSum g L) (h-1)=1 ∧
        ((columnSum u (L-1) h=7 ∧ carry (columnSum u (L-1)) h=0) ∨
         (columnSum u (L-1) h=16 ∧ carry (columnSum u (L-1)) h=1))))) ∧
    columnSum g L h=14 ∧ columnSum g L (h-1)=10 ∧
    carry (columnSum g L) (h-1)=1 ∧
    ((columnSum u (L-1) h=7 ∧ carry (columnSum u (L-1)) h=0) ∨
     (columnSum u (L-1) h=16 ∧ carry (columnSum u (L-1)) h=1))) ∧
    L-1=2*h ∧
    nextColumns (columnSum u (L-1)) (L-1) (h-2)=columnSum g L (h-2) ∧
    nextColumns (columnSum u (L-1)) (L-1) (h-1)=columnSum g L (h-1) ∧
    columnSum g L (h-2)+
        10*(carry (columnSum u (L-1)) (h-1)+carry (columnSum u (L-1)) (h+3)) =
      columnSum u (L-1) (h-2)+columnSum u (L-1) (h-3)+
        carry (columnSum u (L-1)) (h-2)+carry (columnSum u (L-1)) (h+2)) ∧
    ∀ h, L=2*h+1 → columnSum e L h=0 → columnSum f L h=10 →
      ForcedNeutralOuterBand L h d e f g u :=
  supplied_nonfull_B_same_shifted_centres_next_band t L m J b n C A D d e f g u v e6 e7 e8 q ee ff gg history earlier oldest
#check P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreNextBand.supplied_nonfull_B_same_shifted_centres_next_band
#print axioms P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreNextBand.supplied_nonfull_B_same_shifted_centres_next_band
end NonfullBOddNeutralCentreNextBandAudit

namespace OddNeutralCentreSixteenArithmeticAudit
open P196.Actual196NongrowthAdjacency.OddNeutralCentreSixteenArithmetic
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
example
    (s x y r p a b c d : Nat)
    (sBound : s≤18) (xBound : x≤18) (yBound : y≤18)
    (rBit : r≤1) (even : s%2=0)
    (previous : p=(y+r)/10)
    (ordinary : a=(x+p)/10)
    (central : b=(s+a)/10)
    (reflected : c=(x+b)/10)
    (outer : d=(y+c)/10)
    (sixteen : 16+10*(b+c)=s+x+a+b)
    (three : 3+10*(a+d)=x+y+p+c) :
    s=6 ∧ x=9 ∧ y=13 ∧ p=1 ∧ a=1 ∧ b=0 ∧ c=0 ∧ d=1 :=
  sixteen_three_forces_six_nine_thirteen s x y r p a b c d sBound xBound yBound rBit even previous ordinary central reflected outer sixteen three
#check P196.Actual196NongrowthAdjacency.OddNeutralCentreSixteenArithmetic.sixteen_three_forces_six_nine_thirteen
#print axioms P196.Actual196NongrowthAdjacency.OddNeutralCentreSixteenArithmetic.sixteen_three_forces_six_nine_thirteen
end OddNeutralCentreSixteenArithmeticAudit

namespace NonfullBOddNeutralCentreSixteenPreviousAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open P196.Actual196NongrowthAdjacency.NonfullBActualLowOneAncestry
open P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages
open P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreNextBand
open P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreSixteenPrevious
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
example  (L h : Nat) (v : Nat → Nat) : Prop :=
  ForcedSixteenPreviousBand L h v
#check P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreSixteenPrevious.ForcedSixteenPreviousBand
#print axioms P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreSixteenPrevious.ForcedSixteenPreviousBand

example 

    (t L m h : Nat) (d e f g u v : Nat → Nat)
    (history : NonfullBActualHistory t L m d e f g u v)
    (odd : L=2*h+1)
    (eZero : columnSum e L h=0)
    (fTen : columnSum f L h=10) :
    ((((NonfullBActualHistory t L m d e f g u v ∧
    (columnSum d L 0=11 ∧
      ∀ i, i<L → columnSum d L i=0 ∨ columnSum d L i=11) ∧
    FullColumnImage L (columnSum e L) (columnSum d L) ∧
    FullColumnImage L (columnSum f L) (columnSum e L) ∧
    FullColumnImage L (columnSum g L) (columnSum f L) ∧
    FullColumnImage (L-1) (columnSum u (L-1)) (columnSum g L) ∧
    FullColumnImage (L-2) (columnSum v (L-2)) (columnSum u (L-1)) ∧
    (∀ i, i<L →
      (columnSum d L i=0 ∧
        (columnSum e L i=0 ∨ columnSum e L i=9 ∨ columnSum e L i=10)) ∨
      (columnSum d L i=11 ∧
        (columnSum e L i=5 ∨ columnSum e L i=15))) ∧
    (∀ i, i+1<L →
      carry (columnSum e L) i=0 →
      carry (columnSum e L) (L-i)=0 →
      carry (columnSum f L) i=0 →
      carry (columnSum f L) (L-i)=1 →
      columnSum d L i=11 ∨ columnSum d L (i+1)=11)) ∧
    columnSum d L (h-1)=11 ∧
    columnSum e L (h-1)=5 ∧
    columnSum f L (h-1)=2 ∧
    carry (columnSum e L) (h-1)=1 ∧
    carry (columnSum f L) (h-1)=0 ∧
    ((columnSum g L h=4 ∧ columnSum g L (h-1)=11 ∧
        carry (columnSum g L) (h-1)=0 ∧
        ((columnSum u (L-1) h=2 ∧ carry (columnSum u (L-1)) h=0) ∨
         (columnSum u (L-1) h=11 ∧ carry (columnSum u (L-1)) h=1))) ∨
     (columnSum g L h=14 ∧ columnSum g L (h-1)=10 ∧
        carry (columnSum g L) (h-1)=1 ∧
        ((columnSum u (L-1) h=7 ∧ carry (columnSum u (L-1)) h=0) ∨
         (columnSum u (L-1) h=16 ∧ carry (columnSum u (L-1)) h=1))))) ∧
    columnSum g L h=14 ∧ columnSum g L (h-1)=10 ∧
    carry (columnSum g L) (h-1)=1 ∧
    ((columnSum u (L-1) h=7 ∧ carry (columnSum u (L-1)) h=0) ∨
     (columnSum u (L-1) h=16 ∧ carry (columnSum u (L-1)) h=1))) ∧
    ForcedNeutralOuterBand L h d e f g u) ∧
    (columnSum u (L-1) h=16 → ForcedSixteenPreviousBand L h v) :=
  supplied_nonfull_B_odd_neutral_sixteen_previous t L m h d e f g u v history odd eZero fTen
#check P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreSixteenPrevious.supplied_nonfull_B_odd_neutral_sixteen_previous
#print axioms P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreSixteenPrevious.supplied_nonfull_B_odd_neutral_sixteen_previous

example  (L h : Nat) (v : Nat → Nat) :
    ForcedSixteenPreviousBand L h v =
    (columnSum v (L-2) (h-1)=6 ∧
  columnSum v (L-2) (h-2)=9 ∧
  columnSum v (L-2) (h-3)=13 ∧
  carry (columnSum v (L-2)) (h-2)=1 ∧
  carry (columnSum v (L-2)) (h-1)=1 ∧
  carry (columnSum v (L-2)) h=0 ∧
  carry (columnSum v (L-2)) (h+1)=0 ∧
  carry (columnSum v (L-2)) (h+2)=1) := rfl
end NonfullBOddNeutralCentreSixteenPreviousAudit
