import P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenActualAncestry
import Lean.PrivateName


/-! Complete imported applications; no copied candidate proof. -/
set_option autoImplicit false
set_option Elab.async false

namespace FreshFourteenNineColumnActualAncestryAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge CarryHistory
open OverflowCarryNormalization LychrelCertificates DecimalQuantitativeMass
open SevenColumnProjection SevenColumn SevenColumn.Certificate Agent124.PrefixK
open P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry

example
    (t L : Nat) (d : Nat → Nat)
    (late : 98≤t) (canonical : Canonical (orbit 196 t) d L) :
    Canonical (orbit 196 t) d L ∧
    ∃ q : List Nat,
      BackPath (LongEdge 9) 15 (wordPrefix (columnSum d L) 9) q :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_nine_column_fifteen_predecessors t L d late canonical

#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_nine_column_fifteen_predecessors
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_nine_column_fifteen_predecessors

example
    (t L a b c d e : Nat) (digits : Nat → Nat)
    (late : 98≤t) (canonical : Canonical (orbit 196 t) digits L)
    (ha : a=9 ∨ a=18) (hb : b=5 ∨ b=14) (hc : c=2 ∨ c=11)
    (hd : d=8 ∨ d=17) (he : e=1 ∨ e=10)
    (word : wordPrefix (columnSum digits L) 9=[14,3,11,0,a,b,c,d,e]) : False :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_surviving_nine_column_family_impossible t L a b c d e digits late canonical ha hb hc hd he word

#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_surviving_nine_column_family_impossible
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_surviving_nine_column_family_impossible


example
    (t L : Nat) (d : Nat → Nat)
    (late : 98≤t) (canonical : Canonical (orbit 196 t) d L) :
    Canonical (orbit 196 t) d L ∧
    ∃ q : List Nat,
      BackPath (LongEdge 6) 4 (wordPrefix (columnSum d L) 6) q :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_six_column_four_predecessors t L d late canonical

#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_six_column_four_predecessors
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_six_column_four_predecessors

macro "nineAncestryOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry
  let owner := `P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

theorem literal_long_iteration_path
    (k : Nat) (q : Nat → Nat) (L : Nat) (positive : 0<k)
    (admissible : Admissible L q) (room : k≤L) (n : Nat) :
    k≤(iterPairs q L n).1 ∧
    BackPath (LongEdge k) n
      (wordPrefix (iterPairs q L n).2 k) (wordPrefix q k) :=
  nineAncestryOwn[long_iteration_path] k q L positive admissible room n

#check literal_long_iteration_path
#print axioms literal_long_iteration_path

theorem literal_canonical_recent_prefix_path
    (t L k n : Nat) (d : Nat → Nat)
    (positive : 0<k) (past : n≤t) (wide : 4*k≤t-n+11)
    (canonical : Canonical (orbit 196 t) d L) :
    ∃ q : List Nat,
      BackPath (LongEdge k) n (wordPrefix (columnSum d L) k) q :=
  nineAncestryOwn[canonical_recent_prefix_path] t L k n d positive past wide canonical

#check literal_canonical_recent_prefix_path
#print axioms literal_canonical_recent_prefix_path

example (n : Nat) (d q : Nat → Nat) (L k : Nat)
    (hcan : Canonical n d L)
    (hrep : ∀ i, i < L → columnSum d L i = q i) :
    ∃ e, Canonical (orbit n k) e (iterPairs q L k).1 ∧
      (∀ i, i < (iterPairs q L k).1 →
        columnSum e (iterPairs q L k).1 i = (iterPairs q L k).2 i) :=
  @OverflowCarryNormalization.iterPairs_representation n d q L k hcan hrep

#check OverflowCarryNormalization.iterPairs_representation
#print axioms OverflowCarryNormalization.iterPairs_representation

example (q : Nat → Nat) (L k : Nat) (ha : Admissible L q) :
    Admissible (iterPairs q L k).1 (iterPairs q L k).2 :=
  @CarryHistory.iterPairs_admissible q L k ha

#check CarryHistory.iterPairs_admissible
#print axioms CarryHistory.iterPairs_admissible

example (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) : Admissible L (columnSum d L) :=
  @NormalizationBridge.canonical_admissible n d L hc

#check NormalizationBridge.canonical_admissible
#print axioms NormalizationBridge.canonical_admissible

example (K : Nat) :
    ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧
      K+11 ≤ 4*W ∧ 2*W ≤ K+7 :=
  @DecimalWidthGrowth.numeric196_width_bounds K

#check DecimalWidthGrowth.numeric196_width_bounds
#print axioms DecimalWidthGrowth.numeric196_width_bounds

example (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) : decimalLength n = L :=
  @DecimalQuantitativeMass.decimalLength_of_canonical n d L hc

#check DecimalQuantitativeMass.decimalLength_of_canonical
#print axioms DecimalQuantitativeMass.decimalLength_of_canonical

example (a b : Nat → Nat) (L : Nat)
    (ha : ∀ i, i < L → a i ≤ 9) (hb : ∀ i, i < L → b i ≤ 9)
    (heq : value a L = value b L) : ∀ i, i < L → a i = b i :=
  @DecimalDigits.value_injective a b L ha hb heq

#check DecimalDigits.value_injective
#print axioms DecimalDigits.value_injective

example (n a b : Nat) :
    orbit n (a + b) = orbit (orbit n a) b :=
  @LychrelCertificates.orbit_add n a b

#check LychrelCertificates.orbit_add
#print axioms LychrelCertificates.orbit_add

example (q : Nat → Nat) (L k : Nat)
    (ha : Admissible L q) (hk0 : 0 < k) (hk : k ≤ L) :
    SevenColumn.LongCompatible (wordPrefix (nextColumns q L) k) (wordPrefix q k) :=
  @SevenColumnProjection.actual_longCompatible q L k ha hk0 hk

#check SevenColumnProjection.actual_longCompatible
#print axioms SevenColumnProjection.actual_longCompatible

example (q : Nat → Nat) (k : Nat) :
    (wordPrefix q k).length = k :=
  @SevenColumnProjection.prefix_length q k

#check SevenColumnProjection.prefix_length
#print axioms SevenColumnProjection.prefix_length

example (q : Nat → Nat) (L : Nat) : L ≤ nextWidth q L :=
  @Agent124.PrefixK.width_le_nextWidth q L

#check Agent124.PrefixK.width_le_nextWidth
#print axioms Agent124.PrefixK.width_le_nextWidth

example (k : Nat) (q r : Nat → Nat) (L : Nat)
    (h : ∀ i, i < L → q i = r i) : projectK k q L = projectK k r L :=
  @Agent124.PrefixK.projectK_congr k q r L h

#check Agent124.PrefixK.projectK_congr
#print axioms Agent124.PrefixK.projectK_congr

example (k : Nat) (q : Nat → Nat) (L : Nat) (hL : k ≤ L) :
    projectK k q L = wordPrefix q k :=
  @Agent124.PrefixK.projectK_long k q L hL

#check Agent124.PrefixK.projectK_long
#print axioms Agent124.PrefixK.projectK_long

example
    (n a b c d e : Nat) (q : List Nat)
    (ha : a=9 ∨ a=18) (hb : b=5 ∨ b=14) (hc : c=2 ∨ c=11)
    (hd : d=8 ∨ d=17) (he : e=1 ∨ e=10)
    (path : BackPath (LongEdge 9) n [14,3,11,0,a,b,c,d,e] q) : n≤14 :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound n a b c d e q ha hb hc hd he path

#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound

example (R : Word → Word → Prop) (p : Word) : BackPath R 0 p p :=
  @BackPath.refl R p

example (R : Word → Word → Prop) (p q z : Word) (n : Nat)
    (edge : R p q) (tail : BackPath R n q z) : BackPath R (n+1) p z :=
  @BackPath.step R p q z n edge tail

example (width : Nat) (p q : Word) :
    LongEdge width p q ↔ p.length=width ∧ SevenColumn.LongCompatible p q := Iff.rfl


example (n : Nat) (d : Nat → Nat) (L : Nat) :
    Canonical n d L ↔ (0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n) := Iff.rfl

example (q : Nat → Nat) (L : Nat) : iterPairs q L 0=(L,q) := rfl

example (q : Nat → Nat) (L n : Nat) :
    iterPairs q L (n+1)=
      (nextWidth (iterPairs q L n).2 (iterPairs q L n).1,
       nextColumns (iterPairs q L n).2 (iterPairs q L n).1) := rfl

example (k : Nat) (q : Nat → Nat) (L : Nat) :
    projectK k q L=wordPrefix q (min L k) := rfl

example (a b : Nat → Nat) (L : Nat)
    (ha : ∀ i,i<L → a i≤9) (hb : ∀ i,i<L → b i≤9)
    (heq : value a L=value b L) (i : Nat) (room : i<L) : a i=b i :=
  @DecimalDigits.value_injective a b L ha hb heq i room

example
    (t L k n : Nat) (d : Nat → Nat)
    (positive : 0<k) (past : n≤t) (wide : 4*k≤t-n+11)
    (canonical : Canonical (orbit 196 t) d L) :
    Canonical (orbit 196 t) d L ∧
    ∃ q : List Nat,
      BackPath (LongEdge k) n (wordPrefix (columnSum d L) k) q :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_recent_prefix_predecessors t L k n d positive past wide canonical

#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_recent_prefix_predecessors
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_recent_prefix_predecessors

end FreshFourteenNineColumnActualAncestryAudit

open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

namespace NonfullBCorrelatedEarlierFourteenRankBoundAudit

macro "correlatedEarlierRankOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenRankBound
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenRankBound
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem audited_all_rows_checked :
    CheckedRows correlatedEarlierRankOwn[rankTree] (fastLongPred 14) :=
  correlatedEarlierRankOwn[all_rows_checked]
#check audited_all_rows_checked
#print axioms audited_all_rows_checked

private theorem audited_initials :
    (correlatedEarlierRankOwn[initialWords]).all
      (checkInitial correlatedEarlierRankOwn[rankTree] 0) = true :=
  correlatedEarlierRankOwn[initials]
#check audited_initials
#print axioms audited_initials

example : correlatedEarlierRankOwn[initialWords] =
    [[1,6,9,11,9,4,1,9,12,7,4,15,7,0],
     [1,6,9,11,9,4,1,14,11,17,9,4,17,9]] := rfl

example
    (n : Nat) (p q : Word)
    (choice : p=[1,6,9,11,9,4,1,9,12,7,4,15,7,0] ∨ p=[1,6,9,11,9,4,1,14,11,17,9,4,17,9])
    (path : BackPath (LongEdge 14) n p q) : n≤0 :=
  @P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenRankBound.correlated_earlier_fourteen_paths_bound n p q choice path

#check P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenRankBound.correlated_earlier_fourteen_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenRankBound.correlated_earlier_fourteen_paths_bound
end NonfullBCorrelatedEarlierFourteenRankBoundAudit

namespace NonfullBCorrelatedEarlierFourteenActualAncestryAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge CarryHistory
open OverflowCarryNormalization SevenColumnProjection SevenColumn.Certificate Agent124.PrefixK
set_option autoImplicit false
set_option Elab.async false

example
    (t L : Nat) (d : Nat → Nat)
    (late : 46≤t) (canonical : Canonical (orbit 196 t) d L)
    (choice : wordPrefix (columnSum d L) 14=[1,6,9,11,9,4,1,9,12,7,4,15,7,0] ∨
      wordPrefix (columnSum d L) 14=[1,6,9,11,9,4,1,14,11,17,9,4,17,9]) : False :=
  @P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenActualAncestry.actual_correlated_earlier_fourteen_family_impossible t L d late canonical choice

#check P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenActualAncestry.actual_correlated_earlier_fourteen_family_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenActualAncestry.actual_correlated_earlier_fourteen_family_impossible
end NonfullBCorrelatedEarlierFourteenActualAncestryAudit
