import P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry
import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks
import P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenActualParent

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

namespace NonfullBSelectedEarlierFourteenParentRanksAudit

open SevenColumn SevenColumn.Certificate
open P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

macro "selectedW2Original[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

def audited_rejectedParents : List Word := rejectedParents
def audited_survivingParents : List Word := survivingParents

theorem audited_all_rows_checked :
    CheckedRows selectedW2Original[rankTree] (fastLongPred 14) := by
  exact selectedW2Original[all_rows_checked]

theorem audited_initials :
    rejectedParents.all (checkInitial selectedW2Original[rankTree] 3) = true := by
  exact selectedW2Original[initials]

theorem audited_parent_partition :
    (fastLongPred 14 [1,6,9,11,9,4,1,14,11,17,4,5,7,10]).all
      (fun p => decide (p ∈ rejectedParents ∨ p ∈ survivingParents)) = true := by
  exact selectedW2Original[parent_partition]

example
    (n : Nat) (p q : Word) (rejected : p ∈ rejectedParents)
    (path : BackPath (LongEdge 14) n p q) : n≤3 := by
  exact rejected_parent_paths_bound n p q rejected path

example
    (p : Word)
    (edge : LongEdge 14 [1,6,9,11,9,4,1,14,11,17,4,5,7,10] p) :
    p ∈ rejectedParents ∨ p ∈ survivingParents := by
  exact w2_parent_alternatives p edge

#check audited_rejectedParents
#print axioms audited_rejectedParents
#check audited_survivingParents
#print axioms audited_survivingParents
#check audited_all_rows_checked
#print axioms audited_all_rows_checked
#check audited_initials
#print axioms audited_initials
#check audited_parent_partition
#print axioms audited_parent_partition
#check P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks.rejected_parent_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks.rejected_parent_paths_bound
#check P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks.w2_parent_alternatives
#print axioms P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks.w2_parent_alternatives

end NonfullBSelectedEarlierFourteenParentRanksAudit

namespace NonfullBSelectedEarlierFourteenActualParentAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn.Certificate Agent124.PrefixK
open P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks

set_option autoImplicit false
set_option Elab.async false

theorem audited_head_one_factory
    (t L : Nat) (d : Nat → Nat) (ht : 0<t) (hL : 2≤L)
    (hd : Canonical (orbit 196 t) d L) (hhead : columnSum d L 0=1) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i,i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 := by
  exact Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
    t L d ht hL hd hhead

theorem audited_actual_recent_prefix_predecessors
    (t L k n : Nat) (d : Nat → Nat)
    (positive : 0<k) (past : n≤t) (wide : 4*k≤t-n+11)
    (canonical : Canonical (orbit 196 t) d L) :
    Canonical (orbit 196 t) d L ∧
    ∃ q : List Nat, BackPath (LongEdge k) n (wordPrefix (columnSum d L) k) q := by
  exact P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_recent_prefix_predecessors
    t L k n d positive past wide canonical

theorem audited_actual_longCompatible
    (q : Nat → Nat) (L k : Nat) (ad : Admissible L q) (positive : 0<k) (room : k≤L) :
    SevenColumn.LongCompatible (wordPrefix (nextColumns q L) k) (wordPrefix q k) := by
  exact SevenColumnProjection.actual_longCompatible q L k ad positive room

theorem audited_projectK_congr
    (k : Nat) (q r : Nat → Nat) (L : Nat)
    (same : ∀ i,i<L → q i=r i) : projectK k q L=projectK k r L := by
  exact Agent124.PrefixK.projectK_congr k q r L same

theorem audited_projectK_long
    (k : Nat) (q : Nat → Nat) (L : Nat) (room : k≤L) :
    projectK k q L=wordPrefix q k := by
  exact Agent124.PrefixK.projectK_long k q L room

theorem audited_prefix_value
    (q : Nat → Nat) (k : Nat) (w : List Nat)
    (prefix : wordPrefix q k=w) (i : Nat) (room : i<k) :
    q i=w.getD i 0 := by
  exact Direct196Overflow.ZeroGapBWhole.prefix_value q k w prefix i room

example
    (t L : Nat) (d : Nat → Nat)
    (late : 50≤t) (room : 15≤L)
    (canonical : Canonical (orbit 196 t) d L)
    (prefix : wordPrefix (columnSum d L) 14=[1,6,9,11,9,4,1,14,11,17,4,5,7,10]) :
    Canonical (orbit 196 t) d L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i,i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 14 ∈ survivingParents := by
  exact P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenActualParent.actual_w2_surviving_parent t L d late room canonical prefix

#check audited_head_one_factory
#print axioms audited_head_one_factory
#check audited_actual_recent_prefix_predecessors
#print axioms audited_actual_recent_prefix_predecessors
#check audited_actual_longCompatible
#print axioms audited_actual_longCompatible
#check audited_projectK_congr
#print axioms audited_projectK_congr
#check audited_projectK_long
#print axioms audited_projectK_long
#check audited_prefix_value
#print axioms audited_prefix_value
#check P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenActualParent.actual_w2_surviving_parent
#print axioms P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenActualParent.actual_w2_surviving_parent

end NonfullBSelectedEarlierFourteenActualParentAudit
