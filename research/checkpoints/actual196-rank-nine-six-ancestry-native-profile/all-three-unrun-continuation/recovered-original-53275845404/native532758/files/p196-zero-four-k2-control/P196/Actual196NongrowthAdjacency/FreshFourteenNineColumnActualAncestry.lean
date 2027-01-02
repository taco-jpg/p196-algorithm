import P196.Agent104P620Witness.Agent124PrefixK
import P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound

/-!
SOURCE_ONLY_UNCOMPILED.
Fifteen genuine predecessor edges are extracted from the literal 196 orbit.
The earlier canonical row is supplied by the accepted numerical width theorem;
every projected source has width at least nine. No short-word enumeration,
new inverse evaluator, or arbitrary admissible replacement is used.
-/
namespace P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge CarryHistory
open OverflowCarryNormalization
open SevenColumnProjection SevenColumn.Certificate Agent124.PrefixK
open P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem long_iteration_path
    (k : Nat) (q : Nat → Nat) (L : Nat) (positive : 0<k)
    (admissible : Admissible L q) (room : k≤L) (n : Nat) :
    k≤(iterPairs q L n).1 ∧
    BackPath (LongEdge k) n
      (wordPrefix (iterPairs q L n).2 k) (wordPrefix q k) := by
  induction n with
  | zero => exact ⟨room,BackPath.refl _⟩
  | succ n ih =>
    have current := iterPairs_admissible q L n admissible
    have width := width_le_nextWidth (iterPairs q L n).2 (iterPairs q L n).1
    refine ⟨Nat.le_trans ih.1 width,?_⟩
    exact BackPath.step
      ⟨prefix_length _ k,
        actual_longCompatible (iterPairs q L n).2 (iterPairs q L n).1 k
          current positive ih.1⟩ ih.2

private theorem canonical_recent_prefix_path
    (t L k n : Nat) (d : Nat → Nat)
    (positive : 0<k) (past : n≤t) (wide : 4*k≤t-n+11)
    (canonical : Canonical (orbit 196 t) d L) :
    ∃ q : List Nat,
      BackPath (LongEdge k) n (wordPrefix (columnSum d L) k) q := by
  obtain ⟨e,J,earlier,lower,_upper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t-n)
  have earlierRoom : k≤J := by omega
  let q : Nat → Nat := columnSum e J
  have admissible : Admissible J q := canonical_admissible _ _ _ earlier
  have longPath := long_iteration_path k q J positive admissible earlierRoom n
  obtain ⟨f,current,mapped⟩ :=
    OverflowCarryNormalization.iterPairs_representation (orbit 196 (t-n)) e q J n earlier (fun _ _ => rfl)
  have clock : (t-n)+n=t := by omega
  rw [←LychrelCertificates.orbit_add,clock] at current
  have width : (iterPairs q J n).1=L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 t) f (iterPairs q J n).1 current).symm.trans
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 t) d L canonical)
  have currentAtL : Canonical (orbit 196 t) f L := by
    rw [←width]
    exact current
  have digits : ∀ i,i<L → f i=d i :=
    value_injective f d L currentAtL.2.1 canonical.2.1
      (currentAtL.2.2.2.trans canonical.2.2.2.symm)
  have columns : ∀ i,i<L → columnSum f L i=columnSum d L i := by
    intro i hi
    simp only [columnSum,reflected]
    rw [digits i hi,digits (L-1-i) (by omega)]
  have exactRow : ∀ i,i<L → (iterPairs q J n).2 i=columnSum d L i := by
    intro i hi
    have observed := mapped i (by rw [width]; exact hi)
    rw [width] at observed
    exact observed.symm.trans (columns i hi)
  have currentRoom : k≤L := by
    rw [←width]
    exact longPath.1
  have projected := projectK_congr k (iterPairs q J n).2 (columnSum d L) L exactRow
  have prefixEq := (projectK_long k (iterPairs q J n).2 L currentRoom).symm.trans
    (projected.trans (projectK_long k (columnSum d L) L currentRoom))
  have path := longPath.2
  rw [prefixEq] at path
  exact ⟨wordPrefix q k,path⟩


/-- The original actual transport is available at any positive prefix width.
The supplied canonical row is retained first. -/
theorem actual_recent_prefix_predecessors
    (t L k n : Nat) (d : Nat → Nat)
    (positive : 0<k) (past : n≤t) (wide : 4*k≤t-n+11)
    (canonical : Canonical (orbit 196 t) d L) :
    Canonical (orbit 196 t) d L ∧
    ∃ q : List Nat,
      BackPath (LongEdge k) n (wordPrefix (columnSum d L) k) q := by
  exact ⟨canonical,canonical_recent_prefix_path t L k n d positive past wide canonical⟩

/-- The supplied canonical row has fifteen complete long-prefix ancestors.
The original canonical premise is retained first. -/
theorem actual_nine_column_fifteen_predecessors
    (t L : Nat) (d : Nat → Nat)
    (late : 98≤t) (canonical : Canonical (orbit 196 t) d L) :
    Canonical (orbit 196 t) d L ∧
    ∃ q : List Nat,
      BackPath (LongEdge 9) 15 (wordPrefix (columnSum d L) 9) q := by
  refine ⟨canonical,?_⟩
  exact canonical_recent_prefix_path t L 9 15 d
    (by decide) (by omega) (by omega) canonical

/-- The same original transport gives four complete six-column ancestors. -/
theorem actual_six_column_four_predecessors
    (t L : Nat) (d : Nat → Nat)
    (late : 98≤t) (canonical : Canonical (orbit 196 t) d L) :
    Canonical (orbit 196 t) d L ∧
    ∃ q : List Nat,
      BackPath (LongEdge 6) 4 (wordPrefix (columnSum d L) 6) q := by
  refine ⟨canonical,?_⟩
  exact canonical_recent_prefix_path t L 6 4 d
    (by decide) (by omega) (by omega) canonical


/-- Conditional on the separately checked rank supplier, no late literal
196 row has any of the thirty-two stated nine-column prefixes. -/
theorem actual_surviving_nine_column_family_impossible
    (t L a b c d e : Nat) (digits : Nat → Nat)
    (late : 98≤t) (canonical : Canonical (orbit 196 t) digits L)
    (ha : a=9 ∨ a=18) (hb : b=5 ∨ b=14) (hc : c=2 ∨ c=11)
    (hd : d=8 ∨ d=17) (he : e=1 ∨ e=10)
    (word : wordPrefix (columnSum digits L) 9=[14,3,11,0,a,b,c,d,e]) : False := by
  obtain ⟨_held,q,path⟩ := actual_nine_column_fifteen_predecessors t L digits late canonical
  rw [word] at path
  have bound := surviving_nine_column_paths_bound 15 a b c d e q ha hb hc hd he path
  omega

end P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_nine_column_fifteen_predecessors
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_six_column_four_predecessors
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_surviving_nine_column_family_impossible
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_recent_prefix_predecessors
