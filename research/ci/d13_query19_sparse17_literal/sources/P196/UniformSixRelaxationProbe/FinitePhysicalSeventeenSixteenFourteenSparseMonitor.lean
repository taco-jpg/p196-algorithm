import P196.UniformSixRelaxationProbe.EvenSeventeenSixteenFourteenSparseInlets
import P196.UniformSixRelaxationProbe.FiniteSeventeenSixteenFourteenSparseMonitor

/-! Physical and fixed-rotation normalized sparse eight-token monitoring.
Every observation reads the SAME actual stream and columns K,K+1,K+2.
Only source inlets at offsets2 and6 are constrained. The accepted exclusion
still requires t+11<=T and origin+7<=c throughout its twelve-row horizon.
For n observed tokens, four further physical rows n..n+3 supply this lookahead;
there are no coefficient or inlet observations on these additional rows.
At c=K+d+1, origin+6<=K supplies the original origin+7<=c margin.
No alternate global Fields stream or physical converse is assumed. -/
namespace UniformSixRelaxationProbe.FinitePhysicalSeventeenSixteenFourteenSparseMonitor

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteFourteenStateEightWordMonitor (Column Observation)
open FiniteSeventeenSixteenFourteenSparseMonitor
open FiniteNormalizedFieldReadouts (normalizeCoefficient normalizeInlet)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem fields_no_normalized_sparse_word {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation s K n : Nat)
    (ht : s+n+3≤T) (hK : K+5<M)
    (ho : ∀ u, s≤u → u<s+n+4 → origin u+6≤K)
    (a : Nat → Observation)
    (hphase : ∀ j, j<n → (a j).phase.val%2=(s+j)%2)
    (hcolumn : ∀ j, j<n → ∀ d : Column,
      ((a j).value d).val=normalizeCoefficient rotation
        (Fields.column E (s+j) (K+d.val)))
    (hinlet : ∀ j, j<n → ∀ d : Column,
      ((a j).low d).val=normalizeInlet rotation
        (Fields.inlet E (s+j) (K+d.val)))
    (d : Column) :
    FinitePrefixMonitor.NoWord 8 (familyPredicate d) a n := by
  intro k hspan hmatch
  let c := K+d.val+1
  have hcol : c-1=K+d.val := by dsimp [c]
  have hc : c+2<M := by
    have hd := d.isLt
    dsimp [c]
    omega
  have ht' : s+k+11≤T := by omega
  have ho' : ∀ u, s+k≤u → u≤s+k+11 → origin u+7≤c := by
    intro u hku huk
    have hu := ho u (by omega) (by omega)
    dsimp [c]
    omega
  have hp (j : Nat) (hj : j<8) :
      ((a (k+j)).value d).val=wordValue j ∧
        (j=0 → (a (k+j)).phase.val%2=0) ∧
        (j=2 ∨ j=6 → ((a (k+j)).low d).val=0) :=
    hmatch j hj
  have hzero : (a k).phase.val%2=0 := by
    have hz := (hp 0 (by decide)).2.1 rfl
    simpa only [Nat.add_zero] using hz
  have heven : (s+k)%2=0 :=
    (hphase k (by omega)).symm.trans hzero
  have w (j : Nat) (hj : j<8) :
      normalizeCoefficient rotation (Fields.column E (s+k+j) (c-1))=wordValue j := by
    have hw := (hp j hj).1
    change ((a (k+j)).value d).val=wordValue j at hw
    rw [hcolumn (k+j) (by omega) d] at hw
    simpa only [hcol,Nat.add_assoc] using hw
  have low (j : Nat) (hj : j=2 ∨ j=6) :
      normalizeInlet rotation (Fields.inlet E (s+k+j) (c-1))=0 := by
    have hl := (hp j (by omega)).2.2 hj
    change ((a (k+j)).low d).val=0 at hl
    rw [hinlet (k+j) (by omega) d] at hl
    simpa only [hcol,Nat.add_assoc] using hl
  exact
    EvenSeventeenSixteenFourteenSparseInlets.fields_normalized_prefix_excluded
      E h rotation (s+k) c ht' hc heven ho'
    (by simpa only [Nat.add_zero,wordValue] using w 0 (by decide))
    (by simpa only [wordValue] using w 1 (by decide))
    (by simpa only [wordValue] using w 2 (by decide))
    (by simpa only [wordValue] using w 3 (by decide))
    (by simpa only [wordValue] using w 4 (by decide))
    (by simpa only [wordValue] using w 5 (by decide))
    (by simpa only [wordValue] using w 6 (by decide))
    (by simpa only [wordValue] using w 7 (by decide))
    (low 2 (Or.inl rfl))
    (low 6 (Or.inr rfl))

/-- The accepted generic family theorem propagates actual absence of every
eight-token window through the concrete packed state; no pointwise allowance
or reset-to-physical-witness hypothesis is an input. -/
theorem fields_normalized_packed_monitorOK {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation s K n : Nat)
    (ht : s+n+3≤T) (hK : K+5<M)
    (ho : ∀ u, s≤u → u<s+n+4 → origin u+6≤K)
    (a : Nat → Observation)
    (hphase : ∀ j, j<n → (a j).phase.val%2=(s+j)%2)
    (hcolumn : ∀ j, j<n → ∀ d : Column,
      ((a j).value d).val=normalizeCoefficient rotation
        (Fields.column E (s+j) (K+d.val)))
    (hinlet : ∀ j, j<n → ∀ d : Column,
      ((a j).low d).val=normalizeInlet rotation
        (Fields.inlet E (s+j) (K+d.val))) :
    ∀ t, t<n →
      packedMonitorOK
        (FinitePrefixMonitor.encodedScan packedDelta packedReset a t) (a t) := by
  apply packed_scan_noWord_admissible a n
  intro d
  exact fields_no_normalized_sparse_word E h rotation s K n ht hK ho a
    hphase hcolumn hinlet d

theorem first228_normalized_packed_monitorOK
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation s K n : Nat)
    (hK : K+5<(Q 0).length)
    (ho : ∀ u, s≤u → u<s+n+4 → origin u+6≤K)
    (a : Nat → Observation)
    (hphase : ∀ j, j<n → (a j).phase.val%2=(s+j)%2)
    (hcolumn : ∀ j, j<n → ∀ d : Column,
      ((a j).value d).val=normalizeCoefficient rotation
        (Fields.column (edge228 Q) (s+j) (K+d.val)))
    (hinlet : ∀ j, j<n → ∀ d : Column,
      ((a j).low d).val=normalizeInlet rotation
        (Fields.inlet (edge228 Q) (s+j) (K+d.val))) :
    ∀ t, t<n →
      packedMonitorOK
        (FinitePrefixMonitor.encodedScan packedDelta packedReset a t) (a t) := by
  exact fields_normalized_packed_monitorOK (edge228 Q)
    (First228Fields.first228_column_laws Q hQ (s+n+3)) rotation s K n
    (Nat.le_refl _) hK ho a hphase hcolumn hinlet


/-- The raw physical observation case uses the same imported exclusion at
rotation0; all source readouts remain the actual ones. -/
theorem fields_no_sparse_word {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (s K n : Nat)
    (ht : s+n+3≤T) (hK : K+5<M)
    (ho : ∀ u, s≤u → u<s+n+4 → origin u+6≤K)
    (a : Nat → Observation)
    (hphase : ∀ j, j<n → (a j).phase.val%2=(s+j)%2)
    (hcolumn : ∀ j, j<n → ∀ d : Column,
      ((a j).value d).val=Fields.column E (s+j) (K+d.val))
    (hinlet : ∀ j, j<n → ∀ d : Column,
      ((a j).low d).val=Fields.inlet E (s+j) (K+d.val))
    (d : Column) :
    FinitePrefixMonitor.NoWord 8 (familyPredicate d) a n := by
  exact fields_no_normalized_sparse_word E h 0 s K n ht hK ho a
    hphase hcolumn hinlet d

theorem fields_packed_monitorOK {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (s K n : Nat)
    (ht : s+n+3≤T) (hK : K+5<M)
    (ho : ∀ u, s≤u → u<s+n+4 → origin u+6≤K)
    (a : Nat → Observation)
    (hphase : ∀ j, j<n → (a j).phase.val%2=(s+j)%2)
    (hcolumn : ∀ j, j<n → ∀ d : Column,
      ((a j).value d).val=Fields.column E (s+j) (K+d.val))
    (hinlet : ∀ j, j<n → ∀ d : Column,
      ((a j).low d).val=Fields.inlet E (s+j) (K+d.val)) :
    ∀ t, t<n →
      packedMonitorOK
        (FinitePrefixMonitor.encodedScan packedDelta packedReset a t) (a t) := by
  exact fields_normalized_packed_monitorOK E h 0 s K n ht hK ho a
    hphase hcolumn hinlet

theorem first228_packed_monitorOK
    (Q : Nat → List Nat) (hQ : First228 Q) (s K n : Nat)
    (hK : K+5<(Q 0).length)
    (ho : ∀ u, s≤u → u<s+n+4 → origin u+6≤K)
    (a : Nat → Observation)
    (hphase : ∀ j, j<n → (a j).phase.val%2=(s+j)%2)
    (hcolumn : ∀ j, j<n → ∀ d : Column,
      ((a j).value d).val=Fields.column (edge228 Q) (s+j) (K+d.val))
    (hinlet : ∀ j, j<n → ∀ d : Column,
      ((a j).low d).val=Fields.inlet (edge228 Q) (s+j) (K+d.val)) :
    ∀ t, t<n →
      packedMonitorOK
        (FinitePrefixMonitor.encodedScan packedDelta packedReset a t) (a t) := by
  exact fields_packed_monitorOK (edge228 Q)
    (First228Fields.first228_column_laws Q hQ (s+n+3)) s K n
    (Nat.le_refl _) hK ho a hphase hcolumn hinlet

#print axioms fields_no_normalized_sparse_word
#print axioms fields_normalized_packed_monitorOK
#print axioms first228_normalized_packed_monitorOK
#print axioms fields_no_sparse_word
#print axioms fields_packed_monitorOK
#print axioms first228_packed_monitorOK

end UniformSixRelaxationProbe.FinitePhysicalSeventeenSixteenFourteenSparseMonitor
