import P196.UniformSixRelaxationProbe.FiniteNormalizedFourHistoryEntry
import P196.UniformSixRelaxationProbe.FiniteNormalizedFullPorts
import P196.UniformSixRelaxationProbe.NormalizedOddThree
import P196.UniformSixRelaxationProbe.NormalizedFourStepTurn
import P196.UniformSixRelaxationProbe.NormalizedEvenNineIntervalTurn
import P196.UniformSixRelaxationProbe.NormalizedOuterFourSix
import P196.UniformSixRelaxationProbe.NormalizedBoundarySeeds
import P196.UniformSixRelaxationProbe.NormalizedZeroInletEnvelope
import P196.UniformSixRelaxationProbe.NormalizedFourSupport

/-!
Every original five-observation filter for one actual First228 field.
The unchanged code-level contract is used before any dense/core/history ID
is assumed. Five source rows retain their explicit uniform-right values
and origin margins. No original196 entry or return is inferred.
Source only until all imports and this endpoint have native acceptance.
-/
namespace UniformSixRelaxationProbe.First228NormalizedLocalFilters

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open StationaryTripleCycle
open FiniteNormalizedFieldReadouts
open FiniteNormalizedComputedEdges (observedCode)
open FiniteNormalizedFourHistoryEntry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-- The unchanged NecessaryFilters on the same five observed codes. -/
theorem first228_normalized_necessary_filters
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t K : Nat)
    (hK : K+5<(Q 0).length)
    (ho : ∀ u, t≤u → u≤t+4 → origin u+3≤K)
    (hu : ∀ u, t≤u → u≤t+4 →
      Fields.column (edge228 Q) u (K+3)=sixValue rotation u) :
    NormalizedNecessaryFilters (edge228 Q) rotation t K := by
  let E := edge228 Q
  have laws : Fields.Laws E (Q 0).length (t+5) :=
    First228Fields.first228_column_laws Q hQ (t+5)
  let code := fun j => observedCode E rotation (t+j) K
  let A := fun j (k : Fin 3) =>
    normalizeCoefficient rotation (Fields.column E (t+j) (K+k.val))
  let L := fun j (k : Fin 3) =>
    normalizeInlet rotation (Fields.inlet E (t+j) (K+k.val))
  let H := fun j (k : Fin 3) =>
    normalizeInlet rotation (Fields.high E (t+j) (K+k.val))
  let R := fun j (k : Fin 3) =>
    normalizeCoefficient rotation (Fields.column E (t+j) (K+k.val+1))
  let F := fun j => (⟨code j,code (j+1),code (j+2),code (j+3)⟩ : Codes.Four)
  have ports (j : Nat) (hj : j≤4) :
      (Codes.phase (code j)).val%2=(t+j)%2 ∧
      ∀ k : Fin 3,
        Codes.value (code j) k=A j k ∧ Codes.low (code j) k=L j k ∧
        Codes.high (code j) k=H j k ∧ Codes.right (code j) k=R j k := by
    have hor : origin (t+j)+1≤K := by
      have hm := ho (t+j) (by omega) (by omega)
      omega
    have pp := fields_observed_code_ports E laws rotation (t+j) K
      (by omega) hK hor
    have qq := FiniteNormalizedFullPorts.fields_observed_high_right
      E laws rotation (t+j) K (by omega) hK hor
      (hu (t+j) (by omega) (by omega))
    refine ⟨pp.1,?_⟩
    intro k
    have vp : Codes.value (code j) k=A j k ∧ Codes.low (code j) k=L j k := by
      rcases k with ⟨kv,hkv⟩
      have hkcases : kv=0 ∨ kv=1 ∨ kv=2 := by omega
      rcases hkcases with rfl | rfl | rfl <;> exact pp.2 ⟨_,hkv⟩
    exact ⟨vp.1,vp.2,(qq k).1,(qq k).2⟩
  have V (j : Nat) (hj : j≤4) (k : Fin 3) :
      Codes.value (code j) k=A j k := ((ports j hj).2 k).1
  have B (j : Nat) (hj : j≤4) (k : Fin 3) :
      Codes.low (code j) k=L j k := ((ports j hj).2 k).2.1
  have C (j : Nat) (hj : j≤4) (k : Fin 3) :
      Codes.high (code j) k=H j k := ((ports j hj).2 k).2.2.1
  have D (j : Nat) (hj : j≤4) (k : Fin 3) :
      Codes.right (code j) k=R j k := ((ports j hj).2 k).2.2.2
  have width (k : Fin 3) : (K+k.val+1)+2<(Q 0).length := by
    have hk := k.isLt
    omega
  have index (k : Fin 3) : (K+k.val+1)-1=K+k.val := by omega
  have margin3 (j n : Nat) (hj : j+n≤4) (k : Fin 3) :
      ∀ u, t+j≤u → u≤t+j+n → origin u+3≤K+k.val+1 := by
    intro u hu0 hu1
    have hm := ho u (by omega) (by omega)
    omega
  have margin4 (j n : Nat) (hj : j+n≤4) (k : Fin 3) :
      ∀ u, t+j≤u → u≤t+j+n → origin u+4≤K+k.val+1 := by
    intro u hu0 hu1
    have hm := ho u (by omega) (by omega)
    omega
  have odd3 (j : Nat) (hj : j+2≤4) :
      Codes.OddThree (code j) (code (j+1)) (code (j+2)) := by
    intro he k
    have het : (t+j)%2=1 := by
      simpa only [(ports j (by omega)).1] using he
    change Turns (Codes.value (code j) k)
      (Codes.value (code (j+1)) k) (Codes.value (code (j+2)) k)
    rw [V j (by omega) k,V (j+1) (by omega) k,V (j+2) (by omega) k]
    have hh := NormalizedOddThree.fields_normalized_odd_three
      E laws rotation (t+j) (K+k.val+1) (by omega) (width k) het
      (margin3 j 2 hj k)
    rw [index k] at hh
    simpa only [A,Nat.add_assoc] using hh
  have noNine (j : Nat) (hj : j+1≤4) :
      Codes.NoNinePair (code j) (code (j+1)) := by
    intro he k
    have het : (t+j)%2=0 := by
      simpa only [(ports j (by omega)).1] using he
    unfold IntervalProductTwelveCycle.NoNineSeed
    rw [V j (by omega) k,V (j+1) (by omega) k,
      B j (by omega) k,B (j+1) (by omega) k,
      C j (by omega) k,C (j+1) (by omega) k]
    have hk := k.isLt
    have hh := NormalizedBoundarySeeds.first228_no_normalized_nine_seed
      Q hQ rotation (t+j) (K+k.val) het
      (by have hm := ho (t+j) (by omega) (by omega); omega) (by omega)
    simpa only [A,L,H,Nat.add_assoc] using hh
  have noSmall (j : Nat) (hj : j+2≤4) :
      Codes.NoSmallJumpTriple (code j) (code (j+1)) (code (j+2)) := by
    intro he k
    have het : (t+j)%2=0 := by
      simpa only [(ports j (by omega)).1] using he
    unfold IntervalProductTwelveCycle.NoSmallJumpSeed
    rw [V j (by omega) k,V (j+1) (by omega) k,
      V (j+2) (by omega) k,D (j+1) (by omega) k]
    rintro ⟨hb,hc,hr⟩
    exact NormalizedBoundarySeeds.first228_no_normalized_small_jump
      Q hQ rotation (t+j) (K+k.val+1) (A j k) (width k) het
      (margin3 j 2 hj k (t+j) (by omega) (by omega))
      (by have hm := margin3 j 2 hj k (t+j+1) (by omega) (by omega); omega)
      (by have hm := margin3 j 2 hj k (t+j+2) (by omega) (by omega); omega)
      (by rw [index k])
      (by rw [index k]; simpa only [A,Nat.add_assoc] using hb)
      (by rw [index k]; simpa only [A,Nat.add_assoc] using hc)
      (by simpa only [R,Nat.add_assoc] using hr)
  have even4 (j : Nat) (hj : j+3≤4) : Codes.EvenFour (F j) := by
    intro he k
    have het : (t+j)%2=0 := by
      change (Codes.phase (code j)).val%2=0 at he
      simpa only [(ports j (by omega)).1] using he
    constructor
    · change EvenNineInterval (Codes.value (code j) k)
        (Codes.value (code (j+1)) k) (Codes.value (code (j+2)) k)
        (Codes.value (code (j+3)) k)
        (Codes.right (code j) k) (Codes.right (code (j+1)) k)
      unfold EvenNineInterval
      rw [V j (by omega) k,V (j+1) (by omega) k,
        V (j+2) (by omega) k,V (j+3) (by omega) k,
        D j (by omega) k,D (j+1) (by omega) k]
      intro ha hb0 hb1 hc hr0 hr1
      have hh := NormalizedEvenNineIntervalTurn.fields_normalized_nine_interval_forces_rise
        E laws rotation (t+j) (K+k.val+1) (A (j+1) k)
        (by omega) (width k) het (margin3 j 3 hj k) hb0 hb1
        (by rw [index k]; simpa only [A] using ha)
        (by rw [index k]; simp only [A,Nat.add_assoc])
        (by rw [index k]; simpa only [A,Nat.add_assoc] using hc)
        (by simpa only [R] using hr0)
        (by simpa only [R,Nat.add_assoc] using hr1)
      rw [index k] at hh
      simpa only [A,Nat.add_assoc] using hh
    · have hn := noSmall j (by omega) he k
      change IntervalProductTwelveCycle.SmallJump
        (Codes.value (code j) k) (Codes.value (code (j+1)) k)
        (Codes.value (code (j+2)) k) (Codes.value (code (j+3)) k)
        (Codes.right (code (j+1)) k)
      intro _ha hb hc hr
      exact (hn ⟨hb,hc,hr⟩).elim
  have growth3 (j : Nat) (hj : j+2≤4) :
      Codes.GrowthTriple (code j) (code (j+1)) (code (j+2)) := by
    intro he k
    have het : (t+j)%2=0 := by
      simpa only [(ports j (by omega)).1] using he
    unfold Codes.ZeroGrowth
    rw [V j (by omega) k,V (j+1) (by omega) k,
      B j (by omega) k,B (j+1) (by omega) k,B (j+2) (by omega) k]
    intro ha hb hl0 hl1 hl2
    have hh := NormalizedZeroInletEnvelope.fields_normalized_hidden_growth
      E laws rotation (t+j) (K+k.val+1) (A j k) (A (j+1) k)
      (by omega) (width k) het (margin3 j 2 hj k) ha hb
      (by rw [index k])
      (by rw [index k]; simp only [A,Nat.add_assoc])
      (by rw [index k]; simpa only [L] using hl0)
      (by rw [index k]; simpa only [L,Nat.add_assoc] using hl1)
      (by rw [index k]; simpa only [L,Nat.add_assoc] using hl2)
    exact ⟨hh.1,hh.2.1⟩
  have envelope4 (j : Nat) (hj : j+3≤4) : Codes.EnvelopeFour (F j) := by
    intro he k
    have het : (t+j)%2=0 := by
      change (Codes.phase (code j)).val%2=0 at he
      simpa only [(ports j (by omega)).1] using he
    change IntervalProductTwelveCycle.ZeroEnvelope
      (Codes.value (code j) k) (Codes.value (code (j+1)) k)
      (Codes.value (code (j+2)) k) (Codes.value (code (j+3)) k)
      (Codes.low (code j) k) (Codes.low (code (j+1)) k)
      (Codes.low (code (j+2)) k)
    unfold IntervalProductTwelveCycle.ZeroEnvelope
    rw [V j (by omega) k,V (j+1) (by omega) k,
      V (j+2) (by omega) k,V (j+3) (by omega) k,
      B j (by omega) k,B (j+1) (by omega) k,B (j+2) (by omega) k]
    intro ha hb hl0 hl1 hl2
    have hh := NormalizedZeroInletEnvelope.fields_normalized_zero_envelope
      E laws rotation (t+j) (K+k.val+1) (A j k) (A (j+1) k) (A (j+2) k)
      (by omega) (width k) het (margin3 j 3 hj k) ha hb
      (by rw [index k])
      (by rw [index k]; simp only [A,Nat.add_assoc])
      (by rw [index k]; simp only [A,Nat.add_assoc])
      (by rw [index k]; simpa only [L] using hl0)
      (by rw [index k]; simpa only [L,Nat.add_assoc] using hl1)
      (by rw [index k]; simpa only [L,Nat.add_assoc] using hl2)
    rw [index k] at hh
    simpa only [A,Nat.add_assoc] using hh
  have support4 (j : Nat) (hj : j+3≤4) : Codes.FourSupport (F j) := by
    intro he k
    have het : (t+j)%2=0 := by
      change (Codes.phase (code j)).val%2=0 at he
      simpa only [(ports j (by omega)).1] using he
    change SharedPredecessorWindow.Supported
      (Codes.value (code j) k) (Codes.value (code (j+1)) k)
      (Codes.value (code (j+2)) k) (Codes.value (code (j+3)) k)
      (Codes.low (code j) k) (Codes.low (code (j+1)) k)
      (Codes.low (code (j+2)) k) (Codes.high (code j) k)
      (Codes.high (code (j+1)) k) (Codes.high (code (j+2)) k)
    rw [V j (by omega) k,V (j+1) (by omega) k,
      V (j+2) (by omega) k,V (j+3) (by omega) k,
      B j (by omega) k,B (j+1) (by omega) k,B (j+2) (by omega) k,
      C j (by omega) k,C (j+1) (by omega) k,C (j+2) (by omega) k]
    have hh := NormalizedFourSupport.fields_normalized_supported
      E laws rotation (t+j) (K+k.val+1) (by omega) (width k) het
      (margin3 j 3 hj k)
    rw [index k] at hh
    simpa only [A,L,H,Nat.add_assoc] using hh
  have original4 (j : Nat) (hj : j+3≤4) : Codes.OriginalFour (F j) := by
    exact ⟨odd3 j (by omega),odd3 (j+1) (by omega),even4 j hj⟩
  have strong4 (j : Nat) (hj : j+3≤4) : Codes.StrongFour (F j) := by
    exact ⟨noNine j (by omega),noNine (j+1) (by omega),
      noNine (j+2) (by omega),noSmall j (by omega),
      noSmall (j+1) (by omega),growth3 j (by omega),
      growth3 (j+1) (by omega),envelope4 j hj⟩
  let W : Codes.Five := ⟨code 0,code 1,code 2,code 3,code 4⟩
  have odd5 : Codes.OddFive W := by
    intro he k
    have het : t%2=1 := by
      change (Codes.phase (code 0)).val%2=1 at he
      simpa only [(ports 0 (by omega)).1,Nat.add_zero] using he
    change FourStepTurns (Codes.value (code 0) k)
      (Codes.value (code 1) k) (Codes.value (code 2) k)
      (Codes.value (code 3) k) (Codes.value (code 4) k)
    unfold FourStepTurns
    rw [V 0 (by omega) k,V 1 (by omega) k,V 2 (by omega) k,
      V 3 (by omega) k,V 4 (by omega) k]
    intro ha hb hc hd
    have hh := NormalizedFourStepTurn.fields_normalized_four_step_forces_rise
      E laws rotation t (K+k.val+1) (A 0 k)
      (by omega) (width k) het
      (by simpa only [Nat.add_zero] using margin4 0 4 (by omega) k) ha
      (by rw [index k]; simp only [A,Nat.add_zero])
      (by rw [index k]; simpa only [A] using hb)
      (by rw [index k]; simpa only [A] using hc)
      (by rw [index k]; simpa only [A] using hd)
    rw [index k] at hh
    simpa only [A] using hh
  have outer5 : Codes.OuterFive W := by
    intro he k
    have het : t%2=0 := by
      change (Codes.phase (code 0)).val%2=0 at he
      simpa only [(ports 0 (by omega)).1,Nat.add_zero] using he
    change IntervalProductTwelveCycle.OuterFourSix
      (Codes.value (code 0) k) (Codes.value (code 1) k)
      (Codes.value (code 2) k) (Codes.value (code 3) k)
      (Codes.value (code 4) k)
    unfold IntervalProductTwelveCycle.OuterFourSix
    rw [V 0 (by omega) k,V 1 (by omega) k,V 2 (by omega) k,
      V 3 (by omega) k,V 4 (by omega) k]
    intro ha hb hc hd
    have hh := NormalizedOuterFourSix.fields_normalized_four_six_forces_one
      E laws rotation t (K+k.val+1) (by omega) (width k) het
      (by simpa only [Nat.add_zero] using margin4 0 4 (by omega) k)
      (by rw [index k]; simpa only [A,Nat.add_zero] using ha)
      (by rw [index k]; simpa only [A] using hb)
      (by rw [index k]; simpa only [A] using hc)
      (by rw [index k]; simpa only [A] using hd)
    rw [index k] at hh
    simpa only [A] using hh
  change Codes.NecessaryFilters W
  exact ⟨⟨original4 0 (by omega),original4 1 (by omega),odd5⟩,
    outer5,strong4 0 (by omega),strong4 1 (by omega),
    support4 0 (by omega),support4 1 (by omega)⟩

#print axioms first228_normalized_necessary_filters
end UniformSixRelaxationProbe.First228NormalizedLocalFilters
