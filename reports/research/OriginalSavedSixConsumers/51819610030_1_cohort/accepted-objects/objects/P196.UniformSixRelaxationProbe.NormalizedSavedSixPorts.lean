import P196.UniformSixRelaxationProbe.SavedSixSuccessorCoverage
import P196.UniformSixRelaxationProbe.NormalizedSixSupport
import P196.UniformSixRelaxationProbe.FiniteNormalizedFourHistoryEntry
import P196.UniformSixRelaxationProbe.FiniteNormalizedFullPorts

/-!
Exact physical six-row support on bounded original core labels.
The same field supplies every coefficient, low inlet, high inlet and
hidden witness. Five source rows require their actual uniform-right
column. The final row contributes its observed coefficient only.
No saved-table membership, hidden period or original196 entry is assumed.
-/
namespace UniformSixRelaxationProbe.NormalizedSavedSixPorts
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree StationaryTripleCycle
open StationaryGraphCertificate StationaryTripleRankData
open SavedFiveHistorySeedCoverage SavedSixSuccessorCoverage
open FiniteNormalizedFieldReadouts
open FiniteNormalizedComputedEdges (observedCode)
open FiniteNormalizedFourHistoryEntry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Physical observations discharge the exact original six-support predicate. -/
theorem first228_original_six_support
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t K : Nat)
    (hK : K+5<(Q 0).length)
    (ho : ∀ u, t≤u → u≤t+5 → origin u+3≤K)
    (hu : ∀ u, t≤u → u≤t+4 →
      Fields.column (edge228 Q) u (K+3)=sixValue rotation u)
    (w : Five) (a5 : Base)
    (hread : codeFive w=observedFive (edge228 Q) rotation t K)
    (hlast : coreId a5=observedCode (edge228 Q) rotation (t+5) K) :
    SixSupport w a5 := by
  let E := edge228 Q
  have laws : Fields.Laws E (Q 0).length (t+6) :=
    First228Fields.first228_column_laws Q hQ (t+6)
  let code := fun j => observedCode E rotation (t+j) K
  let A := fun j (k : Fin 3) =>
    normalizeCoefficient rotation (Fields.column E (t+j) (K+k.val))
  let L := fun j (k : Fin 3) =>
    normalizeInlet rotation (Fields.inlet E (t+j) (K+k.val))
  let H := fun j (k : Fin 3) =>
    normalizeInlet rotation (Fields.high E (t+j) (K+k.val))
  have ports (j : Nat) (hj : j≤5) :
      (Codes.phase (code j)).val%2=(t+j)%2 ∧
      ∀ k : Fin 3, Codes.value (code j) k=A j k ∧
        Codes.low (code j) k=L j k := by
    have hor : origin (t+j)+1≤K := by
      have hm := ho (t+j) (by omega) (by omega)
      omega
    have pp := fields_observed_code_ports E laws rotation (t+j) K
      (by omega) hK hor
    refine ⟨pp.1,?_⟩
    intro k
    rcases k with ⟨kv,hkv⟩
    have hkcases : kv=0 ∨ kv=1 ∨ kv=2 := by omega
    rcases hkcases with rfl | rfl | rfl <;> exact pp.2 ⟨_,hkv⟩
  have highPorts (j : Nat) (hj : j≤4) (k : Fin 3) :
      Codes.high (code j) k=H j k := by
    have hor : origin (t+j)+1≤K := by
      have hm := ho (t+j) (by omega) (by omega)
      omega
    exact (FiniteNormalizedFullPorts.fields_observed_high_right
      E laws rotation (t+j) K (by omega) hK hor
      (hu (t+j) (by omega) (by omega)) k).1
  have V (j : Nat) (hj : j≤5) (k : Fin 3) :
      Codes.value (code j) k=A j k := ((ports j hj).2 k).1
  have B (j : Nat) (hj : j≤4) (k : Fin 3) :
      Codes.low (code j) k=L j k := ((ports j (by omega)).2 k).2
  have hc0 : coreId w.a=code 0 := by
    simpa only [codeFive,observedFive,code,Nat.add_zero] using congrArg Codes.Five.a hread
  have hc1 : coreId w.b=code 1 := by
    simpa only [codeFive,observedFive,code] using congrArg Codes.Five.b hread
  have hc2 : coreId w.c=code 2 := by
    simpa only [codeFive,observedFive,code] using congrArg Codes.Five.c hread
  have hc3 : coreId w.d=code 3 := by
    simpa only [codeFive,observedFive,code] using congrArg Codes.Five.d hread
  have hc4 : coreId w.e=code 4 := by
    simpa only [codeFive,observedFive,code] using congrArg Codes.Five.e hread
  have hc5 : coreId a5=code 5 := hlast
  intro he k
  have het : t%2=0 := by
    change (Codes.phase (coreId w.a)).val%2=0 at he
    rw [hc0] at he
    simpa only [(ports 0 (by omega)).1,Nat.add_zero] using he
  change SharedPredecessorSix.Supported
    (Codes.value (coreId w.a) k) (Codes.value (coreId w.b) k)
    (Codes.value (coreId w.c) k) (Codes.value (coreId w.d) k)
    (Codes.value (coreId w.e) k) (Codes.value (coreId a5) k)
    (Codes.low (coreId w.a) k) (Codes.low (coreId w.b) k)
    (Codes.low (coreId w.c) k) (Codes.low (coreId w.d) k)
    (Codes.low (coreId w.e) k)
    (Codes.high (coreId w.a) k) (Codes.high (coreId w.b) k)
    (Codes.high (coreId w.c) k) (Codes.high (coreId w.d) k)
    (Codes.high (coreId w.e) k)
  rw [hc0,hc1,hc2,hc3,hc4,hc5]
  rw [V 0 (by omega) k,V 1 (by omega) k,V 2 (by omega) k,
    V 3 (by omega) k,V 4 (by omega) k,V 5 (by omega) k,
    B 0 (by omega) k,B 1 (by omega) k,B 2 (by omega) k,
    B 3 (by omega) k,B 4 (by omega) k,
    highPorts 0 (by omega) k,highPorts 1 (by omega) k,
    highPorts 2 (by omega) k,highPorts 3 (by omega) k,
    highPorts 4 (by omega) k]
  have width : (K+k.val+1)+2<(Q 0).length := by
    have hk := k.isLt
    omega
  have margin : ∀ u, t≤u → u≤t+5 → origin u+4≤K+k.val+1 := by
    intro u hu0 hu1
    have hm := ho u hu0 hu1
    omega
  have hp := NormalizedSixSupport.fields_normalized_supported
    E laws rotation t (K+k.val+1) (by omega) width het margin
  have index : (K+k.val+1)-1=K+k.val := by omega
  rw [index] at hp
  simpa only [A,L,H,Nat.add_zero] using hp

#print axioms first228_original_six_support
end UniformSixRelaxationProbe.NormalizedSavedSixPorts
