import P196.UniformSixRelaxationProbe.StationaryClockComplement
import P196.UniformSixRelaxationProbe.StationaryGraphCertificateCore
import P196.UniformSixRelaxationProbe.StationaryTripleRankData

/-!
SOURCE ONLY, UNCOMPILED.

A coherent original Row/Step history can be reference-valued at every
one-cell displacement increment and still have a nonreference excursion.
All original three-column temporal filters and saved-core index bindings
are included. The same Row, including its fourth coefficient and inlet,
is shared between adjacent steps; its period is 228, which divides
3*(304*k) for every k.

The original Step relation does not prescribe the temporal update of the
fourth coefficient or its preceding inlet. This witness supplies no
MWEdge, mwedgeOK, Fields.Laws, complete cropped-word readout, cap return,
full physical hidden-word return, or original196 Entry. It is a countercontrol to a
stationary-graph inference, not a physical-cap realization.
-/
namespace NeutralNineCap.EightBulkD13CropReferenceNonrigidity

open UniformSixRelaxationProbe
open StationaryTripleCycle
  (Phase Row uniform phase next Valid Step Certificate Filters ColumnFilters
    Turns FourStepTurns EvenNineInterval lowWCarry lowZCarry lowXCarry
    highXCarry highZCarry highWCarry nextW nextZ nextX)
open StationaryTripleProjection (Vertex project Edge step_project)
open StationaryTripleTailBridge (reference_phase_successor)
open StationaryGraphCertificate (encode)
open StationaryTripleRankData (coreCount coreId)
open N76AssemblyMod11 (displacement)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingCropControlUniformNext" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformSixRelaxationProbe.StationaryTripleTailBridge
    `UniformSixRelaxationProbe.StationaryTripleTailBridge.uniform_next))

macro "existingCropControlUniformPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformSixRelaxationProbe.StationaryTripleTailBridge
    `UniformSixRelaxationProbe.StationaryTripleTailBridge.uniform_at_phase))

macro "existingCropControlUniformComplement" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformSixRelaxationProbe.StationaryClockComplement
    `UniformSixRelaxationProbe.StationaryClockComplement.uniform_complement))

macro "existingCropControlUniformNeNine" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformSixRelaxationProbe.StationaryClockComplement
    `UniformSixRelaxationProbe.StationaryClockComplement.uniform_ne_nine))

private def referenceRow (p : Phase) : Row :=
  ⟨uniform p.val,uniform p.val,uniform p.val,
    uniform p.val,uniform p.val/10⟩

private def excursion0 : Row := ⟨2,2,2,6,0⟩
private def excursion1 : Row := ⟨8,4,4,10,0⟩
private def excursion2 : Row := ⟨17,8,8,8,0⟩

private def rows (u : Nat) : Row :=
  if u%228=0 then excursion0
  else if u%228=1 then excursion1
  else if u%228=2 then excursion2
  else referenceRow (phase u)

private theorem uniform_bound (t : Nat) : uniform t≤18 := by
  have h := existingCropControlUniformComplement (t+3)
  have hp : uniform ((t+3)+3)=uniform t := by
    have hm : ((t+3)+3)%6=t%6 := by omega
    simp only [uniform,hm]
  calc
    uniform t = 18-uniform (t+3) := hp.symm.trans h
    _ ≤ 18 := Nat.sub_le _ _

private theorem uniform_phase_next (p : Phase) :
    uniform (next p).val =
      (uniform p.val+uniform p.val/10)%10+
        (uniform p.val+uniform p.val/10)%10 := by
  have hphase : uniform (next p).val=uniform (p.val+1) := by
    simp only [uniform,next,Nat.mod_mod]
  exact hphase.trans (existingCropControlUniformNext p)

private theorem reference_valid (p : Phase) : Valid p (referenceRow p) := by
  have hu := uniform_bound p.val
  have hc : (uniform p.val+uniform p.val/10)/10=uniform p.val/10 := by
    omega
  refine ⟨hu,hu,hu,hu,by change uniform p.val/10≤1; omega,?_⟩
  simpa only [referenceRow,lowXCarry,lowZCarry,lowWCarry,hc,ite_self]
    using (existingCropControlUniformNext p).symm

private theorem reference_step (p : Phase) :
    Step p (referenceRow p) (referenceRow (next p)) := by
  have hu := uniform_bound p.val
  have hc : (uniform p.val+uniform p.val/10)/10=uniform p.val/10 := by
    omega
  refine ⟨reference_valid p,reference_valid (next p),?_,?_,?_⟩
  all_goals
    simpa only [referenceRow,nextW,nextZ,nextX,lowWCarry,lowZCarry,
      lowXCarry,highWCarry,highZCarry,highXCarry,hc,ite_self]
      using uniform_phase_next p

/-- Four explicit local witnesses, not a graph or phase census. -/
private theorem edge01 : Step (phase 0) excursion0 excursion1 := by
  decide +kernel

private theorem edge12 : Step (phase 1) excursion1 excursion2 := by
  decide +kernel

private theorem edge23 :
    Step (phase 2) excursion2 (referenceRow (phase 3)) := by
  decide +kernel

private theorem edge50 :
    Step (phase 5) (referenceRow (phase 5)) excursion0 := by
  decide +kernel

private theorem phase_of_mod228 (u r : Nat) (h : u%228=r) :
    phase u=phase r := by
  apply Fin.eq_of_val_eq
  change u%6=r%6
  omega

private theorem phase_mod228 (u : Nat) : phase (u%228)=phase u := by
  apply Fin.eq_of_val_eq
  change (u%228)%6=u%6
  omega

private theorem rows_mod228 (u : Nat) : rows (u%228)=rows u := by
  simp only [rows,Nat.mod_mod,phase_mod228]

private theorem rows_at0 (u : Nat) (h : u%228=0) :
    rows u=excursion0 := by simp only [rows,h,ite_true]

private theorem rows_at1 (u : Nat) (h : u%228=1) :
    rows u=excursion1 := by simp [rows,h]

private theorem rows_at2 (u : Nat) (h : u%228=2) :
    rows u=excursion2 := by simp [rows,h]

private theorem rows_else (u : Nat)
    (h0 : u%228≠0) (h1 : u%228≠1) (h2 : u%228≠2) :
    rows u=referenceRow (phase u) := by
  simp only [rows,if_neg h0,if_neg h1,if_neg h2]

private theorem rows_step (u : Nat) :
    Step (phase u) (rows u) (rows (u+1)) := by
  by_cases h0 : u%228=0
  · have hm : (u+1)%228=1 := by omega
    simpa only [rows_at0 u h0,rows_at1 (u+1) hm,phase_of_mod228 u 0 h0]
      using edge01
  by_cases h1 : u%228=1
  · have hm : (u+1)%228=2 := by omega
    simpa only [rows_at1 u h1,rows_at2 (u+1) hm,phase_of_mod228 u 1 h1]
      using edge12
  by_cases h2 : u%228=2
  · have hm0 : (u+1)%228≠0 := by omega
    have hm1 : (u+1)%228≠1 := by omega
    have hm2 : (u+1)%228≠2 := by omega
    have hm3 : (u+1)%228=3 := by omega
    simpa only [rows_at2 u h2,rows_else (u+1) hm0 hm1 hm2,
      phase_of_mod228 u 2 h2,phase_of_mod228 (u+1) 3 hm3] using edge23
  by_cases hlast : u%228=227
  · have hm : (u+1)%228=0 := by omega
    have hp : phase u=phase 5 := by
      apply Fin.eq_of_val_eq
      change u%6=5%6
      omega
    simpa only [rows_else u h0 h1 h2,rows_at0 (u+1) hm,hp] using edge50
  · have hm0 : (u+1)%228≠0 := by omega
    have hm1 : (u+1)%228≠1 := by omega
    have hm2 : (u+1)%228≠2 := by omega
    simpa only [rows_else u h0 h1 h2,rows_else (u+1) hm0 hm1 hm2,
      reference_phase_successor] using reference_step (phase u)

private theorem rows_reference (u : Nat) (h1 : u%228≠1) (h2 : u%228≠2) :
    project (rows u)=
      ⟨uniform u,uniform u,uniform u,uniform u/10⟩ := by
  by_cases h0 : u%228=0
  · have hm : u%6=0 := by omega
    simp [rows_at0 u h0,project,excursion0,uniform,hm]
  · have hu := uniform_bound u
    have hc : (uniform u+uniform u/10)/10=uniform u/10 := by omega
    simp only [rows_else u h0 h1 h2,project,referenceRow,
      existingCropControlUniformPhase u,hc]

/-- Reference-clock transitions do not trigger any of the original
three-column temporal rejection premises. This is symbolic arithmetic. -/
private theorem column_clock_filters
    (p : Phase) (a b c d e r0 r1 : Nat)
    (hn : a≠9)
    (hb : b=(a+a/10)%10+(a+a/10)%10) :
    ColumnFilters p a b c d e r0 r1 := by
  constructor
  · intro _hodd
    constructor
    · constructor
      · intro hlo hhi he
        omega
      · intro hlo hhi he
        omega
    · intro hsmall hfirst _hsecond _hthird
      omega
  · intro _heven he
    exact False.elim (hn he)

private theorem filters_of_reference_project
    (u : Nat) (s t c d e : Row)
    (hs : project s=⟨uniform u,uniform u,uniform u,uniform u/10⟩)
    (ht : project t=
      ⟨uniform (u+1),uniform (u+1),uniform (u+1),uniform (u+1)/10⟩) :
    Filters (phase u) s t c d e := by
  have hw : s.w=uniform u := congrArg Vertex.w hs
  have hz : s.z=uniform u := congrArg Vertex.z hs
  have hx : s.x=uniform u := congrArg Vertex.x hs
  have htw : t.w=uniform (u+1) := congrArg Vertex.w ht
  have htz : t.z=uniform (u+1) := congrArg Vertex.z ht
  have htx : t.x=uniform (u+1) := congrArg Vertex.x ht
  have hn := existingCropControlUniformNeNine u
  have hnext : uniform (u+1)=
      (uniform u+uniform u/10)%10+(uniform u+uniform u/10)%10 := by
    simpa only [uniform,phase,Nat.add_mod,Nat.mod_mod]
      using existingCropControlUniformNext (phase u)
  unfold Filters
  refine ⟨?_,?_,?_⟩
  all_goals
    simp only [hw,hz,hx,htw,htz,htx]
    exact column_clock_filters (phase u) (uniform u) (uniform (u+1))
      _ _ _ _ _ hn hnext

private theorem rows_filters (u : Nat) :
    Filters (phase u) (rows u) (rows (u+1)) (rows (u+1+1))
      (rows (u+1+1+1)) (rows (u+1+1+1+1)) := by
  by_cases h0 : u%228=0
  · rw [rows_at0 u h0,phase_of_mod228 u 0 h0]
    simp [Filters,ColumnFilters,Turns,FourStepTurns,EvenNineInterval,
      excursion0,phase]
  by_cases h1 : u%228=1
  · have hm : (u+1)%228=2 := by omega
    rw [rows_at1 u h1,rows_at2 (u+1) hm,phase_of_mod228 u 1 h1]
    simp [Filters,ColumnFilters,Turns,FourStepTurns,EvenNineInterval,
      excursion1,excursion2,phase]
  by_cases h2 : u%228=2
  · rw [rows_at2 u h2,phase_of_mod228 u 2 h2]
    simp [Filters,ColumnFilters,Turns,FourStepTurns,EvenNineInterval,
      excursion2,phase]
  · have hm1 : (u+1)%228≠1 := by omega
    have hm2 : (u+1)%228≠2 := by omega
    exact filters_of_reference_project u _ _ _ _ _
      (rows_reference u h1 h2) (rows_reference (u+1) hm1 hm2)

private theorem rows_certificate (u : Nat) :
    Certificate (phase u) (rows u) (rows (u+1)) (rows (u+1+1))
      (rows (u+1+1+1)) (rows (u+1+1+1+1)) :=
  ⟨rows_step u,rows_filters u⟩

/-- The following lookup definitions and proof are reused from the closed,
source-only reference-membership witness a0d8e3ef. They introduce no new
accepted-input assumption or graph enumeration. -/
private def referenceIndex (p : Phase) : Fin coreCount :=
  match p.val with
  | 0 => ⟨4,by change 4<159; omega⟩
  | 1 => ⟨45,by change 45<159; omega⟩
  | 2 => ⟨76,by change 76<159; omega⟩
  | 3 => ⟨109,by change 109<159; omega⟩
  | 4 => ⟨126,by change 126<159; omega⟩
  | _ => ⟨151,by change 151<159; omega⟩

/-- Isolated closed lookups keep the accepted saved-list reduction out of
the dependent phase-case proof. The separate encoding equalities reduce
only the original six-entry clock and mixed-radix arithmetic. -/
private theorem reference_saved_coreId0 :
    coreId (⟨4,by change 4<159; omega⟩ : Fin coreCount)=1524 := by
  decide +kernel

private theorem reference_encoding0 :
    encode (⟨0,by decide⟩ : Phase)
      (⟨uniform 0,uniform 0,uniform 0,uniform 0/10⟩ : Vertex)=1524 := by
  decide +kernel

private theorem reference_saved_coreId1 :
    coreId (⟨45,by change 45<159; omega⟩ : Fin coreCount)=16766 := by
  decide +kernel

private theorem reference_encoding1 :
    encode (⟨1,by decide⟩ : Phase)
      (⟨uniform 1,uniform 1,uniform 1,uniform 1/10⟩ : Vertex)=16766 := by
  decide +kernel

private theorem reference_saved_coreId2 :
    coreId (⟨76,by change 76<159; omega⟩ : Fin coreCount)=33532 := by
  decide +kernel

private theorem reference_encoding2 :
    encode (⟨2,by decide⟩ : Phase)
      (⟨uniform 2,uniform 2,uniform 2,uniform 2/10⟩ : Vertex)=33532 := by
  decide +kernel

private theorem reference_saved_coreId3 :
    coreId (⟨109,by change 109<159; omega⟩ : Fin coreCount)=53347 := by
  decide +kernel

private theorem reference_encoding3 :
    encode (⟨3,by decide⟩ : Phase)
      (⟨uniform 3,uniform 3,uniform 3,uniform 3/10⟩ : Vertex)=53347 := by
  decide +kernel

private theorem reference_saved_coreId4 :
    coreId (⟨126,by change 126<159; omega⟩ : Fin coreCount)=65541 := by
  decide +kernel

private theorem reference_encoding4 :
    encode (⟨4,by decide⟩ : Phase)
      (⟨uniform 4,uniform 4,uniform 4,uniform 4/10⟩ : Vertex)=65541 := by
  decide +kernel

private theorem reference_saved_coreId5 :
    coreId (⟨151,by change 151<159; omega⟩ : Fin coreCount)=76211 := by
  decide +kernel

private theorem reference_encoding5 :
    encode (⟨5,by decide⟩ : Phase)
      (⟨uniform 5,uniform 5,uniform 5,uniform 5/10⟩ : Vertex)=76211 := by
  decide +kernel

/-- The SAME reference coefficient triple and its determined forward inlet
have an original saved-core index. The six equalities reduce directly to
the published coreIds literal; no graph predicate is recomputed. -/
private theorem reference_vertex_coreId (p : Phase) :
    ∃ i : Fin coreCount,
      coreId i = encode p
        (⟨uniform p.val,uniform p.val,uniform p.val,uniform p.val/10⟩ :
          Vertex) := by
  refine ⟨referenceIndex p,?_⟩
  rcases p with ⟨p,hp⟩
  have hpCases : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 := by omega
  rcases hpCases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact reference_saved_coreId0.trans reference_encoding0.symm
  · exact reference_saved_coreId1.trans reference_encoding1.symm
  · exact reference_saved_coreId2.trans reference_encoding2.symm
  · exact reference_saved_coreId3.trans reference_encoding3.symm
  · exact reference_saved_coreId4.trans reference_encoding4.symm
  · exact reference_saved_coreId5.trans reference_encoding5.symm


private theorem rows_index (u : Nat) :
    ∃ i : Fin coreCount, coreId i=encode (phase u) (project (rows u)) := by
  by_cases h1 : u%228=1
  · refine ⟨⟨49,by change 49<159; omega⟩,?_⟩
    rw [rows_at1 u h1,phase_of_mod228 u 1 h1] <;> rfl
  by_cases h2 : u%228=2
  · refine ⟨⟨89,by change 89<159; omega⟩,?_⟩
    rw [rows_at2 u h2,phase_of_mod228 u 2 h2] <;> rfl
  · obtain ⟨i,hi⟩ := reference_vertex_coreId (phase u)
    refine ⟨i,?_⟩
    rw [rows_reference u h1 h2]
    simpa only [existingCropControlUniformPhase u] using hi

private theorem crop_reference (u : Nat)
    (h : displacement (u+1)=displacement u+1) :
    project (rows u)=⟨uniform u,uniform u,uniform u,uniform u/10⟩ ∧
    project (rows (u+1))=
      ⟨uniform (u+1),uniform (u+1),uniform (u+1),uniform (u+1)/10⟩ := by
  have h1 : u%228≠1 := by
    unfold displacement at h
    omega
  have h2 : u%228≠2 := by
    unfold displacement at h
    omega
  have hn1 : (u+1)%228≠1 := by
    unfold displacement at h
    omega
  have hn2 : (u+1)%228≠2 := by
    unfold displacement at h
    omega
  exact ⟨rows_reference u h1 h2,rows_reference (u+1) hn1 hn2⟩

/-- Original stationary certificates, retained indices and full three-lap
closing are compatible with reference observations at ALL actual crop-one
times. A nonreference excursion remains between those times.

The conclusion concerns the original stationary relaxation only.
No physical Fields or complete cap-return supplier is asserted. -/
theorem all_crop_reference_nonrigidity :
    ∃ W : Nat → Row, ∃ I : Nat → Fin coreCount,
      (∀ u, Certificate (phase u) (W u) (W (u+1)) (W (u+1+1))
        (W (u+1+1+1)) (W (u+1+1+1+1))) ∧
      (∀ u, coreId (I u)=encode (phase u) (project (W u))) ∧
      (∀ k u,
        W (u+3*(304*k))=W u ∧ I (u+3*(304*k))=I u) ∧
      (∀ u, displacement (u+1)=displacement u+1 →
        project (W u)=⟨uniform u,uniform u,uniform u,uniform u/10⟩ ∧
        Edge (phase u) (project (W u))
          ⟨(project (W (u+1))).z,(project (W (u+1))).x,uniform (u+1),
            ((project (W (u+1))).w+(project (W (u+1))).b)/10⟩) ∧
      (project (W 1)).w≠uniform 1 := by
  classical
  let I : Nat → Fin coreCount :=
    fun u => Classical.choose (rows_index (u%228))
  have hi : ∀ u, coreId (I u)=encode (phase u) (project (rows u)) := by
    intro u
    simpa only [I,phase_mod228,rows_mod228]
      using Classical.choose_spec (rows_index (u%228))
  refine ⟨rows,I,rows_certificate,hi,?_,?_,?_⟩
  · intro k u
    have hm : (u+3*(304*k))%228=u%228 := by omega
    have hp : phase (u+3*(304*k))=phase u := by
      apply Fin.eq_of_val_eq
      change (u+3*(304*k))%6=u%6
      omega
    constructor
    · simp only [rows,hm,hp]
    · change Classical.choose (rows_index ((u+3*(304*k))%228))=
        Classical.choose (rows_index (u%228))
      rw [hm]
  · intro u hc
    obtain ⟨hs,ht⟩ := crop_reference u hc
    refine ⟨hs,?_⟩
    have hU := uniform_bound (u+1)
    have hcarry :
        (uniform (u+1)+uniform (u+1)/10)/10=uniform (u+1)/10 := by
      omega
    have hshift :
        (⟨(project (rows (u+1))).z,(project (rows (u+1))).x,uniform (u+1),
          ((project (rows (u+1))).w+(project (rows (u+1))).b)/10⟩ : Vertex)=
        project (rows (u+1)) := by
      simp only [ht,hcarry]
    rw [hshift]
    exact step_project (phase u) (rows u) (rows (u+1)) (rows_step u)
  · change 8≠4
    omega

#print axioms all_crop_reference_nonrigidity

end NeutralNineCap.EightBulkD13CropReferenceNonrigidity
