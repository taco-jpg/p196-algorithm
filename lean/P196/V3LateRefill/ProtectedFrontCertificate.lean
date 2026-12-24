import P196.V3LateRefill.ProtectedFrontData

/-! Both-port closure and exact integer drift. Indexed witnesses and
32-row batches reuse the SourceTerminalData checking architecture.
No physical clock or protected-prefix persistence is presumed. -/
namespace V3LateRefill.ProtectedFrontCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def pick : List Row → Nat → Option Row
  | [],_ => none
  | S::_,0 => some S
  | _::T,n+1 => pick T n

private theorem mem_of_pick (L : List Row) (n : Nat) (S : Row)
    (h : pick L n=some S) : S∈L := by
  induction L generalizing n with
  | nil => simp [pick] at h
  | cons X L ih =>
    cases n with
    | zero =>
      have hx : X=S := Option.some.inj h
      rw [←hx]
      simp
    | succ n => exact List.mem_cons.mpr (Or.inr (ih n h))

abbrev rowBounds (p : Fin 8) (r : Row) : Prop :=
  r.residue<20 ∧ r.value≤18 ∧ r.neighbor≤18 ∧ r.potential≤51 ∧
    r.value≠bulk p r.residue

def entries (p : Fin 8) : List (Row × (Nat × Nat)) :=
  (rows p).zip (successors p)

def checkEntry (p : Fin 8) (E : Row × (Nat × Nat)) : Bool :=
  decide (rowBounds p E.1) && [0,1].all fun h =>
    match pick (rows (P8UniversalPump.nextPhase p))
      (if h=0 then E.2.1 else E.2.2) with
    | none => false
    | some z =>
      match step (E.1.state p) h with
      | none => false
      | some (s,delta) => decide (s=z.state (P8UniversalPump.nextPhase p) ∧
          (z.potential : Int)-(E.1.potential : Int)=22*delta+5)

private theorem all_from_slice (L : List (Row × (Nat × Nat)))
    (f : (Row × (Nat × Nat)) → Bool) (n m : Nat)
    (htake : ((L.drop n).take m).all f=true)
    (hdrop : (L.drop (n+m)).all f=true) :
    (L.drop n).all f=true := by
  have hd : ((L.drop n).drop m).all f=true := by
    simpa only [List.drop_drop,Nat.add_comm] using hdrop
  have h := congrArg (fun K : List (Row × (Nat × Nat)) => K.all f)
    (List.take_append_drop m (L.drop n))
  simpa only [List.all_append,htake,hd,Bool.true_and] using h.symm

private theorem phase_0_batch_0 :
    (((entries ⟨0,by decide⟩).drop 0).take 32).all (checkEntry ⟨0,by decide⟩)=true := by
  decide +kernel

private theorem phase_0_batch_1 :
    (((entries ⟨0,by decide⟩).drop 32).take 32).all (checkEntry ⟨0,by decide⟩)=true := by
  decide +kernel

private theorem phase_0_batch_2 :
    (((entries ⟨0,by decide⟩).drop 64).take 32).all (checkEntry ⟨0,by decide⟩)=true := by
  decide +kernel

private theorem phase_0_batch_3 :
    (((entries ⟨0,by decide⟩).drop 96).take 32).all (checkEntry ⟨0,by decide⟩)=true := by
  decide +kernel

private theorem phase_0_checked : (entries ⟨0,by decide⟩).all (checkEntry ⟨0,by decide⟩)=true := by
  have h4 : ((entries ⟨0,by decide⟩).drop 128).all (checkEntry ⟨0,by decide⟩)=true := by
    decide +kernel
  have h3 := all_from_slice (entries ⟨0,by decide⟩) (checkEntry ⟨0,by decide⟩) 96 32
    phase_0_batch_3 h4
  have h2 := all_from_slice (entries ⟨0,by decide⟩) (checkEntry ⟨0,by decide⟩) 64 32
    phase_0_batch_2 h3
  have h1 := all_from_slice (entries ⟨0,by decide⟩) (checkEntry ⟨0,by decide⟩) 32 32
    phase_0_batch_1 h2
  have h0 := all_from_slice (entries ⟨0,by decide⟩) (checkEntry ⟨0,by decide⟩) 0 32
    phase_0_batch_0 h1
  simpa only [List.drop_zero] using h0

private theorem phase_0_coverage : (entries ⟨0,by decide⟩).map Prod.fst=rows ⟨0,by decide⟩ := by
  decide +kernel

private theorem phase_1_batch_0 :
    (((entries ⟨1,by decide⟩).drop 0).take 32).all (checkEntry ⟨1,by decide⟩)=true := by
  decide +kernel

private theorem phase_1_batch_1 :
    (((entries ⟨1,by decide⟩).drop 32).take 32).all (checkEntry ⟨1,by decide⟩)=true := by
  decide +kernel

private theorem phase_1_batch_2 :
    (((entries ⟨1,by decide⟩).drop 64).take 32).all (checkEntry ⟨1,by decide⟩)=true := by
  decide +kernel

private theorem phase_1_batch_3 :
    (((entries ⟨1,by decide⟩).drop 96).take 32).all (checkEntry ⟨1,by decide⟩)=true := by
  decide +kernel

private theorem phase_1_checked : (entries ⟨1,by decide⟩).all (checkEntry ⟨1,by decide⟩)=true := by
  have h4 : ((entries ⟨1,by decide⟩).drop 128).all (checkEntry ⟨1,by decide⟩)=true := by
    decide +kernel
  have h3 := all_from_slice (entries ⟨1,by decide⟩) (checkEntry ⟨1,by decide⟩) 96 32
    phase_1_batch_3 h4
  have h2 := all_from_slice (entries ⟨1,by decide⟩) (checkEntry ⟨1,by decide⟩) 64 32
    phase_1_batch_2 h3
  have h1 := all_from_slice (entries ⟨1,by decide⟩) (checkEntry ⟨1,by decide⟩) 32 32
    phase_1_batch_1 h2
  have h0 := all_from_slice (entries ⟨1,by decide⟩) (checkEntry ⟨1,by decide⟩) 0 32
    phase_1_batch_0 h1
  simpa only [List.drop_zero] using h0

private theorem phase_1_coverage : (entries ⟨1,by decide⟩).map Prod.fst=rows ⟨1,by decide⟩ := by
  decide +kernel

private theorem phase_2_batch_0 :
    (((entries ⟨2,by decide⟩).drop 0).take 32).all (checkEntry ⟨2,by decide⟩)=true := by
  decide +kernel

private theorem phase_2_batch_1 :
    (((entries ⟨2,by decide⟩).drop 32).take 32).all (checkEntry ⟨2,by decide⟩)=true := by
  decide +kernel

private theorem phase_2_batch_2 :
    (((entries ⟨2,by decide⟩).drop 64).take 32).all (checkEntry ⟨2,by decide⟩)=true := by
  decide +kernel

private theorem phase_2_batch_3 :
    (((entries ⟨2,by decide⟩).drop 96).take 32).all (checkEntry ⟨2,by decide⟩)=true := by
  decide +kernel

private theorem phase_2_checked : (entries ⟨2,by decide⟩).all (checkEntry ⟨2,by decide⟩)=true := by
  have h4 : ((entries ⟨2,by decide⟩).drop 128).all (checkEntry ⟨2,by decide⟩)=true := by
    decide +kernel
  have h3 := all_from_slice (entries ⟨2,by decide⟩) (checkEntry ⟨2,by decide⟩) 96 32
    phase_2_batch_3 h4
  have h2 := all_from_slice (entries ⟨2,by decide⟩) (checkEntry ⟨2,by decide⟩) 64 32
    phase_2_batch_2 h3
  have h1 := all_from_slice (entries ⟨2,by decide⟩) (checkEntry ⟨2,by decide⟩) 32 32
    phase_2_batch_1 h2
  have h0 := all_from_slice (entries ⟨2,by decide⟩) (checkEntry ⟨2,by decide⟩) 0 32
    phase_2_batch_0 h1
  simpa only [List.drop_zero] using h0

private theorem phase_2_coverage : (entries ⟨2,by decide⟩).map Prod.fst=rows ⟨2,by decide⟩ := by
  decide +kernel

private theorem phase_3_batch_0 :
    (((entries ⟨3,by decide⟩).drop 0).take 32).all (checkEntry ⟨3,by decide⟩)=true := by
  decide +kernel

private theorem phase_3_batch_1 :
    (((entries ⟨3,by decide⟩).drop 32).take 32).all (checkEntry ⟨3,by decide⟩)=true := by
  decide +kernel

private theorem phase_3_batch_2 :
    (((entries ⟨3,by decide⟩).drop 64).take 32).all (checkEntry ⟨3,by decide⟩)=true := by
  decide +kernel

private theorem phase_3_batch_3 :
    (((entries ⟨3,by decide⟩).drop 96).take 32).all (checkEntry ⟨3,by decide⟩)=true := by
  decide +kernel

private theorem phase_3_checked : (entries ⟨3,by decide⟩).all (checkEntry ⟨3,by decide⟩)=true := by
  have h4 : ((entries ⟨3,by decide⟩).drop 128).all (checkEntry ⟨3,by decide⟩)=true := by
    decide +kernel
  have h3 := all_from_slice (entries ⟨3,by decide⟩) (checkEntry ⟨3,by decide⟩) 96 32
    phase_3_batch_3 h4
  have h2 := all_from_slice (entries ⟨3,by decide⟩) (checkEntry ⟨3,by decide⟩) 64 32
    phase_3_batch_2 h3
  have h1 := all_from_slice (entries ⟨3,by decide⟩) (checkEntry ⟨3,by decide⟩) 32 32
    phase_3_batch_1 h2
  have h0 := all_from_slice (entries ⟨3,by decide⟩) (checkEntry ⟨3,by decide⟩) 0 32
    phase_3_batch_0 h1
  simpa only [List.drop_zero] using h0

private theorem phase_3_coverage : (entries ⟨3,by decide⟩).map Prod.fst=rows ⟨3,by decide⟩ := by
  decide +kernel

private theorem phase_4_batch_0 :
    (((entries ⟨4,by decide⟩).drop 0).take 32).all (checkEntry ⟨4,by decide⟩)=true := by
  decide +kernel

private theorem phase_4_batch_1 :
    (((entries ⟨4,by decide⟩).drop 32).take 32).all (checkEntry ⟨4,by decide⟩)=true := by
  decide +kernel

private theorem phase_4_batch_2 :
    (((entries ⟨4,by decide⟩).drop 64).take 32).all (checkEntry ⟨4,by decide⟩)=true := by
  decide +kernel

private theorem phase_4_batch_3 :
    (((entries ⟨4,by decide⟩).drop 96).take 32).all (checkEntry ⟨4,by decide⟩)=true := by
  decide +kernel

private theorem phase_4_checked : (entries ⟨4,by decide⟩).all (checkEntry ⟨4,by decide⟩)=true := by
  have h4 : ((entries ⟨4,by decide⟩).drop 128).all (checkEntry ⟨4,by decide⟩)=true := by
    decide +kernel
  have h3 := all_from_slice (entries ⟨4,by decide⟩) (checkEntry ⟨4,by decide⟩) 96 32
    phase_4_batch_3 h4
  have h2 := all_from_slice (entries ⟨4,by decide⟩) (checkEntry ⟨4,by decide⟩) 64 32
    phase_4_batch_2 h3
  have h1 := all_from_slice (entries ⟨4,by decide⟩) (checkEntry ⟨4,by decide⟩) 32 32
    phase_4_batch_1 h2
  have h0 := all_from_slice (entries ⟨4,by decide⟩) (checkEntry ⟨4,by decide⟩) 0 32
    phase_4_batch_0 h1
  simpa only [List.drop_zero] using h0

private theorem phase_4_coverage : (entries ⟨4,by decide⟩).map Prod.fst=rows ⟨4,by decide⟩ := by
  decide +kernel

private theorem phase_5_batch_0 :
    (((entries ⟨5,by decide⟩).drop 0).take 32).all (checkEntry ⟨5,by decide⟩)=true := by
  decide +kernel

private theorem phase_5_batch_1 :
    (((entries ⟨5,by decide⟩).drop 32).take 32).all (checkEntry ⟨5,by decide⟩)=true := by
  decide +kernel

private theorem phase_5_batch_2 :
    (((entries ⟨5,by decide⟩).drop 64).take 32).all (checkEntry ⟨5,by decide⟩)=true := by
  decide +kernel

private theorem phase_5_batch_3 :
    (((entries ⟨5,by decide⟩).drop 96).take 32).all (checkEntry ⟨5,by decide⟩)=true := by
  decide +kernel

private theorem phase_5_checked : (entries ⟨5,by decide⟩).all (checkEntry ⟨5,by decide⟩)=true := by
  have h4 : ((entries ⟨5,by decide⟩).drop 128).all (checkEntry ⟨5,by decide⟩)=true := by
    decide +kernel
  have h3 := all_from_slice (entries ⟨5,by decide⟩) (checkEntry ⟨5,by decide⟩) 96 32
    phase_5_batch_3 h4
  have h2 := all_from_slice (entries ⟨5,by decide⟩) (checkEntry ⟨5,by decide⟩) 64 32
    phase_5_batch_2 h3
  have h1 := all_from_slice (entries ⟨5,by decide⟩) (checkEntry ⟨5,by decide⟩) 32 32
    phase_5_batch_1 h2
  have h0 := all_from_slice (entries ⟨5,by decide⟩) (checkEntry ⟨5,by decide⟩) 0 32
    phase_5_batch_0 h1
  simpa only [List.drop_zero] using h0

private theorem phase_5_coverage : (entries ⟨5,by decide⟩).map Prod.fst=rows ⟨5,by decide⟩ := by
  decide +kernel

private theorem phase_6_batch_0 :
    (((entries ⟨6,by decide⟩).drop 0).take 32).all (checkEntry ⟨6,by decide⟩)=true := by
  decide +kernel

private theorem phase_6_batch_1 :
    (((entries ⟨6,by decide⟩).drop 32).take 32).all (checkEntry ⟨6,by decide⟩)=true := by
  decide +kernel

private theorem phase_6_batch_2 :
    (((entries ⟨6,by decide⟩).drop 64).take 32).all (checkEntry ⟨6,by decide⟩)=true := by
  decide +kernel

private theorem phase_6_batch_3 :
    (((entries ⟨6,by decide⟩).drop 96).take 32).all (checkEntry ⟨6,by decide⟩)=true := by
  decide +kernel

private theorem phase_6_checked : (entries ⟨6,by decide⟩).all (checkEntry ⟨6,by decide⟩)=true := by
  have h4 : ((entries ⟨6,by decide⟩).drop 128).all (checkEntry ⟨6,by decide⟩)=true := by
    decide +kernel
  have h3 := all_from_slice (entries ⟨6,by decide⟩) (checkEntry ⟨6,by decide⟩) 96 32
    phase_6_batch_3 h4
  have h2 := all_from_slice (entries ⟨6,by decide⟩) (checkEntry ⟨6,by decide⟩) 64 32
    phase_6_batch_2 h3
  have h1 := all_from_slice (entries ⟨6,by decide⟩) (checkEntry ⟨6,by decide⟩) 32 32
    phase_6_batch_1 h2
  have h0 := all_from_slice (entries ⟨6,by decide⟩) (checkEntry ⟨6,by decide⟩) 0 32
    phase_6_batch_0 h1
  simpa only [List.drop_zero] using h0

private theorem phase_6_coverage : (entries ⟨6,by decide⟩).map Prod.fst=rows ⟨6,by decide⟩ := by
  decide +kernel

private theorem phase_7_batch_0 :
    (((entries ⟨7,by decide⟩).drop 0).take 32).all (checkEntry ⟨7,by decide⟩)=true := by
  decide +kernel

private theorem phase_7_batch_1 :
    (((entries ⟨7,by decide⟩).drop 32).take 32).all (checkEntry ⟨7,by decide⟩)=true := by
  decide +kernel

private theorem phase_7_batch_2 :
    (((entries ⟨7,by decide⟩).drop 64).take 32).all (checkEntry ⟨7,by decide⟩)=true := by
  decide +kernel

private theorem phase_7_batch_3 :
    (((entries ⟨7,by decide⟩).drop 96).take 32).all (checkEntry ⟨7,by decide⟩)=true := by
  decide +kernel

private theorem phase_7_checked : (entries ⟨7,by decide⟩).all (checkEntry ⟨7,by decide⟩)=true := by
  have h4 : ((entries ⟨7,by decide⟩).drop 128).all (checkEntry ⟨7,by decide⟩)=true := by
    decide +kernel
  have h3 := all_from_slice (entries ⟨7,by decide⟩) (checkEntry ⟨7,by decide⟩) 96 32
    phase_7_batch_3 h4
  have h2 := all_from_slice (entries ⟨7,by decide⟩) (checkEntry ⟨7,by decide⟩) 64 32
    phase_7_batch_2 h3
  have h1 := all_from_slice (entries ⟨7,by decide⟩) (checkEntry ⟨7,by decide⟩) 32 32
    phase_7_batch_1 h2
  have h0 := all_from_slice (entries ⟨7,by decide⟩) (checkEntry ⟨7,by decide⟩) 0 32
    phase_7_batch_0 h1
  simpa only [List.drop_zero] using h0

private theorem phase_7_coverage : (entries ⟨7,by decide⟩).map Prod.fst=rows ⟨7,by decide⟩ := by
  decide +kernel

theorem checked (p : Fin 8) : (entries p).all (checkEntry p)=true := by
  rcases p with ⟨p,hp⟩
  have h : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact phase_0_checked
  · exact phase_1_checked
  · exact phase_2_checked
  · exact phase_3_checked
  · exact phase_4_checked
  · exact phase_5_checked
  · exact phase_6_checked
  · exact phase_7_checked

private theorem coverage (p : Fin 8) : (entries p).map Prod.fst=rows p := by
  rcases p with ⟨p,hp⟩
  have h : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact phase_0_coverage
  · exact phase_1_coverage
  · exact phase_2_coverage
  · exact phase_3_coverage
  · exact phase_4_coverage
  · exact phase_5_coverage
  · exact phase_6_coverage
  · exact phase_7_coverage

private theorem row_checked (p : Fin 8) (r : Row) (hr : r∈rows p) :
    ∃ a b, checkEntry p (r,(a,b))=true := by
  have hm : r∈(entries p).map Prod.fst := by
    rw [coverage]
    exact hr
  obtain ⟨E,hE,hES⟩ := List.mem_map.mp hm
  obtain ⟨R,a,b⟩ := E
  change R=r at hES
  subst R
  exact ⟨a,b,List.all_eq_true.mp (checked p) (r,(a,b)) hE⟩

private theorem and_true_parts {a b : Bool} (h : (a && b)=true) :
    a=true ∧ b=true := by
  cases a <;> cases b <;> simp_all

abbrev Certified (s : State) (p : Nat) : Prop :=
  (⟨s.residue,s.value,s.neighbor,p⟩ : Row) ∈ rows s.phase

theorem certified_bounds (s : State) (p : Nat) (hc : Certified s p) :
    s.residue<20 ∧ s.value≤18 ∧ s.neighbor≤18 ∧ p≤51 ∧
      s.value≠bulk s.phase s.residue := by
  obtain ⟨a,b,h⟩ := row_checked s.phase
    (⟨s.residue,s.value,s.neighbor,p⟩ : Row) hc
  exact of_decide_eq_true (and_true_parts h).1

theorem certified_potential_le (s : State) (p : Nat) (hc : Certified s p) :
    p≤51 := (certified_bounds s p hc).2.2.2.1

theorem step_certified (s : State) (p h : Nat)
    (hc : Certified s p) (hh : h≤1) :
    ∃ s' delta p', step s h=some (s',delta) ∧ Certified s' p' ∧ p'≤51 ∧
      (p' : Int)-(p : Int)=22*delta+5 := by
  obtain ⟨a,b,hrow⟩ := row_checked s.phase
    (⟨s.residue,s.value,s.neighbor,p⟩ : Row) hc
  have hports := (and_true_parts hrow).2
  have hm : h ∈ [0,1] := by
    simp only [List.mem_cons,List.mem_singleton]
    omega
  have hgood := List.all_eq_true.mp hports h hm
  change (match pick (rows (P8UniversalPump.nextPhase s.phase))
      (if h=0 then a else b) with
    | none => false
    | some z =>
      match step s h with
      | none => false
      | some (s',delta) => decide (s'=z.state (P8UniversalPump.nextPhase s.phase) ∧
          (z.potential : Int)-(p : Int)=22*delta+5))=true at hgood
  cases hpick : pick (rows (P8UniversalPump.nextPhase s.phase))
      (if h=0 then a else b) with
  | none => simp only [hpick,Bool.false_eq_true] at hgood
  | some z =>
    have hz := mem_of_pick _ _ _ hpick
    simp only [hpick] at hgood
    cases he : step s h with
    | none => simp only [he,Bool.false_eq_true] at hgood
    | some edge =>
      rcases edge with ⟨s',delta⟩
      simp only [he] at hgood
      obtain ⟨hstate,hphi⟩ := of_decide_eq_true hgood
      have hcert : Certified (z.state (P8UniversalPump.nextPhase s.phase)) z.potential := by
        exact hz
      have hcert' : Certified s' z.potential := by
        rw [hstate]
        exact hcert
      exact ⟨s',delta,z.potential,rfl,hcert',
        certified_potential_le s' z.potential hcert',hphi⟩

/-- Finite state membership, with no implicit physical source claim. -/
theorem source_seeds :
    Certified ⟨⟨4,by decide⟩,19,0,17⟩ 18 ∧
    Certified ⟨⟨4,by decide⟩,19,0,18⟩ 18 ∧
    Certified ⟨⟨5,by decide⟩,19,9,8⟩ 23 ∧
    Certified ⟨⟨5,by decide⟩,19,9,9⟩ 23 := by
  decide +kernel

#print axioms checked
#print axioms certified_bounds
#print axioms certified_potential_le
#print axioms step_certified
#print axioms source_seeds
end V3LateRefill.ProtectedFrontCertificate
