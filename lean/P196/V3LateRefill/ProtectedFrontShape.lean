import P196.V3LateRefill.ProtectedFrontData

/-! Generic semantics of the finite boundary map. No certificate membership,
physical source, or future protected interval is assumed by these lemmas. -/
namespace V3LateRefill.ProtectedFrontCertificate
open Agent120.Neutral LatticeBand
set_option Elab.async false
set_option maxHeartbeats 8000000

def expectedAt (s : State) (i : Nat) : Nat :=
  bulk (P8UniversalPump.nextPhase s.phase) (s.residue+18+i)

private theorem expectedAt_two (s : State) :
    expectedAt s 2=bulk (P8UniversalPump.nextPhase s.phase) s.residue := by
  simp [expectedAt,bulk,Nat.add_assoc,Nat.add_mod]

theorem candidateIndex_spec (s : State) (h i : Nat)
    (hi : candidateIndex s h=some i) :
    i≤2 ∧ (output s h).getD i 0≠expectedAt s i ∧
      ∀ j<i,(output s h).getD j 0=expectedAt s j := by
  unfold candidateIndex at hi
  dsimp only at hi
  split at hi
  next h0 =>
    have he : 0=i := Option.some.inj hi
    subst i
    refine ⟨by decide,h0,?_⟩
    intro j hj
    omega
  next h0 =>
    have he0 : (output s h).getD 0 0=expectedAt s 0 := by
      exact Classical.byContradiction h0
    split at hi
    next h1 =>
      have he : 1=i := Option.some.inj hi
      subst i
      refine ⟨by decide,h1,?_⟩
      intro j hj
      have hj0 : j=0 := by omega
      simpa only [hj0] using he0
    next h1 =>
      have he1 : (output s h).getD 1 0=expectedAt s 1 := by
        exact Classical.byContradiction h1
      split at hi
      next h2 =>
        have he : 2=i := Option.some.inj hi
        subst i
        refine ⟨by decide,?_,?_⟩
        · simpa only [expectedAt_two] using h2
        · intro j hj
          have hj2 : j=0 ∨ j=1 := by omega
          rcases hj2 with rfl|rfl
          · exact he0
          · exact he1
      next h2 => cases hi

theorem step_shape (s z : State) (h : Nat) (delta : Int)
    (hs : step s h=some (z,delta)) :
    ∃ i, i≤2 ∧ candidateIndex s h=some i ∧
      z=⟨P8UniversalPump.nextPhase s.phase,(s.residue+18+i)%20,
        (output s h).getD i 0,(output s h).getD (i+1) 0⟩ ∧
      delta=(i : Int)-2 ∧ (output s h).getD i 0≠expectedAt s i ∧
      ∀ j<i,(output s h).getD j 0=expectedAt s j := by
  cases hc : candidateIndex s h with
  | none => simp [step,hc] at hs
  | some i =>
    have hp : (⟨P8UniversalPump.nextPhase s.phase,(s.residue+18+i)%20,
        (output s h).getD i 0,(output s h).getD (i+1) 0⟩,
        (i : Int)-2)=(z,delta) := by
      exact Option.some.inj (by simpa only [step,hc] using hs)
    have hz := (congrArg Prod.fst hp).symm
    have hd := (congrArg Prod.snd hp).symm
    obtain ⟨hi,hm,hpre⟩ := candidateIndex_spec s h i hc
    exact ⟨i,hi,rfl,hz,hd,hm,hpre⟩

theorem step_delta_bounds (s z : State) (h : Nat) (delta : Int)
    (hs : step s h=some (z,delta)) : -2≤delta ∧ delta≤0 := by
  obtain ⟨i,hi,hc,hz,hd,hm,hpre⟩ := step_shape s z h delta hs
  omega

theorem output_length (s : State) (h : Nat) : (output s h).length=4 := by
  unfold output MultiCounterJunction.NoGo.combineWindow
  split <;> simp [norm_length,sourceWindow]

private theorem take_pair (O : List Nat) (i : Nat) (hlen : O.length=4) (hi : i≤2) :
    O.take (i+2)=O.take i++[O.getD i 0,O.getD (i+1) 0] := by
  cases O with
  | nil => simp at hlen
  | cons a O =>
    cases O with
    | nil => simp at hlen
    | cons b O =>
      cases O with
      | nil => simp at hlen
      | cons c O =>
        cases O with
        | nil => simp at hlen
        | cons d O =>
          cases O with
          | cons e O => simp only [List.length_cons] at hlen; omega
          | nil =>
            have hh : i=0 ∨ i=1 ∨ i=2 := by omega
            rcases hh with rfl|rfl|rfl <;> rfl

private theorem take_prefix (O : List Nat) (i x y : Nat)
    (hlen : 2≤O.length) (hi : i≤2)
    (h0 : 0<i → O.getD 0 0=x) (h1 : 1<i → O.getD 1 0=y) :
    O.take i=[x,y].take i := by
  cases O with
  | nil => simp at hlen
  | cons a O =>
    cases O with
    | nil => simp at hlen
    | cons b O =>
      have hh : i=0 ∨ i=1 ∨ i=2 := by omega
      rcases hh with rfl|rfl|rfl <;> simp_all

private theorem clean_recut_checked : ∀ p : Fin 8, ∀ r : Fin 20, ∀ i : Fin 3,
    (2≤r.val+i.val →
      (P8UniversalPump.tile p).take r.val ++
        [bulk p r.val,bulk p (r.val+1)].take i.val =
      (P8UniversalPump.tile p).take (((r.val+i.val)%20+18)%20) ++
        [bulk p ((r.val+i.val)%20+18),bulk p ((r.val+i.val)%20+19)]) ∧
    (r.val+i.val<2 →
      P8UniversalPump.tile p ++ ((P8UniversalPump.tile p).take r.val ++
        [bulk p r.val,bulk p (r.val+1)].take i.val) =
      (P8UniversalPump.tile p).take (((r.val+i.val)%20+18)%20) ++
        [bulk p ((r.val+i.val)%20+18),bulk p ((r.val+i.val)%20+19)]) := by
  decide +kernel

theorem step_recut (s z : State) (h i : Nat) (delta : Int)
    (hs : step s h=some (z,delta)) (hc : candidateIndex s h=some i) :
    (2≤(start s).val+i →
      (P8UniversalPump.tile (P8UniversalPump.nextPhase s.phase)).take (start s).val ++
        (output s h).take (i+2) =
      (P8UniversalPump.tile (P8UniversalPump.nextPhase s.phase)).take (start z).val ++
        sourceWindow z) ∧
    ((start s).val+i<2 →
      P8UniversalPump.tile (P8UniversalPump.nextPhase s.phase) ++
        ((P8UniversalPump.tile (P8UniversalPump.nextPhase s.phase)).take (start s).val ++
          (output s h).take (i+2)) =
      (P8UniversalPump.tile (P8UniversalPump.nextPhase s.phase)).take (start z).val ++
        sourceWindow z) := by
  obtain ⟨j,hj,hcj,hz,hd,hm,hpre⟩ := step_shape s z h delta hs
  have hji : j=i := Option.some.inj (hcj.symm.trans hc)
  subst j
  let p := P8UniversalPump.nextPhase s.phase
  let r := start s
  have hip : i<3 := by omega
  have hrec := clean_recut_checked p r ⟨i,hip⟩
  have hprefix : (output s h).take i=
      [bulk p r.val,bulk p (r.val+1)].take i := by
    apply take_prefix _ _ _ _ (by rw [output_length]; decide) hj
    · intro hpos
      simpa [expectedAt,p,r,bulk,start,Nat.add_mod] using hpre 0 hpos
    · intro hpos
      simpa [expectedAt,p,r,bulk,start,Nat.add_mod] using hpre 1 hpos
  have hpair := take_pair (output s h) i (output_length s h) hj
  have hzphase : z.phase=p := by rw [hz]
  have hres : z.residue=(r.val+i)%20 := by
    rw [hz]
    change (s.residue+18+i)%20=(((s.residue+18)%20)+i)%20
    simp only [Nat.add_mod,Nat.mod_mod]
  have hv : z.value=(output s h).getD i 0 := by rw [hz]
  have hn : z.neighbor=(output s h).getD (i+1) 0 := by rw [hz]
  constructor
  · intro hr
    calc
      (P8UniversalPump.tile p).take r.val ++ (output s h).take (i+2) =
          ((P8UniversalPump.tile p).take r.val ++
            [bulk p r.val,bulk p (r.val+1)].take i) ++
            [(output s h).getD i 0,(output s h).getD (i+1) 0] := by
        simp only [hpair,hprefix,List.append_assoc]
      _ = ((P8UniversalPump.tile p).take (((r.val+i)%20+18)%20) ++
          [bulk p ((r.val+i)%20+18),bulk p ((r.val+i)%20+19)]) ++
          [(output s h).getD i 0,(output s h).getD (i+1) 0] := by rw [hrec.1 hr]
      _ = (P8UniversalPump.tile p).take (start z).val ++ sourceWindow z := by
        simp only [start,sourceWindow,hzphase,hres,hv,hn,List.append_assoc,
          List.cons_append,List.nil_append]
  · intro hr
    calc
      P8UniversalPump.tile p ++
          ((P8UniversalPump.tile p).take r.val ++ (output s h).take (i+2)) =
          (P8UniversalPump.tile p ++ ((P8UniversalPump.tile p).take r.val ++
            [bulk p r.val,bulk p (r.val+1)].take i)) ++
            [(output s h).getD i 0,(output s h).getD (i+1) 0] := by
        simp only [hpair,hprefix,List.append_assoc]
      _ = ((P8UniversalPump.tile p).take (((r.val+i)%20+18)%20) ++
          [bulk p ((r.val+i)%20+18),bulk p ((r.val+i)%20+19)]) ++
          [(output s h).getD i 0,(output s h).getD (i+1) 0] := by rw [hrec.2 hr]
      _ = (P8UniversalPump.tile p).take (start z).val ++ sourceWindow z := by
        simp only [start,sourceWindow,hzphase,hres,hv,hn,List.append_assoc,
          List.cons_append,List.nil_append]

private theorem clean_contact_prefix (p : Fin 8) (r i : Nat) (hr : r+i<2) :
    (P8UniversalPump.tile p).take r ++ [bulk p r,bulk p (r+1)].take i =
      (P8UniversalPump.tile p).take (r+i) := by
  have hcases : (r=0 ∧ i=0) ∨ (r=0 ∧ i=1) ∨ (r=1 ∧ i=0) := by omega
  rcases hcases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp
  · have hlen := (P8UniversalPump.phase_bounds p).2.1
    cases ht : P8UniversalPump.tile p with
    | nil => simp [ht] at hlen
    | cons a tail => simp [bulk,ht]
  · simp

/-- The cap-contact branch retains the actual first defect and its neighbor;
it does not insert a tile that is absent from the physical source. -/
theorem step_contact_prefix (s z : State) (h i : Nat) (delta : Int)
    (hs : step s h=some (z,delta)) (hc : candidateIndex s h=some i)
    (hr : (start s).val+i<2) :
    (P8UniversalPump.tile (P8UniversalPump.nextPhase s.phase)).take (start s).val ++
        (output s h).take (i+2) =
      (P8UniversalPump.tile (P8UniversalPump.nextPhase s.phase)).take ((start s).val+i) ++
        [z.value,z.neighbor] ∧
    z.residue=(start s).val+i := by
  obtain ⟨j,hj,hcj,hz,hd,hm,hpre⟩ := step_shape s z h delta hs
  have hji : j=i := Option.some.inj (hcj.symm.trans hc)
  subst j
  let p := P8UniversalPump.nextPhase s.phase
  let r := (start s).val
  have hprefix : (output s h).take i=
      [bulk p r,bulk p (r+1)].take i := by
    apply take_prefix _ _ _ _ (by rw [output_length]; decide) hj
    · intro hpos
      simpa [expectedAt,p,r,bulk,start,Nat.add_mod] using hpre 0 hpos
    · intro hpos
      simpa [expectedAt,p,r,bulk,start,Nat.add_mod] using hpre 1 hpos
  have hpair := take_pair (output s h) i (output_length s h) hj
  have hres : z.residue=(r+i)%20 := by
    rw [hz]
    change (s.residue+18+i)%20=(((s.residue+18)%20)+i)%20
    simp only [Nat.add_mod,Nat.mod_mod]
  have hv : z.value=(output s h).getD i 0 := by rw [hz]
  have hn : z.neighbor=(output s h).getD (i+1) 0 := by rw [hz]
  constructor
  · calc
      (P8UniversalPump.tile p).take r ++ (output s h).take (i+2) =
          ((P8UniversalPump.tile p).take r ++
            [bulk p r,bulk p (r+1)].take i) ++
            [(output s h).getD i 0,(output s h).getD (i+1) 0] := by
        simp only [hpair,hprefix,List.append_assoc]
      _ = (P8UniversalPump.tile p).take (r+i) ++ [z.value,z.neighbor] := by
        rw [clean_contact_prefix p r i hr,hv,hn]
  · rw [hres,Nat.mod_eq_of_lt (by omega : r+i<20)]

#print axioms candidateIndex_spec
#print axioms step_shape
#print axioms step_delta_bounds
#print axioms output_length
#print axioms step_recut
#print axioms step_contact_prefix
end V3LateRefill.ProtectedFrontCertificate

