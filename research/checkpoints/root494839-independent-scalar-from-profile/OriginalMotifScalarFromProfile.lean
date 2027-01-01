import P196.OriginalMotifSpatialPeriod
import P196.CarrySwitchOriginalActualProfilePositiveRank

/-! Cofinal homogeneous stock reserve forces a scalar motif in any
supplied original finite motif attachment with all phases primitive.
The spatial-period parent is pending source-only qualification.
Actual profile rank positivity is an admitted supplier. No existence
of an attachment or actual profile for 196 is asserted. -/
namespace P196.OriginalMotifScalarFromProfile
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifPrefixCycle
open P196.OriginalMotifCycleBudget P196.OriginalMotifSpatialPeriod
open PaperThreeRun
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchGlobalRank
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily
open N152CarrySeparation.CarrySwitchOriginalActualProfilePositiveRank
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

-- Private list adapters copied from the existing spatial/two-stock packets.
private theorem leftD (xs ys : List Nat) (j : Nat) (h : j < xs.length) :
    (xs ++ ys).getD j 0 = xs.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left h]

private theorem shiftD (xs ys : List Nat) (j : Nat) :
    (xs ++ ys).getD (xs.length+j) 0 = ys.getD j 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (x :: (xs ++ ys)).getD ((xs.length+1)+j) 0 = ys.getD j 0
    rw [show (xs.length+1)+j = (xs.length+j)+1 by omega]
    exact ih

private theorem repD (a n j : Nat) (hj : j < n) :
    (List.replicate n a).getD j 0 = a := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [List.replicate_succ]
    | succ j =>
      simpa only [List.replicate_succ,List.getD_cons_succ] using
        ih j (by omega)

private theorem eqRep (xs : List Nat) (a : Nat)
    (h : ∀ j, j < xs.length → xs.getD j 0 = a) :
    xs = List.replicate xs.length a := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have hb : b = a := h 0 (by simp)
    have ht : ∀ j, j < xs.length → xs.getD j 0 = a := by
      intro j hj
      have h' := h (j+1) (by simp only [List.length_cons]; omega)
      exact h'
    rw [List.length_cons,List.replicate_succ,hb,← ih ht]

private theorem singletonPower (a n : Nat) :
    motifPower [a] n = List.replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change a :: motifPower [a] n = List.replicate (n+1) a
    rw [ih,List.replicate_succ]

/-- A physical homogeneous block longer than both cap lengths plus one
motif copy forces the ENTIRE stored motif to be a singleton power.
No phase return, safety, or stock evolution hypothesis is needed. -/
theorem frame_long_block_scalar (f : Frame) (k : Nat)
    (xs ys : List Nat) (a n : Nat)
    (hne : f.motif ≠ [])
    (hw : (f.word k).pairs = xs ++ (List.replicate n a ++ ys))
    (hn : f.left.length + f.right.length + f.motif.length ≤ n) :
    f.motif = motifPower [a] f.motif.length := by
  let b := (f.left ++ motifPower f.motif (k+1)).length
  let x := max xs.length f.left.length
  let m := f.motif.length
  have hm : 0 < m := List.length_pos_iff.mpr hne
  have hN : b+f.right.length = xs.length+n+ys.length := by
    have h := congrArg List.length hw
    simpa only [Frame.word,List.length_append,List.length_replicate,
      b,Nat.add_assoc] using h
  have hx1 : xs.length ≤ x := Nat.le_max_left _ _
  have hx2 : f.left.length ≤ x := Nat.le_max_right _ _
  have hx3 : x ≤ xs.length+f.left.length := by
    by_cases h : xs.length ≤ f.left.length
    · rw [show x = f.left.length by dsimp [x]; exact Nat.max_eq_right h]
      omega
    · rw [show x = xs.length by dsimp [x]; exact Nat.max_eq_left (by omega)]
      omega
  have hx4 : x+m ≤ xs.length+n := by dsimp [m] at *; omega
  have hx5 : x+m ≤ b := by dsimp [m] at *; omega
  have hblock : ∀ j, x ≤ j → j < x+m → (f.word k).pairs.getD j 0 = a := by
    intro j hj hj'
    have hjx : xs.length ≤ j := by omega
    have hsub : j-xs.length < n := by omega
    rw [hw,show j = xs.length+(j-xs.length) by omega,shiftD]
    rw [leftD (List.replicate n a) ys (j-xs.length)
      (by simpa only [List.length_replicate] using hsub)]
    exact repD a n _ hsub
  have hper : ∀ j, f.left.length ≤ j → j+m < b →
      (f.word k).pairs.getD (j+m) 0 = (f.word k).pairs.getD j 0 := by
    intro j hj hr
    exact frame_stride f k j hj hr
  have hall := interval_period_constant
    (fun j => (f.word k).pairs.getD j 0) f.left.length b m x a
    hm hx2 hx5 hper hblock
  have hcopy : ∀ j, j < m → f.motif.getD j 0 = a := by
    intro j hj
    have hjp : j < (motifPower f.motif (k+1)).length := by
      change j < (f.motif ++ motifPower f.motif k).length
      simp only [List.length_append]
      dsimp [m] at hj
      omega
    have hroom : f.left.length+j < b := by
      dsimp [b]
      rw [List.length_append]
      omega
    have h := hall (f.left.length+j) (by omega) hroom
    change (((f.left ++ motifPower f.motif (k+1)) ++ f.right).getD
      (f.left.length+j) 0) = a at h
    rw [leftD (f.left ++ motifPower f.motif (k+1)) f.right _ hroom,
      shiftD f.left (motifPower f.motif (k+1)) j] at h
    change (f.motif ++ motifPower f.motif k).getD j 0 = a at h
    exact (leftD _ _ _ hj).symm.trans h
  rw [singletonPower]
  exact eqRep f.motif a hcopy

private theorem runBlock (rs : List Run) (i : Nat) (hi : i < rs.length) :
    ∃ xs ys : List Nat, expand rs =
      xs ++ (List.replicate (rs.getD i (0,0)).2 (rs.getD i (0,0)).1 ++ ys) := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    rcases r with ⟨a,n⟩
    cases i with
    | zero => exact ⟨[],expand rs,rfl⟩
    | succ i =>
      have hi' : i < rs.length := by simp only [List.length_cons] at hi; omega
      obtain ⟨xs,ys,h⟩ := ih i hi'
      refine ⟨List.replicate n a ++ xs,ys,?_⟩
      simp only [expand,List.getD_cons_succ,h,List.append_assoc]

/-- One actual cofinal profile supplies arbitrarily long homogeneous
blocks on arbitrarily late original rows. Unlike the prior two-stock
obstruction, no second infinite coordinate or different label is needed. -/
theorem actual_cofinal_homogeneous_block
    (q : Nat → Nat) (L threshold : Nat) (ha : Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c) :
    ∀ T H : Nat, ∃ t n a : Nat, ∃ xs ys : List Nat,
      T ≤ t ∧ H ≤ n ∧
      (foldPrefix (iterPairs q L t).1 (iterPairs q L t).2).pairs =
        xs ++ (List.replicate n a ++ ys) := by
  intro T H
  have hpos := actual_profile_rank_pos q L threshold ha c hc
  obtain ⟨i,hi⟩ := (infiniteRank_positive_iff c.1.1.length c.2).mp hpos
  let K := max T H
  obtain ⟨t,ht,hctrl,hfits⟩ := hc K
  change threshold+12 ≤ t ∧ (actualRuns q L t).map Prod.fst = c.1.1 ∧
    centerWord (rows q L t) (fullWidth q L t) = c.1.2 at hctrl
  let rs := actualRuns q L t
  have hlen : rs.length = c.1.1.length := by
    have h := congrArg List.length hctrl.2.1
    simpa only [List.length_map,rs] using h
  have hKi : K ≤ (rs.getD i.val (0,0)).2 := by
    have h := hfits i
    simpa only [hi,coordinateMatch,actualLengths,rs] using h
  have hilt : i.val < rs.length := by rw [hlen]; exact i.isLt
  obtain ⟨xs,ys,hblock⟩ := runBlock rs i.val hilt
  have hs : Reduced rs ∧ expand rs =
      halfWord (rows q L t) (fullWidth q L t) := reducedRuns_spec _
  have hword : (foldPrefix (iterPairs q L t).1 (iterPairs q L t).2).pairs =
      halfWord (rows q L t) (fullWidth q L t) := by
    rfl
  exact ⟨t,(rs.getD i.val (0,0)).2,(rs.getD i.val (0,0)).1,xs,ys,
    Nat.le_trans (Nat.le_max_left T H) ht,
    Nat.le_trans (Nat.le_max_right T H) hKi,
    hword.trans (hs.2.symm.trans hblock)⟩

private def capBound (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => capBound g n + g n

private theorem capBound_le (g : Nat → Nat) (n j : Nat) (hj : j < n) :
    g j ≤ capBound g n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [capBound]
    by_cases h : j < n
    · have h' := ih h
      omega
    · have he : j = n := by omega
      subst j
      omega

private theorem stateLength {p : Nat} (C : MotifDynamics p)
    (v : Fin p) (k t : Nat) :
    (C.frame (certificateState C v k t).1).motif.length =
      (C.frame v).motif.length := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (C.frame (C.next (certificateState C v k t).1)).motif.length = _
    exact (edge_motif_length (C.edge (certificateState C v k t).1)).trans ih

/-- One cofinal actual profile forces a singleton-power motif at a
genuine future phase of ANY supplied late nonempty original attachment. -/
theorem actual_profile_forces_scalar_phase
    (q : Nat → Nat) (L threshold : Nat) (ha : Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (u : Nat) {p : Nat} (C : MotifDynamics p) (v : Fin p) (k : Nat)
    (hne : (C.frame v).motif ≠ [])
    (he : foldPrefix (iterPairs q L u).1 (iterPairs q L u).2 =
      (C.frame v).word k) :
    ∃ t a : Nat,
      (C.frame (certificateState C v k t).1).motif =
        motifPower [a] (C.frame v).motif.length := by
  let g : Nat → Nat := fun j =>
    if h : j < p then
      (C.frame ⟨j,h⟩).left.length+(C.frame ⟨j,h⟩).right.length
    else 0
  let M := capBound g p
  have hcap : ∀ i : Fin p,
      (C.frame i).left.length+(C.frame i).right.length ≤ M := by
    intro i
    have h := capBound_le g p i.val i.isLt
    simpa only [g,dif_pos i.isLt,M] using h
  obtain ⟨r,n,a,xs,ys,hur,hn,hw⟩ :=
    actual_cofinal_homogeneous_block q L threshold ha c hc u
      (M+(C.frame v).motif.length)
  let t := r-u
  let s := certificateState C v k t
  let f := C.frame s.1
  have hrow : iterPairs (iterPairs q L u).2 (iterPairs q L u).1 t =
      iterPairs q L r := by
    rw [iterPairs_restart,show u+t = r by dsimp [t]; omega]
  have hf := certificate_iterPairs_frame C v k
    (iterPairs q L u).2 (iterPairs q L u).1
    (CarryHistory.iterPairs_admissible q L u ha) he t
  rw [hrow] at hf
  have hword : (f.word s.2).pairs = xs ++ (List.replicate n a ++ ys) :=
    (congrArg (fun w : Word => w.pairs) hf).symm.trans hw
  have hm : f.motif.length = (C.frame v).motif.length := stateLength C v k t
  have hne' : f.motif ≠ [] := by
    apply List.length_pos_iff.mp
    rw [hm]
    exact List.length_pos_iff.mpr hne
  have hcap' : f.left.length+f.right.length ≤ M := hcap s.1
  have hsize : f.left.length+f.right.length+f.motif.length ≤ n := by omega
  refine ⟨t,a,?_⟩
  exact (frame_long_block_scalar f s.2 xs ys a n hne' hword hsize).trans
    (congrArg (motifPower [a]) hm)

/-- In an all-phase primitive original motif certificate, the mere
existence of an actual cofinal profile forces motif length ONE. The
explicit primitive premise is exactly the no-proper-power condition;
this result does not infer an unrestricted DFA-to-motif extraction. -/
theorem primitive_attachment_of_actual_profile_is_scalar
    (q : Nat → Nat) (L threshold : Nat) (ha : Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (u : Nat) {p : Nat} (C : MotifDynamics p) (v : Fin p) (k : Nat)
    (hne : (C.frame v).motif ≠ [])
    (he : foldPrefix (iterPairs q L u).1 (iterPairs q L u).2 =
      (C.frame v).word k)
    (hprimitive : ∀ i : Fin p, ∀ (B : List Nat) (r : Nat),
      B ≠ [] → 1 < r → (C.frame i).motif ≠ motifPower B r) :
    (C.frame v).motif.length = 1 := by
  obtain ⟨t,a,h⟩ := actual_profile_forces_scalar_phase
    q L threshold ha c hc u C v k hne he
  have hpos := List.length_pos_iff.mpr hne
  by_contra hn
  have hgt : 1 < (C.frame v).motif.length := by omega
  exact hprimitive (certificateState C v k t).1 [a]
    (C.frame v).motif.length (by simp) hgt h

#print axioms frame_long_block_scalar
#print axioms actual_cofinal_homogeneous_block
#print axioms actual_profile_forces_scalar_phase
#print axioms primitive_attachment_of_actual_profile_is_scalar
end P196.OriginalMotifScalarFromProfile
