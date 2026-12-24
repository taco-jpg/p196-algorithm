import P196.Boundaries.V3Junctions.FiniteReturnBridge.CentralIteration
import P196.Boundaries.V3Junctions.FiniteReturnBridge.FiniteChecks
import P196.Periodic.Rec0.SharpShield.Shield160

/-! The retained J24 target has a complete original MovingWall factorization
at every phase through72, for every bounded junction.  No return is assumed. -/
namespace V3FiniteReturnBridge
open Agent120.Neutral LatticeBand MovingWall P8UniversalPump P8SharpShield V3JunctionClosure

def sourceWord (J : List Nat) : List Nat := template 0 8 (frame J (coreRow 0))

def targetWord (J : List Nat) : List Nat :=
  template 0 8 (frame J (rp (V 0) 38 ++ (C 0 ++ rp (V 0).reverse 38)))

def junction (J : List Nat) (t : Nat) : List Nat :=
  ((wordIter t (sourceWord J)).drop 79).take 234

def expandedJunction (J : List Nat) : List Nat :=
  rp (U 0) 6 ++ (J ++ rp (V 0) 30)

private theorem repeat_bound (W : List Nat) (hW : ∀ v ∈ W, v ≤ 18) (n : Nat) :
    ∀ v ∈ rp W n, v ≤ 18 := by
  induction n with
  | zero => simp
  | succ n ih =>
      intro v hv
      simp only [rp_succ, List.mem_append] at hv
      exact hv.elim (hW v) (ih v)

private theorem frame_bound (A R : List Nat)
    (hA : ∀ v ∈ A, v ≤ 18) (hR : ∀ v ∈ R, v ≤ 18) :
    ∀ v ∈ frame A R, v ≤ 18 := by
  intro v hv
  simp only [frame, List.mem_append, List.mem_reverse] at hv
  exact hv.elim (fun h => h.elim (hA v) (hR v)) (hA v)

theorem source_bound (J : List Nat) (hJ : ∀ v ∈ J, v ≤ 18) :
    ∀ v ∈ sourceWord J, v ≤ 18 := by
  have hR : ∀ v ∈ coreRow 0, v ≤ 18 := by
    intro v hv
    exact of_decide_eq_true (List.all_eq_true.mp (core_rows 0).2.2.2.2.2 v hv)
  have hC := frame_bound J (coreRow 0) hJ hR
  have hU := repeat_bound (tile 0) (tile_bounded 0) 8
  have hcap := cap_bounded 0
  have hA : ∀ v ∈ cap 0 ++ rp (tile 0) 8, v ≤ 18 := by
    intro v hv
    exact (List.mem_append.mp hv).elim (hcap v) (hU v)
  have h := frame_bound (cap 0 ++ rp (tile 0) 8) (frame J (coreRow 0)) hA hC
  simpa only [sourceWord, template, frame, List.reverse_append, reverse_rp,
    List.append_assoc] using h

theorem outer_protected (J : List Nat) (hJ : ∀ v ∈ J, v ≤ 18)
    (t : Nat) (ht : t ≤ 72) :
    ∃ D, (∀ v ∈ D, v ≤ 18) ∧ wordIter t (sourceWord J) = frame (outerRow t) D := by
  have hR : ∀ v ∈ coreRow 0, v ≤ 18 := by
    intro v hv
    exact of_decide_eq_true (List.all_eq_true.mp (core_rows 0).2.2.2.2.2 v hv)
  have hC := frame_bound J (coreRow 0) hJ hR
  have h := protected_frames (frame J (coreRow 0)) hC 8 (by decide) t (by omega)
  simpa only [sourceWord, outerRow, Nat.mod_eq_of_lt (show t < 161 by omega)] using h

theorem orbit_canonical (J : List Nat) (hJ : ∀ v ∈ J, v ≤ 18)
    (t : Nat) (ht : t < 72) :
    digits 10 (val 10 (wordIter t (sourceWord J))) =
      if growth t = 0 then (norm 10 (wordIter t (sourceWord J)) 0).1
      else (norm 10 (wordIter t (sourceWord J)) 0).1 ++ [1] := by
  obtain ⟨D, hD, he⟩ := outer_protected J hJ t (by omega)
  rw [he]
  have hs : PrefixStep (outerRow t) (outerRow (t + 1)) := by
    simpa only [outerRow, Nat.mod_eq_of_lt (show t < 161 by omega),
      Nat.mod_eq_of_lt (show t + 1 < 161 by omega)] using trace_edges ⟨t, by omega⟩
  exact canonical_of_frame (outerRow t) D (growth t) hs.1 hD hs.2.1
    (fun h => (hs.2.2 h).1) (outer_rows ⟨t, by omega⟩).2.2

theorem central_protected (J : List Nat) (hJ : ∀ v ∈ J, v ≤ 18)
    (hJlen : J.length = 24) (t : Nat) (ht : t ≤ 72) :
    ∃ A, A.length = 223 + t ∧ wordIter t (sourceWord J) = frame A (coreRow t) := by
  let A₀ := cap 0 ++ rp (tile 0) 8 ++ J
  have hz : sourceWord J = frame A₀ (coreRow 0) := by
    simp only [sourceWord, template, frame, A₀, List.reverse_append, reverse_rp,
      List.append_assoc]
  have hAlen : A₀.length = 223 := by
    simp only [A₀, List.length_append, length_rp, (phase_bounds 0).1,
      (phase_bounds 0).2.1, hJlen]
  obtain ⟨A, hA, he⟩ := core_frames (sourceWord J) A₀ coreRow growth 72
    (source_bound J hJ) hz
    (fun n hn => (core_rows ⟨n, by omega⟩).1)
    (fun n hn => (core_rows ⟨n, by omega⟩).2.2.2.2.1)
    (fun n hn => core_steps ⟨n, hn⟩)
    (fun n hn => orbit_canonical J hJ n hn) t ht
  exact ⟨A, by omega, he⟩

/-- The actual length clock follows from the protected frames; it is not an
extra assumption imposed on a returning junction. -/
theorem orbit_lengths (J : List Nat) (hJ : ∀ v ∈ J, v ≤ 18)
    (hJlen : J.length = 24) (t : Nat) (ht : t ≤ 72) :
    (wordIter t (sourceWord J)).length = 640 + (t + 1) / 2 := by
  obtain ⟨A, hA, he⟩ := central_protected J hJ hJlen t ht
  have hR : (coreRow t).length = 194 - 2 * t + (t + 1) / 2 :=
    (core_rows ⟨t, by omega⟩).2.1
  rw [he]
  simp only [frame, List.length_append, List.length_reverse]
  omega

theorem slice_frame (p J R : List Nat) :
    ((frame p (frame J R)).drop p.length).take J.length = J := by
  simp only [frame, List.append_assoc, List.drop_left, List.take_left]

theorem mwtm_as_frame (b u j v c : List Nat) (a k : Nat) :
    mwtm b u j v c a k =
      frame (b ++ rp u a) (frame j (rp v k ++ (c ++ rp v.reverse k))) := by
  simp only [mwtm, frame, List.reverse_append, reverse_rp, List.append_assoc]

/-- Every intermediate literal row fits the fixed234-coefficient junction
gauge.  The junction is the exact slice of the actual raw orbit. -/
theorem orbit_frames (J : List Nat) (hJ : ∀ v ∈ J, v ≤ 18)
    (hJlen : J.length = 24) (t : Nat) (ht : t ≤ 72) :
    (junction J t).length = 234 ∧
    (∀ v ∈ junction J t, v ≤ 18) ∧
    wordIter t (sourceWord J) =
      mwtm (B t) (U t) (junction J t) (V t) (C t) 2 (innerCount t) := by
  obtain ⟨A, hAlen, hA⟩ := central_protected J hJ hJlen t ht
  have hc : wordIter t (sourceWord J) =
      frame (A ++ innerBuffer t) (innerCore t) := by
    rw [hA]
    simp only [coreRow, frame, List.reverse_append, List.append_assoc]
  have hbuf : (innerBuffer t).length = 90 - t := (core_rows ⟨t, by omega⟩).2.2.1
  have hlen : (A ++ innerBuffer t).length = 313 := by
    simp only [List.length_append]
    omega
  obtain ⟨D₀, _, ho⟩ := outer_protected J hJ t ht
  obtain ⟨D, hd⟩ := frame_shrink (outerRow t) (outerPrefix t) D₀
    (outer_rows ⟨t, by omega⟩).2.1
  have ho' := ho.trans hd
  have hplen : (outerPrefix t).length = 79 := (outer_rows ⟨t, by omega⟩).1
  obtain ⟨K, _, hKlen, hk⟩ := combine_frames (outerPrefix t) D
    (A ++ innerBuffer t) (innerCore t) (ho'.symm.trans hc) (by omega)
  have hK234 : K.length = 234 := by omega
  have he : wordIter t (sourceWord J) = frame (outerPrefix t) (frame K (innerCore t)) :=
    ho'.trans hk
  have hslice : junction J t = K := by
    unfold junction
    rw [he, ← hplen, ← hK234]
    exact slice_frame (outerPrefix t) K (innerCore t)
  have hb : ∀ v ∈ K, v ≤ 18 :=
    frame_outer_bound K (innerCore t) (frame_inner_bound (outerPrefix t) _
      (by rw [← he]; exact wordIter_bounded _ (source_bound J hJ) t))
  refine ⟨by rw [hslice]; exact hK234, ?_, ?_⟩
  · rw [hslice]
    exact hb
  · rw [hslice, mwtm_as_frame]
    exact he

#print axioms source_bound
#print axioms outer_protected
#print axioms orbit_canonical
#print axioms central_protected
#print axioms orbit_lengths
#print axioms slice_frame
#print axioms mwtm_as_frame
#print axioms orbit_frames
end V3FiniteReturnBridge
