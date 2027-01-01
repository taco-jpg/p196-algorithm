import P196.OriginalMotifPrefixCycle
import P196.OriginalMotifCycleBudget

/-! Exact spatial periodicity obstruction for the original finite motif
interface, with uniform margins at EVERY future original clock.
No modified checker, finite diagnostic, or arbitrary-late entry theorem.
Uses only the accepted actual iterPairs transport and motif-length budget. -/
namespace P196.OriginalMotifSpatialPeriod
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifPrefixCycle
open P196.OriginalMotifCycleBudget
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem power_append_last (B : List Nat) (n : Nat) :
    motifPower B (n+1) = motifPower B n ++ B := by
  induction n with
  | zero => simp [motifPower]
  | succ n ih =>
    change B ++ motifPower B (n+1) =
      (B ++ motifPower B n) ++ B
    rw [ih, List.append_assoc]

private theorem getD_left (xs ys : List Nat) (j : Nat)
    (h : j < xs.length) :
    (xs ++ ys).getD j 0 = xs.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_shift (xs ys : List Nat) (j : Nat) :
    (xs ++ ys).getD (xs.length+j) 0 = ys.getD j 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (x :: (xs ++ ys)).getD ((xs.length+1)+j) 0 = ys.getD j 0
    rw [show (xs.length+1)+j = (xs.length+j)+1 by omega]
    exact ih

/-- In the original stored motif, moving by one complete copy changes
no coefficient strictly inside the repeated region. -/
theorem power_stride (B : List Nat) (n j : Nat)
    (h : j+B.length < (motifPower B n).length) :
    (motifPower B n).getD (j+B.length) 0 =
      (motifPower B n).getD j 0 := by
  cases n with
  | zero => simp [motifPower] at h
  | succ n =>
    have hj : j < (motifPower B n).length := by
      rw [power_append_last, List.length_append] at h
      omega
    calc
      (motifPower B (n+1)).getD (j+B.length) 0 =
          (motifPower B n).getD j 0 := by
            change (B ++ motifPower B n).getD (j+B.length) 0 = _
            rw [Nat.add_comm j B.length]
            exact getD_shift B _ j
      _ = (motifPower B (n+1)).getD j 0 := by
            rw [power_append_last]
            exact (getD_left _ _ j hj).symm

theorem frame_stride (f : Frame) (k j : Nat)
    (hl : f.left.length ≤ j)
    (hr : j+f.motif.length <
      (f.left ++ motifPower f.motif (k+1)).length) :
    (f.word k).pairs.getD (j+f.motif.length) 0 =
      (f.word k).pairs.getD j 0 := by
  let u := j-f.left.length
  have hj : j = f.left.length+u := by dsimp [u]; omega
  have hu : u+f.motif.length < (motifPower f.motif (k+1)).length := by
    rw [List.length_append, hj] at hr
    omega
  have hjlt : j < (f.left ++ motifPower f.motif (k+1)).length := by omega
  change (((f.left ++ motifPower f.motif (k+1)) ++ f.right).getD
    (j+f.motif.length) 0) =
    (((f.left ++ motifPower f.motif (k+1)) ++ f.right).getD j 0)
  rw [getD_left _ _ _ hr, getD_left _ _ _ hjlt, hj,
    Nat.add_assoc, getD_shift, getD_shift]
  exact power_stride f.motif (k+1) u hu

private theorem fold_getD (q : Nat → Nat) (L j : Nat)
    (hj : j < L/2) :
    (foldPrefix L q).pairs.getD j 0 = q j := by
  simp only [foldPrefix, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dif_pos hj, Option.getD_some]

private theorem itinerary_motif_length {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k t : Nat) :
    (C.frame (certificateState C i k t).1).motif.length =
      (C.frame i).motif.length := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (C.frame (C.next (certificateState C i k t).1)).motif.length = _
    exact (edge_motif_length (C.edge (certificateState C i k t).1)).trans ih

/-- Bounded finite margins are explicit and do not include the true center.
The stride is the literal starting motif length, fixed at all clocks. -/
theorem actual_uniform_spatial_period {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k : Nat) (q : Nat → Nat) (L A B : Nat)
    (ha : Admissible L q)
    (hentry : foldPrefix L q = (C.frame i).word k)
    (hcaps : ∀ v : Fin p, (C.frame v).left.length ≤ A ∧
      (C.frame v).right.length ≤ B) :
    ∀ t j, A ≤ j →
      j+(C.frame i).motif.length+B < (iterPairs q L t).1/2 →
      (iterPairs q L t).2 (j+(C.frame i).motif.length) =
      (iterPairs q L t).2 j := by
  intro t j hleft hright
  let s := certificateState C i k t
  let f := C.frame s.1
  have hf : foldPrefix (iterPairs q L t).1 (iterPairs q L t).2 =
      f.word s.2 := certificate_iterPairs_frame C i k q L ha hentry t
  have hm : f.motif.length = (C.frame i).motif.length :=
    itinerary_motif_length C i k t
  have hlen : (iterPairs q L t).1/2 =
      (f.left ++ motifPower f.motif (s.2+1)).length+f.right.length := by
    have h := congrArg (fun w : Word => w.pairs.length) hf
    simpa only [foldPrefix, List.length_ofFn, Frame.word, List.length_append] using h
  have hl : f.left.length ≤ j := Nat.le_trans (hcaps s.1).1 hleft
  have hr : j+f.motif.length <
      (f.left ++ motifPower f.motif (s.2+1)).length := by
    have hb : f.right.length ≤ B := (hcaps s.1).2
    omega
  have hj : j < (iterPairs q L t).1/2 := by omega
  have hjm : j+(C.frame i).motif.length < (iterPairs q L t).1/2 := by omega
  calc
    (iterPairs q L t).2 (j+(C.frame i).motif.length) =
      (foldPrefix (iterPairs q L t).1 (iterPairs q L t).2).pairs.getD
        (j+(C.frame i).motif.length) 0 := (fold_getD _ _ _ hjm).symm
    _ = (f.word s.2).pairs.getD (j+f.motif.length) 0 := by rw [hf, hm]
    _ = (f.word s.2).pairs.getD j 0 := frame_stride f s.2 j hl hr
    _ = (foldPrefix (iterPairs q L t).1 (iterPairs q L t).2).pairs.getD j 0 :=
      congrArg (fun w : Word => w.pairs.getD j 0) hf.symm
    _ = (iterPairs q L t).2 j := fold_getD _ _ _ hj

private def capSum (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => capSum g n+g n

private theorem capSum_bound (g : Nat → Nat) (n j : Nat)
    (hj : j < n) : g j ≤ capSum g n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [capSum]
    by_cases h : j < n
    · have h' := ih h
      omega
    · have h' : j = n := by omega
      subst j
      omega

/-- Finite certificate supplies actual uniform margins without a bound
on its size, motif rank, exponent, or terminal growth calendar. -/
theorem actual_eventual_spatial_period {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k : Nat) (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hentry : foldPrefix L q = (C.frame i).word k)
    (hnonempty : (C.frame i).motif ≠ []) :
    ∃ m A B : Nat, 0 < m ∧ ∀ t j, A ≤ j →
      j+m+B < (iterPairs q L t).1/2 →
      (iterPairs q L t).2 (j+m) = (iterPairs q L t).2 j := by
  let g : Nat → Nat := fun j =>
    if h : j < p then
      (C.frame ⟨j,h⟩).left.length+(C.frame ⟨j,h⟩).right.length
    else 0
  let M := capSum g p
  have hc : ∀ v : Fin p, (C.frame v).left.length ≤ M ∧
      (C.frame v).right.length ≤ M := by
    intro v
    have h := capSum_bound g p v.val v.isLt
    have h' : (C.frame v).left.length+(C.frame v).right.length ≤ M := by
      simpa only [g, dif_pos v.isLt, M] using h
    omega
  exact ⟨(C.frame i).motif.length,M,M,
    List.length_pos_iff.mpr hnonempty,
    actual_uniform_spatial_period C i k q L M M ha hentry hc⟩

/-- A single original row trajectory with interior stride disagreements
for every positive stride and every pair of finite margins admits no
nonempty finite motif attachment at its supplied initial row. The
disagreement premise is NOT established for literal196. -/
theorem no_motif_of_interior_disagreements (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hdis : ∀ m A B : Nat, 0 < m → ∃ t j, A ≤ j ∧
      j+m+B < (iterPairs q L t).1/2 ∧
      (iterPairs q L t).2 (j+m) ≠ (iterPairs q L t).2 j)
    {p : Nat} (C : MotifDynamics p) (i : Fin p) (k : Nat)
    (hnonempty : (C.frame i).motif ≠ []) :
    foldPrefix L q ≠ (C.frame i).word k := by
  intro he
  obtain ⟨m,A,B,hm,hperiod⟩ :=
    actual_eventual_spatial_period C i k q L ha he hnonempty
  obtain ⟨t,j,hj,hr,hd⟩ := hdis m A B hm
  exact hd (hperiod t j hj hr)

#print axioms power_stride
#print axioms frame_stride
#print axioms actual_uniform_spatial_period
#print axioms actual_eventual_spatial_period
#print axioms no_motif_of_interior_disagreements

/-- One full period of a constant block forces the entire connected
periodic interval to be constant, in both directions. -/
theorem interval_period_constant (q : Nat → Nat) (a b m x c : Nat)
    (hm : 0 < m) (hax : a ≤ x) (hxb : x+m ≤ b)
    (hp : ∀ j, a ≤ j → j+m < b → q (j+m) = q j)
    (hblock : ∀ j, x ≤ j → j < x+m → q j = c) :
    ∀ y, a ≤ y → y < b → q y = c := by
  have forward : ∀ y, x ≤ y → y < b → q y = c := by
    intro y
    induction y using Nat.strongRecOn with
    | ind y ih =>
      intro hxy hyb
      by_cases hs : y < x+m
      · exact hblock y hxy hs
      · have he : y-m+m = y := by omega
        have hz : q (y-m) = c :=
          ih (y-m) (by omega) (by omega) (by omega)
        have h := hp (y-m) (by omega) (by omega)
        rw [he] at h
        exact h.trans hz
  have backward : ∀ d, d ≤ x-a → q (x-d) = c := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro hd
      by_cases hz : d = 0
      · subst d
        simpa only [Nat.sub_zero] using hblock x (by omega) (by omega)
      · have h := hp (x-d) (by omega) (by omega)
        by_cases hs : d ≤ m
        · exact h.symm.trans (hblock (x-d+m) (by omega) (by omega))
        · have he : x-(d-m) = x-d+m := by omega
          have hc := ih (d-m) (by omega) (by omega)
          rw [he] at hc
          exact h.symm.trans hc
  intro y hay hyb
  by_cases hxy : x ≤ y
  · exact forward y hxy hyb
  · have h := backward (x-y) (by omega)
    rwa [show x-(x-y) = y by omega] at h

/-- A full-length homogeneous block and ANY different interior coefficient
in the same row force an actual stride disagreement; no bounded location
or distance between them is required. -/
theorem deep_block_outlier_forces_stride_disagreement
    (q : Nat → Nat) (N m A B x y c : Nat)
    (hm : 0 < m) (hx : A ≤ x) (hroom : x+m+B ≤ N)
    (hy : A ≤ y) (hyroom : y+B < N)
    (hblock : ∀ z, x ≤ z → z < x+m → q z = c)
    (hout : q y ≠ c) :
    ∃ j, A ≤ j ∧ j+m+B < N ∧ q (j+m) ≠ q j := by
  apply Classical.byContradiction
  intro hn
  have hp : ∀ j, A ≤ j → j+m < N-B → q (j+m) = q j := by
    intro j hj hr
    apply Classical.byContradiction
    intro hne
    exact hn ⟨j,hj,by omega,hne⟩
  exact hout (interval_period_constant q A (N-B) m x c hm hx
    (by omega) hp hblock y hy (by omega))

/-- Restarting the actual original folded iteration at any row preserves
the full state (including width and its entire coefficient function). -/
theorem iterPairs_restart (q : Nat → Nat) (L u t : Nat) :
    iterPairs (iterPairs q L u).2 (iterPairs q L u).1 t =
      iterPairs q L (u+t) := by
  induction t with
  | zero => simp only [iterPairs, Nat.add_zero]
  | succ t ih => simp only [iterPairs, Nat.add_succ, ih]

/-- Cofinal same-row homogeneous blocks of arbitrary length, separated
from both ends, with just ONE unequal interior coefficient, suffice
to exclude every late original nonempty finite motif attachment.
This is a conditional actual-trajectory criterion; the cofinal block
and outlier premise is not established for literal196. -/
theorem no_late_motif_of_cofinal_blocks
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hbad : ∀ T m A B : Nat, 0 < m →
      ∃ t x y c : Nat, T ≤ t ∧ A ≤ x ∧
        x+m+B ≤ (iterPairs q L t).1/2 ∧
        A ≤ y ∧ y+B < (iterPairs q L t).1/2 ∧
        (∀ z, x ≤ z → z < x+m → (iterPairs q L t).2 z = c) ∧
        (iterPairs q L t).2 y ≠ c)
    (u : Nat) {p : Nat} (C : MotifDynamics p) (i : Fin p) (k : Nat)
    (hnonempty : (C.frame i).motif ≠ []) :
    foldPrefix (iterPairs q L u).1 (iterPairs q L u).2 ≠
      (C.frame i).word k := by
  intro he
  obtain ⟨m,A,B,hm,hp⟩ := actual_eventual_spatial_period C i k
    (iterPairs q L u).2 (iterPairs q L u).1
    (CarryHistory.iterPairs_admissible q L u ha) he hnonempty
  obtain ⟨t,x,y,c,htu,hx,hr,hy,hyr,hblock,hout⟩ :=
    hbad u m A B hm
  obtain ⟨j,hj,hjr,hneq⟩ := deep_block_outlier_forces_stride_disagreement
    (iterPairs q L t).2 ((iterPairs q L t).1/2) m A B x y c
    hm hx hr hy hyr hblock hout
  have hrow :
      iterPairs (iterPairs q L u).2 (iterPairs q L u).1 (t-u) =
        iterPairs q L t := by
    rw [iterPairs_restart, show u+(t-u) = t by omega]
  have h := hp (t-u) j hj
  rw [hrow] at h
  exact hneq (h hjr)

#print axioms interval_period_constant
#print axioms deep_block_outlier_forces_stride_disagreement
#print axioms iterPairs_restart
#print axioms no_late_motif_of_cofinal_blocks

end P196.OriginalMotifSpatialPeriod
