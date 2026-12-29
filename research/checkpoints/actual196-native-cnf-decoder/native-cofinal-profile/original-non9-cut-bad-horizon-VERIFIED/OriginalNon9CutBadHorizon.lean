import OriginalNon9CutHorizon
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

/-- Both original bad patterns have explicit contradictory
    coefficient witnesses in this literal prefix. -/
def OriginalProtectivePrefix (p : List Nat) : Prop :=
  (∃ a∈p, 9<a) ∧ (∃ b∈p, b≠0 ∧ b≠11)

theorem originalProtectivePrefix_not_finiteBad {w : Word} {p r : List Nat}
    (hp : w.pairs=p++r) (h : OriginalProtectivePrefix p) : ¬FiniteBad w := by
  have hm : ∀ q∈p, ∃ i : Fin (width w), columns w i.val=q := by
    intro q hq
    have hfull : q∈fullCoefficients w := by
      unfold fullCoefficients
      rw [hp]
      simp [hq]
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hfull
    refine ⟨⟨i,hi⟩,?_⟩
    unfold columns
    rw [List.getD_eq_getElem?_getD,getElem?_pos (fullCoefficients w) i hi,Option.getD_some,he]
  obtain ⟨⟨a,ha,ha9⟩,⟨b,hb,hb0,hb11⟩⟩ := h
  obtain ⟨i,hi⟩ := hm a ha
  obtain ⟨j,hj⟩ := hm b hb
  intro hbad
  rcases hbad with hlow|⟨_,hspecial⟩
  · have hh := hlow i
    omega
  · have hh := hspecial j
    rw [hj] at hh
    exact hh.elim hb0 hb11

/-- The horizon theorem retains the exact decreasing shared depth
    at EVERY intermediate time, not solely the final time. -/
theorem original_shared_prefix_horizon_at (U V : Nat → Word) (k R n : Nat)
    (hU : ∀ j, j<n → Link (U j) (U (j+1)))
    (hV : ∀ j, j<n → Link (V j) (V (j+1)))
    (hwin : ∀ j, j<n → OriginalBarrierWindow (U j) (k+(n-(j+1))*R) R)
    (hs : OriginalSharedPrefix (U 0) (V 0) (k+n*R)) :
    ∀ j, j≤n → OriginalSharedPrefix (U j) (V j) (k+(n-j)*R) := by
  intro j
  induction j with
  | zero =>
    intro _
    simpa using hs
  | succ j ih =>
    intro hj
    have hh := ih (by omega)
    have he : n-j=n-(j+1)+1 := by omega
    rw [he,Nat.add_mul,Nat.one_mul,←Nat.add_assoc] at hh
    exact original_shared_prefix_window_step (hU j (by omega)) (hV j (by omega))
      (k+(n-(j+1))*R) R hh (hwin j (by omega))

/-- Any genuine virtual cut trajectory stays nonbad throughout
    n links if all actual-side R-windows contain a non9 barrier
    and both actual protective witnesses remain in its first k
    coefficients at every time. This is a conditional arbitrary
    horizon, not a finite empirical statement about actual 196. -/
theorem original_actual_cut_nonbad_through (t k R n : Nat) (V : Nat → Word)
    (hV : ∀ j, j<n → Link (V j) (V (j+1)))
    (hwin : ∀ j, j<n →
      OriginalBarrierWindow (actualWord (t+j)) (k+(n-(j+1))*R) R)
    (hs : OriginalSharedPrefix (actualWord t) (V 0) (k+n*R))
    (hprotect : ∀ j, j≤n → OriginalProtectivePrefix ((actualWord (t+j)).pairs.take k)) :
    ∀ j, j≤n → ¬FiniteBad (V j) := by
  intro j hj
  have hh := original_shared_prefix_horizon_at (fun j => actualWord (t+j)) V k R n
    (fun j _ => actual_link (t+j)) hV hwin hs j hj
  obtain ⟨p,r,r',hlen,hu,hv⟩ := originalSharedPrefix_mono hh (Nat.le_add_right _ _)
  have htake : (actualWord (t+j)).pairs.take k=p := by
    rw [hu,List.take_append_of_le_length (by omega)]
    rw [←hlen,List.take_length]
  have hp := hprotect j hj
  rw [htake] at hp
  exact originalProtectivePrefix_not_finiteBad hv hp

/-- Exact all-nine literal window, witnessed at every consumed
    position in a range, with no invented suffix/carry state. -/
def OriginalAllNineWindow (w : Word) (k R : Nat) : Prop :=
  ∀ i : Nat, k≤i → i<k+R → w.pairs.getD i 0=9

theorem original_no_barrier_all_nine (w : Word) (k R : Nat)
    (hlen : k+R≤w.pairs.length) (hn : ¬OriginalBarrierWindow w k R) :
    OriginalAllNineWindow w k R := by
  intro i hik hiR
  have hi : i<w.pairs.length := by omega
  by_cases ha : w.pairs.getD i 0=9
  · exact ha
  · exfalso
    apply hn
    let a := w.pairs[i]
    have ha' : a≠9 := by
      intro he
      apply ha
      rw [List.getD_eq_getElem?_getD,getElem?_pos w.pairs i hi,Option.getD_some]
      exact he
    refine ⟨w.pairs.take i,w.pairs.drop (i+1),a,?_,?_,?_,ha'⟩
    · have hword := (List.take_append_drop (i+1) w.pairs).symm
      rw [List.take_succ_eq_append_getElem hi] at hword
      simpa only [List.append_assoc,List.cons_append,List.nil_append,a] using hword
    · rw [List.length_take_of_le (by omega)]; exact hik
    · rw [List.length_take_of_le (by omega)]; omega

/-- Necessary parameter-uniform cut-failure alternative:
    every genuine short bad hit on a sufficiently long common
    prefix forces either a missing actual protection witness in
    the first k coefficients, OR an entire actual R-long neutral
    nine window at a precisely specified depth/time. It gives
    a concrete way to seek a physical obstruction, without
    asserting such gaps/windows do or do not occur cofinally. -/
theorem original_actual_bad_cut_gap_or_nines (t k R n : Nat) (V : Nat → Word)
    (hV : ∀ j, j<n → Link (V j) (V (j+1)))
    (hs : OriginalSharedPrefix (actualWord t) (V 0) (k+n*R))
    (hbad : ∃ j, j≤n ∧ FiniteBad (V j)) :
    (∃ j, j≤n ∧ ¬OriginalProtectivePrefix ((actualWord (t+j)).pairs.take k)) ∨
    (∃ j, j<n ∧
      OriginalAllNineWindow (actualWord (t+j)) (k+(n-(j+1))*R) R) := by
  classical
  by_cases hp : ∀ j, j≤n → OriginalProtectivePrefix ((actualWord (t+j)).pairs.take k)
  · right
    have hnot : ∃ j, j<n ∧
      ¬OriginalBarrierWindow (actualWord (t+j)) (k+(n-(j+1))*R) R := by
      apply Classical.byContradiction
      intro hn
      have hwin : ∀ j, j<n →
        OriginalBarrierWindow (actualWord (t+j)) (k+(n-(j+1))*R) R := by
        intro j hj
        apply Classical.byContradiction
        intro hno
        exact hn ⟨j,hj,hno⟩
      obtain ⟨j,hj,hbadj⟩ := hbad
      exact original_actual_cut_nonbad_through t k R n V hV hwin hs hp j hj hbadj
    obtain ⟨j,hj,hn⟩ := hnot
    have hlen : k+n*R≤(actualWord t).pairs.length := by
      obtain ⟨p,r,r',hl,hu,hv⟩ := hs
      rw [hu,List.length_append,hl]
      omega
    have hw := Nat.le_trans hlen (actual_pairs_width_mono t (t+j) (by omega))
    have hmul : (n-(j+1)+1)*R≤n*R := Nat.mul_le_mul_right R (by omega)
    rw [Nat.add_mul,Nat.one_mul] at hmul
    exact ⟨j,hj,original_no_barrier_all_nine _ _ _ (by omega) hn⟩
  · left
    apply Classical.byContradiction
    intro hn
    apply hp
    intro j hj
    apply Classical.byContradiction
    intro hno
    exact hn ⟨j,hj,hno⟩

#print axioms OriginalProtectivePrefix
#print axioms originalProtectivePrefix_not_finiteBad
#print axioms original_shared_prefix_horizon_at
#print axioms original_actual_cut_nonbad_through
#print axioms OriginalAllNineWindow
#print axioms original_no_barrier_all_nine
#print axioms original_actual_bad_cut_gap_or_nines
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
