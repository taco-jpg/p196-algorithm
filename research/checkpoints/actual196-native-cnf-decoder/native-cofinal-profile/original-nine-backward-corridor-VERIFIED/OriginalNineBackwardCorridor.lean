import OriginalNineWindowErosion
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

/-- Sufficient neutral window width to carry a literal length-L
    nine subwindow through n backward actual links, under a
    K-band bound. Each step uses a strict pigeonhole margin,
    avoiding division or a nonuniform rounding choice. -/
def originalNineBackNeed (K L n : Nat) : Nat :=
  K^n*(L-1)+1

theorem originalNineBackNeed_zero (K L : Nat) (hL : 0<L) :
    originalNineBackNeed K L 0=L := by
  simp [originalNineBackNeed]
  omega

theorem originalNineBackNeed_succ (K L n : Nat) :
    originalNineBackNeed K L (n+1)=K*(originalNineBackNeed K L n-1)+1 := by
  simp only [originalNineBackNeed,Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm (K^n) K,Nat.mul_assoc]

theorem originalNineBackNeed_ge (K L n : Nat) (hK : 1≤K) :
    L≤originalNineBackNeed K L n := by
  induction n with
  | zero => simp [originalNineBackNeed]; omega
  | succ n ih =>
    have hm := Nat.mul_le_mul_right (originalNineBackNeed K L n-1) hK
    rw [Nat.one_mul] at hm
    have hp : 1≤originalNineBackNeed K L n := by unfold originalNineBackNeed; omega
    rw [originalNineBackNeed_succ]
    omega

theorem originalNineBackNeed_margin (K L n : Nat) :
    K*(originalNineBackNeed K L n-1)<originalNineBackNeed K L (n+1) := by
  rw [originalNineBackNeed_succ]
  omega

/-- True arbitrary-depth backward nine corridor. At EACH earlier
    true actual time a nested literal all-nine interval survives,
    with prescribed width sequence. The sufficient band-count
    bound is an explicit premise on actual consumed windows; it
    is not inferred from finite computation. The initial common
    width excludes all original terminal-extra ambiguity at all
    chosen times. -/
theorem actual_nine_backward_corridor (t K L n k : Nat)
    (hK : 1≤K) (hL : 3≤L)
    (hwidth : k+originalNineBackNeed K L n≤(actualWord t).pairs.length)
    (hbands : ∀ j, j<n → ∀ p R : Nat,
      p+R≤(actualWord (t+j)).pairs.length →
      (originalBandDecompose (((actualWord (t+j)).pairs.drop p).take R)).length≤K)
    (h9 : OriginalAllNineWindow (actualWord (t+n)) k (originalNineBackNeed K L n)) :
    ∃ pos : Nat → Nat, pos n=k ∧
      (∀ j, j≤n → OriginalAllNineWindow (actualWord (t+j)) (pos j)
        (originalNineBackNeed K L j)) ∧
      (∀ j, j<n → pos (j+1)≤pos j ∧
        pos j+originalNineBackNeed K L j≤pos (j+1)+originalNineBackNeed K L (j+1)) := by
  classical
  induction n generalizing k with
  | zero =>
    refine ⟨fun _ => k,rfl,?_,?_⟩
    · intro j hj
      have he : j=0 := by omega
      subst j
      exact h9
    · intro j hj
      omega
  | succ n ih =>
    let big := originalNineBackNeed K L (n+1)
    let small := originalNineBackNeed K L n
    have hprev : k+big≤(actualWord (t+n)).pairs.length :=
      Nat.le_trans hwidth (actual_pairs_width_mono t (t+n) (by omega))
    have hb := hbands n (by omega) k big hprev
    have hsmall : 3≤small := Nat.le_trans hL (originalNineBackNeed_ge K L n hK)
    obtain ⟨offset,hoff,hprev9⟩ := original_nine_window_backward_subwindow
      (actual_link (t+n)) k big K small (originalNineBackNeed_margin K L n)
      hsmall hprev h9 hb
    have hwidth' : k+offset+small≤(actualWord t).pairs.length := by omega
    obtain ⟨pos,hpos,hall,hnest⟩ := ih (k+offset) hwidth'
      (fun j hj p R hw => hbands j (by omega) p R hw) hprev9
    let pos' : Nat → Nat := fun j => if j=n+1 then k else pos j
    refine ⟨pos',by simp [pos'],?_,?_⟩
    · intro j hj
      by_cases he : j=n+1
      · subst j
        simpa [pos'] using h9
      · have hj' : j≤n := by omega
        simpa [pos',he] using hall j hj'
    · intro j hj
      by_cases he : j=n
      · subst j
        have hne : n≠n+1 := by omega
        simp only [pos',if_pos rfl,if_neg hne,hpos]
        exact ⟨Nat.le_add_right _ _,by omega⟩
      · have hj' : j<n := by omega
        have hne : j≠n+1 := by omega
        have hne' : j+1≠n+1 := by omega
        simpa [pos',hne,hne'] using hnest j hj'

/-- Equivalent actual adjacency-bound consumer. This is expressly
    a conditional arbitrary-time theorem: no uniform actual
    adjacency count or cofinal neutral band is assumed proved. -/
theorem actual_nine_backward_corridor_adjacent (t C L n k : Nat)
    (hL : 3≤L)
    (hwidth : k+originalNineBackNeed (C+1) L n≤(actualWord t).pairs.length)
    (hchanges : ∀ j, j<n → ∀ p R : Nat,
      p+R≤(actualWord (t+j)).pairs.length →
      originalAdjacentChanges (((actualWord (t+j)).pairs.drop p).take R)≤C)
    (h9 : OriginalAllNineWindow (actualWord (t+n)) k (originalNineBackNeed (C+1) L n)) :
    ∃ pos : Nat → Nat, pos n=k ∧
      (∀ j, j≤n → OriginalAllNineWindow (actualWord (t+j)) (pos j)
        (originalNineBackNeed (C+1) L j)) ∧
      (∀ j, j<n → pos (j+1)≤pos j ∧
        pos j+originalNineBackNeed (C+1) L j≤pos (j+1)+originalNineBackNeed (C+1) L (j+1)) := by
  apply actual_nine_backward_corridor t (C+1) L n k (by omega) hL hwidth ?_ h9
  intro j hj p R hw
  exact Nat.le_trans (originalBandDecompose_count_bound _) (Nat.add_le_add_right (hchanges j hj p R hw) 1)

#print axioms originalNineBackNeed
#print axioms originalNineBackNeed_zero
#print axioms originalNineBackNeed_succ
#print axioms originalNineBackNeed_ge
#print axioms originalNineBackNeed_margin
#print axioms actual_nine_backward_corridor
#print axioms actual_nine_backward_corridor_adjacent
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
