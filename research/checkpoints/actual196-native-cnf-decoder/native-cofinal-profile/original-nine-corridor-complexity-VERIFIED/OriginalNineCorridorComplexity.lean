import OriginalNineBackwardCorridor
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

/-- Actual nested neutral-nine corridor with the exact sufficient
    width K^j*(L-1)+1 at each true time j. -/
def ActualNineCorridor (t K L n k : Nat) : Prop :=
    ∃ pos : Nat → Nat, pos n=k ∧
      (∀ j, j≤n → OriginalAllNineWindow (actualWord (t+j)) (pos j)
        (originalNineBackNeed K L j)) ∧
      (∀ j, j<n → pos (j+1)≤pos j ∧
        pos j+originalNineBackNeed K L j≤pos (j+1)+originalNineBackNeed K L (j+1))

/-- Unconditional local structural alternative for a true terminal
    neutral window inside the earliest consumed spatial width.
    Either the full nested all-nine corridor survives every
    predecessor step, OR in the very same spatial span some
    actual preceding source subwindow has >=K adjacent changes.
    No global/actual adjacency bound is imposed. The complexity
    witness is localized to the terminal window, not an unrelated
    distant part of an actual word. -/
theorem actual_nine_corridor_or_local_complexity (t K L n k : Nat)
    (hK : 1≤K) (hL : 3≤L)
    (hwidth : k+originalNineBackNeed K L n≤(actualWord t).pairs.length)
    (h9 : OriginalAllNineWindow (actualWord (t+n)) k (originalNineBackNeed K L n)) :
    ActualNineCorridor t K L n k ∨
    (∃ j p R : Nat, j<n ∧ k≤p ∧ p+R≤k+originalNineBackNeed K L n ∧
      p+R≤(actualWord (t+j)).pairs.length ∧
      K≤originalAdjacentChanges (((actualWord (t+j)).pairs.drop p).take R)) := by
  classical
  induction n generalizing k with
  | zero =>
    left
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
    by_cases hhigh : K≤originalAdjacentChanges (((actualWord (t+n)).pairs.drop k).take big)
    · exact Or.inr ⟨n,k,big,by omega,Nat.le_refl _,Nat.le_refl _,hprev,hhigh⟩
    · have hKcount : (originalBandDecompose (((actualWord (t+n)).pairs.drop k).take big)).length≤K :=
        Nat.le_trans (originalBandDecompose_count_bound _) (by omega)
      have hsmall : 3≤small := Nat.le_trans hL (originalNineBackNeed_ge K L n hK)
      obtain ⟨offset,hoff,hprev9⟩ := original_nine_window_backward_subwindow
        (actual_link (t+n)) k big K small (originalNineBackNeed_margin K L n)
        hsmall hprev h9 hKcount
      have hwidth' : k+offset+small≤(actualWord t).pairs.length := by omega
      rcases ih (k+offset) hwidth' hprev9 with ⟨pos,hpos,hall,hnest⟩|⟨j,p,R,hj,hp,hR,hw,hC⟩
      · left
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
      · exact Or.inr ⟨j,p,R,by omega,by omega,by omega,hw,hC⟩

/-- Nested windows are genuinely contained in the original terminal
    spatial interval, including the oldest actual length-L window. -/
theorem actual_nine_corridor_oldest_contained {t K L n k : Nat}
    (hg : ActualNineCorridor t K L n k) (hL : 0<L) :
    ∃ p, k≤p ∧ p+L≤k+originalNineBackNeed K L n ∧
      OriginalAllNineWindow (actualWord t) p L := by
  obtain ⟨pos,hpos,hall,hnest⟩ := hg
  have H : ∀ j, j≤n → pos j≤pos 0 ∧
      pos 0+originalNineBackNeed K L 0≤pos j+originalNineBackNeed K L j := by
    intro j
    induction j with
    | zero => intro _; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    | succ j ih =>
      intro hj
      obtain ⟨ha,hb⟩ := ih (by omega)
      obtain ⟨hc,hd⟩ := hnest j (by omega)
      exact ⟨Nat.le_trans hc ha,Nat.le_trans hb hd⟩
  obtain ⟨hlo,hhi⟩ := H n (by omega)
  rw [hpos] at hlo hhi
  rw [originalNineBackNeed_zero K L hL] at hhi
  have hf := hall 0 (by omega)
  rw [Nat.add_zero,originalNineBackNeed_zero K L hL] at hf
  exact ⟨pos 0,hlo,hhi,hf⟩

/-- Concrete endpoint version of the alternative. If no length-L
    nine interval existed anywhere inside the old spatial range,
    a later large nine window forces a localized actual source
    interval with at least K adjacent coefficient changes. -/
theorem actual_nine_window_forces_local_complexity (t K L n k : Nat)
    (hK : 1≤K) (hL : 3≤L)
    (hwidth : k+originalNineBackNeed K L n≤(actualWord t).pairs.length)
    (h9 : OriginalAllNineWindow (actualWord (t+n)) k (originalNineBackNeed K L n))
    (hnone : ¬∃ p, k≤p ∧ p+L≤k+originalNineBackNeed K L n ∧
      OriginalAllNineWindow (actualWord t) p L) :
    ∃ j p R : Nat, j<n ∧ k≤p ∧ p+R≤k+originalNineBackNeed K L n ∧
      p+R≤(actualWord (t+j)).pairs.length ∧
      K≤originalAdjacentChanges (((actualWord (t+j)).pairs.drop p).take R) := by
  rcases actual_nine_corridor_or_local_complexity t K L n k hK hL hwidth h9 with h|h
  · exact False.elim (hnone (actual_nine_corridor_oldest_contained h (by omega)))
  · exact h

#print axioms ActualNineCorridor
#print axioms actual_nine_corridor_or_local_complexity
#print axioms actual_nine_corridor_oldest_contained
#print axioms actual_nine_window_forces_local_complexity
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
