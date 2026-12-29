import ImageRenewal
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal
open Agent107.FoldedTransducer Agent107.FoldedDFA FinitePrefixCertificate Fusion196.Forward
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
def foldedWidth (w : Word) : Nat := 2*w.pairs.length+w.center.toList.length
def foldedCol (w : Word) (i : Nat) : Nat :=
  let j := min i (foldedWidth w-1-i)
  if j < w.pairs.length then w.pairs.getD j 0 else w.center.getD 0
def rank (w : Word) : Nat := value (foldedCol w) (foldedWidth w)
theorem width_fold (L : Nat) (q : Nat → Nat) : foldedWidth (foldPrefix L q) = L := by
  unfold foldedWidth foldPrefix
  simp only [List.length_ofFn]
  unfold inputCenter
  split <;> simp <;> omega
theorem col_fold (L : Nat) (q : Nat → Nat) (hs : ∀ i, i < L → q i = q (L-1-i))
    (i : Nat) (hi : i < L) : foldedCol (foldPrefix L q) i = q i := by
  unfold foldedCol
  rw [width_fold]
  let j := min i (L-1-i)
  change (if j < (foldPrefix L q).pairs.length then (foldPrefix L q).pairs.getD j 0
    else (foldPrefix L q).center.getD 0) = q i
  have hj : j ≤ L/2 := by
    dsimp [j]; omega
  have he : q j = q i := by
    dsimp [j]
    by_cases h : i ≤ L-1-i
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega : L-1-i ≤ i),← hs i hi]
  rw [← he]
  simp only [foldPrefix,List.length_ofFn]
  by_cases h : j < L/2
  · simp [h,List.getD_eq_getElem?_getD]
  · have hj' : j = L/2 := by omega
    have hod : L%2 ≠ 0 := by dsimp [j] at hj'; omega
    simp [h,inputCenter,hod,hj']
theorem rank_fold (L : Nat) (q : Nat → Nat)
    (hs : ∀ i, i < L → q i = q (L-1-i)) :
    rank (foldPrefix L q) = value q L := by
  unfold rank
  rw [width_fold]
  exact value_congr _ _ _ (col_fold L q hs)
theorem rank_link {u v : Word} (h : Link u v) : rank u < rank v := by
  obtain ⟨n,L,W,d,e,hn,hd,he,hu,hv⟩ := real_step h
  rw [← hu,← hv,rank_fold L _ (columnSum_symmetric d L),rank_fold W _ (columnSum_symmetric e W)]
  rw [← step_eq_word_value n d (columnSum d L) L hd (fun _ _ => rfl)]
  rw [← step_eq_word_value (step n) e (columnSum e W) W he (fun _ _ => rfl)]
  have hr : 0 < reverse10 (step n) := by
    rw [← he.2.2.2,reverse10_value e W he.2.1 (Or.inr he.2.2.1)]
    have h : 0 < value e W := by exact value_positive _ _ he.1 he.2.2.1
    have hrev : 0 < reflected e W 0 := by simpa [reflected] using he.2.2.1
    have hW := he.1
    have hlen : W = W-1+1 := by omega
    calc
      0 < reflected e W 0 := hrev
      _ ≤ value (reflected e W) W := by
        have hv := congrArg (value (reflected e W)) hlen
        rw [hv, value_shift]
        omega
  change step n < step n + reverse10 (step n)
  omega
#print axioms width_fold
#print axioms col_fold
#print axioms rank_fold
#print axioms rank_link
end Agent104.DFASafety.NativeCNF.Reverse.Renewal
