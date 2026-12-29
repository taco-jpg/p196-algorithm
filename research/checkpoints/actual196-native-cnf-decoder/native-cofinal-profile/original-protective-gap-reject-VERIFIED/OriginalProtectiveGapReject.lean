import OriginalNon9CutBadHorizon
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

/-- Original symmetric columns of an absent-center literal prefix.
    No new admissibility or original DFA definitions. -/
def originalEvenPrefixColumns (p : List Nat) : Nat → Nat :=
  symmetrize (2*p.length) (fun i => p.getD i 0)

theorem originalEvenPrefixColumns_mem (p : List Nat) (i : Nat) (hi : i<2*p.length) :
    originalEvenPrefixColumns p i∈p := by
  unfold originalEvenPrefixColumns
  rw [symmetrize_eq_min]
  let j := min i (2*p.length-1-i)
  have hj : j<p.length := by dsimp [j]; omega
  change p.getD j 0∈p
  rw [List.getD_eq_getElem?_getD,getElem?_pos p j hj,Option.getD_some]
  exact List.getElem_mem _

theorem originalEvenPrefixColumns_zero (p : List Nat) (h : 0<p.length) :
    originalEvenPrefixColumns p 0=p.getD 0 0 := by
  unfold originalEvenPrefixColumns
  exact symmetrize_pair _ _ _ (by omega)

theorem originalEvenPrefix_admissible (p : List Nat) (h : 0<p.length)
    (hpos : 0<p.getD 0 0) (hbound : ∀ a∈p,a≤18) :
    Admissible (2*p.length) (originalEvenPrefixColumns p) := by
  refine ⟨by omega,?_,?_,?_,?_⟩
  · rwa [originalEvenPrefixColumns_zero p h]
  · exact fun i hi => hbound _ (originalEvenPrefixColumns_mem p i hi)
  · exact fun i hi => symmetrize_symmetric _ _ i hi
  · intro i hi he
    omega

theorem originalEvenPrefix_fold (p : List Nat) :
    foldPrefix (2*p.length) (originalEvenPrefixColumns p)=⟨p,none⟩ := by
  unfold originalEvenPrefixColumns
  rw [foldPrefix_symmetrize]
  unfold foldPrefix inputCenter
  simp only [show 2*p.length/2=p.length by omega,show (2*p.length)%2=0 by omega,if_true]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    rw [List.getElem_ofFn,List.getD_eq_getElem?_getD,getElem?_pos p i hi',Option.getD_some]

/-- The complementary protective-gap condition is not merely
    absence of our proof. It exactly supplies one of the two
    ORIGINAL forbidden patterns for the admissible even cut. -/
theorem originalEvenPrefix_gap_bad (p : List Nat) (h : 0<p.length)
    (hpos : 0<p.getD 0 0) (hg : ¬OriginalProtectivePrefix p) :
    BadWord (2*p.length) (originalEvenPrefixColumns p) := by
  classical
  by_cases hlow : ∀ a∈p,a≤9
  · exact Or.inl (fun i hi => hlow _ (originalEvenPrefixColumns_mem p i hi))
  · have hh : ∃ a∈p,9<a := by
      apply Classical.byContradiction
      intro hn
      apply hlow
      intro a ha
      by_cases h : 9<a
      · exact False.elim (hn ⟨a,ha,h⟩)
      · omega
    have hspecial : ∀ b∈p,b=0∨b=11 := by
      intro b hb
      by_cases h0 : b=0
      · exact Or.inl h0
      · by_cases h11 : b=11
        · exact Or.inr h11
        · exact False.elim (hg ⟨hh,b,hb,h0,h11⟩)
    have hzero := hspecial _ (originalEvenPrefixColumns_mem p 0 (by omega))
    have hz : originalEvenPrefixColumns p 0=11 := by
      rw [originalEvenPrefixColumns_zero p h] at hzero ⊢
      omega
    exact Or.inr ⟨hz,fun i hi => hspecial _ (originalEvenPrefixColumns_mem p i hi)⟩

theorem original_protective_gap_rejected (M : DFA J) (hsafe : Safe M)
    (p : List Nat) (h : 0<p.length)
    (hpos : 0<p.getD 0 0) (hbound : ∀ a∈p,a≤18)
    (hg : ¬OriginalProtectivePrefix p) : ¬M.accepts ⟨p,none⟩ := by
  intro ha
  have hf := originalEvenPrefix_fold p
  rw [←hf] at ha
  exact hsafe _ _ (originalEvenPrefix_admissible p h hpos hbound) ha
    (originalEvenPrefix_gap_bad p h hpos hg)

/-- Any missing protective witness in the first k true actual
    coefficients yields an IMMEDIATELY rejected original even
    truncation, regardless of the actual center, if k>0.
    The virtual even cut is proved original Admissible above. -/
theorem original_actual_protective_gap_rejected (M : DFA J) (hsafe : Safe M)
    (t k : Nat) (hk : 0<k) (hlen : k≤(actualWord t).pairs.length)
    (hg : ¬OriginalProtectivePrefix ((actualWord t).pairs.take k)) :
    ¬M.accepts ⟨(actualWord t).pairs.take k,none⟩ := by
  have hp : 0<((actualWord t).pairs.take k).length := by
    rw [List.length_take_of_le hlen]
    exact hk
  have hpos : 0<((actualWord t).pairs.take k).getD 0 0 := by
    obtain ⟨a,as,ha,hapos⟩ := fold_head_positive _ _ (actual_admissible t)
      (show 0<(actualWord t).pairs.length from by omega)
    change (actualWord t).pairs=a::as at ha
    rw [ha]
    cases k with
    | zero => omega
    | succ k => simpa using hapos
  have ht := fold_pairs_lt _ _ (actual_admissible t)
  change ∀ a∈(actualWord t).pairs,a<19 at ht
  have hbound : ∀ a∈(actualWord t).pairs.take k,a≤18 :=
    fun a ha => Nat.le_of_lt_succ (ht a (List.mem_of_mem_take ha))
  exact original_protective_gap_rejected M hsafe _ hp hpos hbound hg

/-- Strengthened bad-cut alternative: either an actual positive
    truncation of prescribed width k is independently rejected
    by every original Safe M, OR a literal long-nine window exists
    on the actual orbit at a specified shrinking depth/time. -/
theorem original_bad_cut_reject_or_nines (M : DFA J) (hsafe : Safe M)
    (t k R n : Nat) (hk : 0<k) (V : Nat → Word)
    (hV : ∀ j, j<n → Link (V j) (V (j+1)))
    (hs : OriginalSharedPrefix (actualWord t) (V 0) (k+n*R))
    (hbad : ∃ j, j≤n ∧ FiniteBad (V j)) :
    (∃ j, j≤n ∧ ¬M.accepts ⟨(actualWord (t+j)).pairs.take k,none⟩) ∨
    (∃ j, j<n ∧
      OriginalAllNineWindow (actualWord (t+j)) (k+(n-(j+1))*R) R) := by
  rcases original_actual_bad_cut_gap_or_nines t k R n V hV hs hbad with
    ⟨j,hj,hg⟩|h
  · left
    have hlen : k≤(actualWord t).pairs.length := by
      obtain ⟨p,r,r',hl,hu,hv⟩ := hs
      rw [hu,List.length_append,hl]; omega
    have hwidth := Nat.le_trans hlen (actual_pairs_width_mono t (t+j) (by omega))
    exact ⟨j,hj,original_actual_protective_gap_rejected M hsafe (t+j) k hk hwidth hg⟩
  · exact Or.inr h

#print axioms originalEvenPrefixColumns
#print axioms originalEvenPrefixColumns_mem
#print axioms originalEvenPrefixColumns_zero
#print axioms originalEvenPrefix_admissible
#print axioms originalEvenPrefix_fold
#print axioms originalEvenPrefix_gap_bad
#print axioms original_protective_gap_rejected
#print axioms original_actual_protective_gap_rejected
#print axioms original_bad_cut_reject_or_nines
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
