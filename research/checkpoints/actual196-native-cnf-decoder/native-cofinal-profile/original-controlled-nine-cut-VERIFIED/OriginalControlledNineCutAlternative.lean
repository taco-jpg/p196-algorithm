import OriginalGrowthNineWindow
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

/-- Exact actual predecessor-window control, keeping the genuine
    predecessor Walk and mode, rather than selecting an independent
    abstract boundary state. -/
def OriginalNineSourceControlled (u v : Word) (k R : Nat) : Prop :=
    (Walk (initial 0) u v ∧ ∃ s : State,
      flatNineNonNeutral ((u.pairs.drop k).take R)=
        flatNineCycleFrom (flatNinePhase s) (flatNineNonNeutral ((u.pairs.drop k).take R)).length ∧
      -2≤(((u.pairs.drop k).take R).count 14 : Int)-(((u.pairs.drop k).take R).count 4 : Int) ∧
      (((u.pairs.drop k).take R).count 14 : Int)-(((u.pairs.drop k).take R).count 4 : Int)≤2) ∨
    (Walk (initial 1) u v ∧ GrowthNineNeighbors ((u.pairs.drop k).take R))

/-- Control the exact shrinking-cut R-nine alternative in the original
    bad-hit theorem. One extra shared literal pair initially guarantees
    all of the discovered nine window comes from consumed pairs of the
    genuine preceding actual word, including when the bad window is at
    time zero of this local horizon. Thus either a prescribed-size
    actual admissible truncation must be rejected, or its alternate
    neutral-window mechanism has an explicitly restricted literal
    source segment in the real previous actual word. No assertion
    either mechanism actually occurs cofinally. -/
theorem original_bad_cut_reject_or_controlled_nines (M : DFA J) (hsafe : Safe M)
    (t k R n : Nat) (ht : 0<t) (hk : 0<k) (V : Nat → Word)
    (hV : ∀ j, j<n → Link (V j) (V (j+1)))
    (hs : OriginalSharedPrefix (actualWord t) (V 0) (k+n*R+1))
    (hbad : ∃ j, j≤n ∧ FiniteBad (V j)) :
    (∃ j, j≤n ∧ ¬M.accepts ⟨(actualWord (t+j)).pairs.take k,none⟩) ∨
    (∃ j, j<n ∧
      OriginalAllNineWindow (actualWord (t+j)) (k+(n-(j+1))*R) R ∧
      OriginalNineSourceControlled (actualWord (t+j-1)) (actualWord (t+j))
        (k+(n-(j+1))*R) R) := by
  have hs0 := originalSharedPrefix_mono hs (Nat.le_succ _)
  rcases original_bad_cut_reject_or_nines M hsafe t k R n hk V hV hs0 hbad with h|⟨j,hj,h9⟩
  · exact Or.inl h
  · right
    have hlen : k+n*R+1≤(actualWord t).pairs.length := by
      obtain ⟨p,r,r',hlen,hu,hv⟩ := hs
      rw [hu,List.length_append,hlen]
      omega
    have hup := gc28_actual_pair_width_upper (t-1) 1
    rw [show t-1+1=t by omega] at hup
    have hprec : k+n*R≤(actualWord (t-1)).pairs.length := by omega
    have hprev : k+n*R≤(actualWord (t+j-1)).pairs.length :=
      Nat.le_trans hprec (actual_pairs_width_mono _ _ (by omega))
    have hmul : (n-(j+1)+1)*R≤n*R := Nat.mul_le_mul_right R (by omega)
    rw [Nat.add_mul,Nat.one_mul] at hmul
    have hwidth : k+(n-(j+1))*R+R≤(actualWord (t+j-1)).pairs.length := by omega
    have hl := actual_link (t+j-1)
    rw [show t+j-1+1=t+j by omega] at hl
    exact ⟨j,hj,h9,original_nine_window_source_control hl _ _ hwidth h9⟩

#print axioms OriginalNineSourceControlled
#print axioms original_bad_cut_reject_or_controlled_nines
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
