import P196.UniformHeadZeroCut.ArithmeticDefs

/-! Guided carry deductions for the original predecessor statement.
The finite domain and all public hypotheses are unchanged. -/
namespace N76UniformHeadZeroCut
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem predecessor_225 (b c d e k b' c' d' : Nat)
    (hs : BoundedTriple b c d) (ht : BoundedTriple b' c' d')
    (he : e≤18) (hk : k≤1)
    (h : LinearRow 5 b c d e k b' c' d')
    (hn : Domain 6 b' c' d') : Domain 5 b c d := by
  rcases h with ⟨⟨lb,lc,ld,le,hb,hc,hd,hh⟩,hw,hg,hr⟩
  simp [Normal,Quotient10,high,moving,value,nextHead,Domain,BoundedTriple] at *
  have hB : hb=1 := by omega
  rcases hn with ⟨hbp,hcp,hdomain,hnot⟩
  rcases hbp with hbp | hbp
  · have hC : hc=1 := by omega
    have hLB : lb=1 := by omega
    have hbval : b=11 := by omega
    rcases hcp with hcp | hcp
    · have hD : hd=0 := by omega
      have hLC : lc=1 := by omega
      have hcval : c=12 := by omega
      refine Or.inr (Or.inl ⟨hbval,hcval,?_,?_,?_⟩)
      all_goals omega
    · have hD : hd=1 := by omega
      have hLC : lc=1 := by omega
      have hcval : c=16 := by omega
      refine Or.inr (Or.inr (Or.inr ⟨hbval,hcval,?_,?_,?_⟩))
      all_goals omega
  · have hC : hc=0 := by omega
    have hLB : lb=1 := by omega
    have hbval : b=16 := by omega
    rcases hcp with hcp | hcp
    · have hD : hd=0 := by omega
      have hLC : lc=0 := by omega
      have hcval : c=2 := by omega
      refine Or.inl ⟨hbval,hcval,?_,?_,?_⟩
      all_goals omega
    · have hD : hd=1 := by omega
      have hLC : lc=0 := by omega
      have hcval : c=6 := by omega
      refine Or.inr (Or.inr (Or.inl ⟨hbval,hcval,?_,?_⟩))
      all_goals omega

#print axioms predecessor_225
end N76UniformHeadZeroCut
