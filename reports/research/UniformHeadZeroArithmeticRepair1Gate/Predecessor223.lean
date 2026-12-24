import P196.UniformHeadZeroCut.ArithmeticDefs

/-! Guided carry deductions for the original predecessor statement.
The finite domain and all public hypotheses are unchanged. -/
namespace N76UniformHeadZeroCut
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem predecessor_223 (b c d e k b' c' d' : Nat)
    (hs : BoundedTriple b c d) (ht : BoundedTriple b' c' d')
    (he : e≤18) (hk : k≤1)
    (h : LinearRow 3 b c d e k b' c' d')
    (hn : Domain 4 b' c' d') : Domain 3 b c d := by
  rcases h with ⟨⟨lb,lc,ld,le,hb,hc,hd,hh⟩,hw,hg,hr⟩
  simp [Normal,Quotient10,high,moving,value,nextHead,Domain,BoundedTriple] at *
  have hB : hb=0 := by omega
  rcases hn with hcase | hcase
  · rcases hcase with ⟨hbp,hcp,hdp⟩
    have hC : hc=1 := by omega
    have hLB : lb=0 := by omega
    have hbval : b=1 := by omega
    have hD : hd=1 := by omega
    have hcvals : c=9 ∨ c=14 := by omega
    rcases hcvals with hc9 | hc14
    · have hd10 : d=10 := by omega
      exact Or.inr (Or.inr ⟨hbval,hc9,hd10⟩)
    · have hd9 : d=9 := by omega
      exact Or.inr (Or.inl ⟨hbval,hc14,hd9⟩)
  · rcases hcase with ⟨hbp,hcp,hdp⟩
    rcases hbp with hbp | hbp
    · have hC : hc=1 := by omega
      have hLB : lb=0 := by omega
      have hbval : b=1 := by omega
      have hD : hd=0 := by omega
      omega
    · have hC : hc=0 := by omega
      have hLB : lb=0 := by omega
      have hbval : b=6 := by omega
      have hD : hd=0 := by omega
      have hLC : lc=0 := by omega
      have hcval : c=9 := by omega
      have hLD : ld=0 := by omega
      have hdvals : d=0 ∨ d=4 := by omega
      exact Or.inl ⟨hbval,hcval,hdvals⟩

#print axioms predecessor_223
end N76UniformHeadZeroCut
