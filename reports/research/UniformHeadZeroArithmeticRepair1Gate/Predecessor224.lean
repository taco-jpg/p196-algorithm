import P196.UniformHeadZeroCut.ArithmeticDefs

/-! Guided carry deductions for the original predecessor statement.
The finite domain and all public hypotheses are unchanged. -/
namespace N76UniformHeadZeroCut
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem predecessor_224 (b c d e k b' c' d' : Nat)
    (hs : BoundedTriple b c d) (ht : BoundedTriple b' c' d')
    (he : e≤18) (hk : k≤1)
    (h : LinearRow 4 b c d e k b' c' d')
    (hn : Domain 5 b' c' d') : Domain 4 b c d := by
  rcases h with ⟨⟨lb,lc,ld,le,hb,hc,hd,hh⟩,hw,hg,hr⟩
  simp [Normal,Quotient10,high,moving,value,nextHead,Domain,BoundedTriple] at *
  rcases hn with hcase | hcase | hcase | hcase
  · rcases hcase with ⟨hbp,hcp,hrest⟩
    have hB : hb=lb := by omega
    omega
  · rcases hcase with ⟨hbp,hcp,hrest⟩
    have hB : hb=lb := by omega
    have hC : hc=lc := by omega
    have hbvals : b=3 ∨ b=12 := by omega
    have hcvals : c=9 ∨ c=18 := by omega
    rcases hcvals with hc9 | hc18
    · have hb3 : b=3 := by omega
      have hd0 : d=0 := by omega
      exact Or.inl ⟨hb3,hc9,hd0⟩
    · have hdvals : d=0 ∨ d=9 := by omega
      exact Or.inr ⟨hbvals,hc18,hdvals⟩
  · rcases hcase with ⟨hbp,hcp,hrest⟩
    have hB : hb=lb := by omega
    omega
  · rcases hcase with ⟨hbp,hcp,hrest⟩
    have hB : hb=lb := by omega
    omega

#print axioms predecessor_224
end N76UniformHeadZeroCut
