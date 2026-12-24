import P196.UniformHeadZeroCut.ArithmeticDefs

/-! Guided carry deductions for the original predecessor statement.
The finite domain and all public hypotheses are unchanged. -/
namespace N76UniformHeadZeroCut
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem predecessor_222 (b c d e k b' c' d' : Nat)
    (hs : BoundedTriple b c d) (ht : BoundedTriple b' c' d')
    (he : e≤18) (hk : k≤1)
    (h : LinearRow 2 b c d e k b' c' d')
    (hn : Domain 3 b' c' d') : Domain 2 b c d := by
  rcases h with ⟨⟨lb,lc,ld,le,hb,hc,hd,hh⟩,hw,hg,hr⟩
  simp [Normal,Quotient10,high,moving,value,nextHead,Domain,BoundedTriple] at *
  rcases hn with hcase | hcase | hcase
  · rcases hcase with ⟨hbp,hcp,hdp⟩
    have hB : hb=lb := by omega
    have hC : hc=lc := by omega
    have hbvals : b=4 ∨ b=13 := by omega
    rcases hdp with hd0 | hd4
    · omega
    · have hLD : ld=1 := by omega
      have hd9 : d=9 := by omega
      have hLC : lc=1 := by omega
      have hc14 : c=14 := by omega
      exact ⟨hbvals,hc14,hd9⟩
  · rcases hcase with ⟨hbp,hcp,hdp⟩
    omega
  · rcases hcase with ⟨hbp,hcp,hdp⟩
    omega

#print axioms predecessor_222
end N76UniformHeadZeroCut
