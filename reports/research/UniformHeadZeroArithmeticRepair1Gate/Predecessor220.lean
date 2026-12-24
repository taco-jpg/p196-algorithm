import P196.UniformHeadZeroCut.ArithmeticDefs

/-! Guided carry deductions for the original predecessor statement.
The finite domain and all public hypotheses are unchanged. -/
namespace N76UniformHeadZeroCut
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem predecessor_220 (b c d e k b' c' d' : Nat)
    (hs : BoundedTriple b c d) (ht : BoundedTriple b' c' d')
    (he : e≤18) (hk : k≤1)
    (h : LinearRow 0 b c d e k b' c' d')
    (hn : Domain 1 b' c' d') : False := by
  rcases h with ⟨⟨lb,lc,ld,le,hb,hc,hd,hh⟩,hw,hg,hr⟩
  simp [Normal,Quotient10,high,moving,value,nextHead,Domain,BoundedTriple] at *
  have hB : hb=lb := by omega
  rcases hn with hcase | hcase
  · rcases hcase with ⟨hbp,hcp,hdp⟩
    omega
  · rcases hcase with ⟨hbp,hcp,hdp⟩
    have hC : hc=lc := by omega
    have hLD : ld=0 := by omega
    have hD : hd=1 := by omega
    have hd9 : d=9 := by omega
    have hLC : lc=0 := by omega
    have hK : hh=1 := by omega
    have hLE : le=0 := by omega
    have he14 : e=14 := by omega
    omega

#print axioms predecessor_220
end N76UniformHeadZeroCut
