import P196.UniformHeadZeroCut.ArithmeticDefs

/-! Guided carry deductions for the original predecessor statement.
The finite domain and all public hypotheses are unchanged. -/
namespace N76UniformHeadZeroCut
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem predecessor_227 (b c d e k b' c' d' : Nat)
    (hs : BoundedTriple b c d) (ht : BoundedTriple b' c' d')
    (he : e≤18) (hk : k≤1)
    (h : LinearRow 7 b c d e k b' c' d')
    (hn : Domain 8 b' c' d') : Domain 7 b c d := by
  rcases h with ⟨⟨lb,lc,ld,le,hb,hc,hd,hh⟩,hw,hg,hr⟩
  simp [Normal,Quotient10,high,moving,value,nextHead,Domain,BoundedTriple] at *
  have hB : hb=1 := by omega
  have hC : hc=1 := by omega
  have hLB : lb=1 := by omega
  have hb9 : b=9 := by omega
  have hD : hd=1 := by omega
  have hLC : lc=1 := by omega
  have hc9 : c=9 := by omega
  have hd9 : 9≤d := by omega
  exact ⟨hb9,hc9,hd9⟩

#print axioms predecessor_227
end N76UniformHeadZeroCut
