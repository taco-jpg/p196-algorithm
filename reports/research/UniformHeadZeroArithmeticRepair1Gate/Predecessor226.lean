import P196.UniformHeadZeroCut.ArithmeticDefs

/-! Guided carry deductions for the original predecessor statement.
The finite domain and all public hypotheses are unchanged. -/
namespace N76UniformHeadZeroCut
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem predecessor_226 (b c d e k b' c' d' : Nat)
    (hs : BoundedTriple b c d) (ht : BoundedTriple b' c' d')
    (he : e≤18) (hk : k≤1)
    (h : LinearRow 6 b c d e k b' c' d')
    (hn : Domain 7 b' c' d') : Domain 6 b c d := by
  rcases h with ⟨⟨lb,lc,ld,le,hb,hc,hd,hh⟩,hw,hg,hr⟩
  simp [Normal,Quotient10,high,moving,value,nextHead,Domain,BoundedTriple] at *
  have hB : hb=lb := by omega
  have hC : hc=lc := by omega
  have hbvals : b=4 ∨ b=13 := by omega
  have hcvals : c=5 ∨ c=14 := by omega
  refine ⟨hbvals,hcvals,?_,?_⟩
  · by_cases hLD : ld=0
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr (by omega)
  · intro hc14 hd9
    omega

#print axioms predecessor_226
end N76UniformHeadZeroCut
