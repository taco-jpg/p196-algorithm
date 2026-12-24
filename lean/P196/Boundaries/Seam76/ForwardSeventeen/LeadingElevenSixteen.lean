import P196.Boundaries.Seam76.ForwardSeventeen.TailFifteenSuffix
import P196.Boundaries.Seam76.ForwardSeventeen.PhaseSixteenFromTwelve

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

/-- The complete phase15 output of the repaired family ends in10. Its low
exit0 is derived from the actual small tail before phase15, not assumed. -/
theorem leading11_phase16_source (B : List Nat) (hB : ∀ x ∈ B, x≤18) :
    let Q10 := oddNineOut (tailTenOut (tailOutCore 16 5 (elevenMiddle B)))
    let Q13 := nextSeam 12 (oddNineOut (nextSeam 10 Q10))
    let Q15 := nextSeam 14 (oddThirteenOut Q13)
    ∃ D, (∀ x ∈ D, x≤18) ∧ nextSeam 15 Q15=D ++ [10] := by
  let Q10 := oddNineOut (tailTenOut (tailOutCore 16 5 (elevenMiddle B)))
  let Q13 := nextSeam 12 (oddNineOut (nextSeam 10 Q10))
  let Q15 := nextSeam 14 (oddThirteenOut Q13)
  obtain ⟨A,hA,hleft⟩ := leading11_phase15_source B hB
  change Q15=[11,9,10] ++ A at hleft
  have hQ15 : ∀ x ∈ Q15, x≤18 := by
    intro x hx
    rw [hleft] at hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl | rfl | rfl) | hx
    · decide
    · decide
    · decide
    · exact hA x hx
  have hP : ∀ x ∈ [11,10,12,10] ++ B, x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl | rfl | rfl | rfl) | hx
    · decide
    · decide
    · decide
    · decide
    · exact hB x hx
  obtain ⟨E,hE,hform10⟩ := mid39104_phase10_suffix ([11,10,12,10] ++ B) hP
  have hQ10 : Q10=E ++ [0,1,1,4] := hform10
  obtain ⟨R,r,hr0,hr1,htail⟩ := suffix0114_phase15_tail E hE
  have hQ15tail : Q15=R ++ [r] := by
    dsimp only [Q15,Q13]
    rw [hQ10]
    exact htail
  have hR : ∀ x ∈ R, x≤18 := by
    intro x hx
    apply hQ15 x
    rw [hQ15tail]
    exact List.mem_append_left _ hx
  have hc := norm_carry_le_one 10 (by decide) R 0 hR (by decide)
  have hzero : (norm 10 Q15 0).2=0 := by
    rw [hQ15tail,norm_append]
    change (r+(norm 10 R 0).2)/10=0
    omega
  have hAzero : (norm 10 A 1).2=0 := by
    rw [hleft] at hzero
    exact hzero
  obtain ⟨D,hD,hd⟩ := fifteen_low_zero_tail10 A hA hAzero
  have he15 := phase15_reset_11910_accepted A hA
  have hn15 := ((accepted_iff_nextSeam 15 (by decide) _ _).mp he15).2
  dsimp only
  change ∃ D, (∀ x ∈ D, x≤18) ∧ nextSeam 15 Q15=D ++ [10]
  exact ⟨D,hD,by rw [hleft,← hn15,hd]⟩

theorem leading11_ten_original_edges (B : List Nat) (hB : ∀ x ∈ B, x≤18) :
    let K := elevenMiddle B
    let Q7 := incomingTail 16 5 K
    let Q8 := tailOut 16 5 K
    let Q9 := tailTenOut (tailOutCore 16 5 K)
    let Q10 := oddNineOut Q9
    let Q11 := nextSeam 10 Q10
    let Q12 := oddNineOut Q11
    let Q13 := nextSeam 12 Q12
    let Q14 := oddThirteenOut Q13
    let Q15 := nextSeam 14 Q14
    let Q16 := nextSeam 15 Q15
    mwedgeOK 10 (localEdge 7 Q7 Q8)=true ∧
      mwedgeOK 10 (localEdge 8 Q8 Q9)=true ∧
      mwedgeOK 10 (localEdge 9 Q9 Q10)=true ∧
      mwedgeOK 10 (localEdge 10 Q10 Q11)=true ∧
      mwedgeOK 10 (localEdge 11 Q11 Q12)=true ∧
      mwedgeOK 10 (localEdge 12 Q12 Q13)=true ∧
      mwedgeOK 10 (localEdge 13 Q13 Q14)=true ∧
      mwedgeOK 10 (localEdge 14 Q14 Q15)=true ∧
      mwedgeOK 10 (localEdge 15 Q15 Q16)=true ∧
      mwedgeOK 10 (localEdge 16 Q16 (nextSeam 16 Q16))=true := by
  obtain ⟨h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := leading11_nine_original_edges B hB
  refine ⟨h7,h8,h9,h10,h11,h12,h13,h14,h15,?_⟩
  obtain ⟨D,hD,hform⟩ := leading11_phase16_source B hB
  rw [hform]
  have he16 := phase16_tail10_accepted D hD
  have hn16 := ((accepted_iff_nextSeam 16 (by decide) _ _).mp he16).2
  rw [← hn16]
  exact he16

theorem leading11_ten_width18 (B : List Nat) (hB : ∀ x ∈ B, x≤18)
    (hlen : B.length=7) :
    let K := elevenMiddle B
    let Q7 := incomingTail 16 5 K
    let Q8 := tailOut 16 5 K
    let Q9 := tailTenOut (tailOutCore 16 5 K)
    let Q10 := oddNineOut Q9
    let Q11 := nextSeam 10 Q10
    let Q12 := oddNineOut Q11
    let Q13 := nextSeam 12 Q12
    let Q14 := oddThirteenOut Q13
    let Q15 := nextSeam 14 Q14
    let Q16 := nextSeam 15 Q15
    Q7.length=18 ∧ Q8.length=18 ∧ Q9.length=18 ∧ Q10.length=18 ∧
      Q11.length=18 ∧ Q12.length=18 ∧ Q13.length=18 ∧ Q14.length=18 ∧
      Q15.length=18 ∧ Q16.length=18 ∧ (nextSeam 16 Q16).length=18 := by
  obtain ⟨w7,w8,w9,w10,w11,w12,w13,w14,w15,w16⟩ := leading11_nine_width18 B hB hlen
  obtain ⟨_,_,_,_,_,_,_,_,_,h16⟩ := leading11_ten_original_edges B hB
  have w17 := (accepted_width_eq 16 (by decide) _ _ h16).trans w16
  exact ⟨w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17⟩

#print axioms leading11_phase16_source
#print axioms leading11_ten_original_edges
#print axioms leading11_ten_width18

end N76FlexibleCaps
