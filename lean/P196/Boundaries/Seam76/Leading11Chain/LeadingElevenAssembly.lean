import P196.Boundaries.Seam76.Leading11Chain.LeadingElevenTransport
import P196.Boundaries.Seam76.Leading11Chain.Terminal39104Continuation
import P196.Boundaries.Seam76.Leading11Chain.PhaseFifteenReset

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

def elevenMiddle (B : List Nat) : List Nat :=
  [11,10,12,10] ++ B ++ [3,9,10,4]

private theorem eleven_right_bound (B : List Nat) (hB : ∀ x ∈ B, x≤18) :
    ∀ x ∈ B ++ [3,9,10,4], x≤18 := by
  intro x hx
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with hx | rfl | rfl | rfl | rfl
  · exact hB x hx
  · decide
  · decide
  · decide
  · decide

private theorem eleven_left_bound (B : List Nat) (hB : ∀ x ∈ B, x≤18) :
    ∀ x ∈ [11,10,12,10] ++ B, x≤18 := by
  intro x hx
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with (rfl | rfl | rfl | rfl) | hx
  · decide
  · decide
  · decide
  · decide
  · exact hB x hx

private theorem eleven_eight_edges (B : List Nat) (hB : ∀ x ∈ B, x≤18) :
    let K := elevenMiddle B
    let Q7 := incomingTail 16 5 K
    let Q8 := tailOut 16 5 K
    let Q9 := tailTenOut (tailOutCore 16 5 K)
    let Q10 := oddNineOut Q9
    let Q11 := nextSeam 10 Q10
    let Q12 := oddNineOut Q11
    let Q13 := nextSeam 12 Q12
    let Q14 := oddThirteenOut Q13
    mwedgeOK 10 (localEdge 7 Q7 Q8)=true ∧
      mwedgeOK 10 (localEdge 8 Q8 Q9)=true ∧
      mwedgeOK 10 (localEdge 9 Q9 Q10)=true ∧
      mwedgeOK 10 (localEdge 10 Q10 Q11)=true ∧
      mwedgeOK 10 (localEdge 11 Q11 Q12)=true ∧
      mwedgeOK 10 (localEdge 12 Q12 Q13)=true ∧
      mwedgeOK 10 (localEdge 13 Q13 Q14)=true ∧
      mwedgeOK 10 (localEdge 14 Q14 (nextSeam 14 Q14))=true := by
  let Q10 := oddNineOut (tailTenOut (tailOutCore 16 5 (elevenMiddle B)))
  have hR := eleven_right_bound B hB
  have hA := eleven_left_bound B hB
  have hK : ∀ x ∈ elevenMiddle B, x≤18 := by
    simpa only [elevenMiddle,List.append_assoc] using eleven_left_bound (B ++ [3,9,10,4]) hR
  obtain ⟨D,hD,hformR⟩ := mid39104_phase10_suffix ([11,10,12,10] ++ B) hA
  have hQ10R : Q10=D ++ [0,1,1,4] := hformR
  obtain ⟨F,n,hn0,hn1,hformL⟩ := leading11_phase10_prefix (B ++ [3,9,10,4]) hR
  have hQ10L : Q10=[5,17,12,16,n] ++ F := by
    simpa only [Q10,elevenMiddle,List.append_assoc] using hformL
  have hhead : 5≤(D ++ [0,1,1,4]).headD 0 ∧ (D ++ [0,1,1,4]).headD 0≤6 := by
    rw [← hQ10R,hQ10L]
    change 5≤5 ∧ 5≤6
    decide
  have hfive := head5to6_0114_five_edges D hD hhead
  dsimp only at hfive
  rw [← hQ10R] at hfive
  obtain ⟨h10,h11,h12,h13,h14⟩ := hfive
  exact ⟨phase7_tail_accepted 16 5 _ (by decide) (by decide) (by decide) hK,
    phase8_after_tail 16 5 _ (by decide) hK,phase9_after_tail5 _ hK,
    h10,h11,h12,h13,h14⟩

/-- The same complete words from the positive construction supply the exact
phase15 prefix [11,9,10], including a bounded actual remainder. -/
theorem leading11_phase15_source (B : List Nat) (hB : ∀ x ∈ B, x≤18) :
    let Q10 := oddNineOut (tailTenOut (tailOutCore 16 5 (elevenMiddle B)))
    let Q13 := nextSeam 12 (oddNineOut (nextSeam 10 Q10))
    let Q14 := oddThirteenOut Q13
    ∃ A, (∀ x ∈ A, x≤18) ∧ nextSeam 14 Q14=[11,9,10] ++ A := by
  let Q10 := oddNineOut (tailTenOut (tailOutCore 16 5 (elevenMiddle B)))
  let Q11 := nextSeam 10 Q10
  let Q12 := oddNineOut Q11
  let Q13 := nextSeam 12 Q12
  let Q14 := oddThirteenOut Q13
  obtain ⟨h7,h8,h9,h10,h11,h12,h13,h14⟩ := eleven_eight_edges B hB
  have b10 := ((accepted_iff_nextSeam 10 (by decide) _ _).mp h10).1.1
  have b11 := ((accepted_iff_nextSeam 11 (by decide) _ _).mp h11).1.1
  have b12 := ((accepted_iff_nextSeam 12 (by decide) _ _).mp h12).1.1
  have b13 := ((accepted_iff_nextSeam 13 (by decide) _ _).mp h13).1.1
  have b14 := ((accepted_iff_nextSeam 14 (by decide) _ _).mp h14).1.1
  change ∀ x ∈ Q10, x≤18 at b10
  change ∀ x ∈ Q11, x≤18 at b11
  change ∀ x ∈ Q12, x≤18 at b12
  change ∀ x ∈ Q13, x≤18 at b13
  change ∀ x ∈ Q14, x≤18 at b14
  obtain ⟨F,n,hn0,hn1,hform⟩ := leading11_phase10_prefix (B ++ [3,9,10,4]) (eleven_right_bound B hB)
  have hQ10 : Q10=[5,17,12,16,n] ++ F := by
    simpa only [Q10,elevenMiddle,List.append_assoc] using hform
  have hF : ∀ x ∈ F, x≤18 := by
    intro x hx
    apply b10 x
    rw [hQ10]
    exact List.mem_append_right _ hx
  obtain ⟨G,m,hm0,hm1,hg⟩ := phase10_prefix_5171216 n F hn0 hn1 hF
  have hQ11 : Q11=[11,13,11,10,m] ++ G := by
    change nextSeam 10 Q10=_
    rw [hQ10,hg]
  have hG : ∀ x ∈ G, x≤18 := by
    intro x hx
    apply b11 x
    rw [hQ11]
    exact List.mem_append_right _ hx
  obtain ⟨H,hh⟩ := phase11_prefix_11131110 m G hm0 hm1 hG
  have hQ12 : Q12=[4,8,4,2] ++ H := by
    change oddNineOut Q11=_
    rw [hQ11,hh]
  have hH : ∀ x ∈ H, x≤18 := by
    intro x hx
    apply b12 x
    rw [hQ12]
    exact List.mem_append_right _ hx
  obtain ⟨I,hi⟩ := phase12_prefix_4842 H hH
  have hQ13 : Q13=[6,12,12,6] ++ I := by
    change nextSeam 12 Q12=_
    rw [hQ12,hi]
  have hI : ∀ x ∈ I, x≤18 := by
    intro x hx
    apply b13 x
    rw [hQ13]
    exact List.mem_append_right _ hx
  obtain ⟨J,hj⟩ := phase13_prefix_612126 I hI
  have hQ14 : Q14=[13,5,5] ++ J := by
    change oddThirteenOut Q13=_
    rw [hQ13,hj]
  have hJ : ∀ x ∈ J, x≤18 := by
    intro x hx
    apply b14 x
    rw [hQ14]
    exact List.mem_append_right _ hx
  obtain ⟨A,hA,ha⟩ := phase14_prefix_1355 J hJ
  dsimp only
  change ∃ A, (∀ x ∈ A, x≤18) ∧ nextSeam 14 Q14=[11,9,10] ++ A
  exact ⟨A,hA,by rw [hQ14,ha]⟩

/-- Nine consecutive original edges7..15, with the same full word at every
junction. The moving phase15 boundary is supplied by actual normalization. -/
theorem leading11_nine_original_edges (B : List Nat) (hB : ∀ x ∈ B, x≤18) :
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
    mwedgeOK 10 (localEdge 7 Q7 Q8)=true ∧
      mwedgeOK 10 (localEdge 8 Q8 Q9)=true ∧
      mwedgeOK 10 (localEdge 9 Q9 Q10)=true ∧
      mwedgeOK 10 (localEdge 10 Q10 Q11)=true ∧
      mwedgeOK 10 (localEdge 11 Q11 Q12)=true ∧
      mwedgeOK 10 (localEdge 12 Q12 Q13)=true ∧
      mwedgeOK 10 (localEdge 13 Q13 Q14)=true ∧
      mwedgeOK 10 (localEdge 14 Q14 Q15)=true ∧
      mwedgeOK 10 (localEdge 15 Q15 (nextSeam 15 Q15))=true := by
  obtain ⟨h7,h8,h9,h10,h11,h12,h13,h14⟩ := eleven_eight_edges B hB
  refine ⟨h7,h8,h9,h10,h11,h12,h13,h14,?_⟩
  obtain ⟨A,hA,hform⟩ := leading11_phase15_source B hB
  rw [hform]
  have he15 := phase15_reset_11910_accepted A hA
  have hn15 := ((accepted_iff_nextSeam 15 (by decide) _ _).mp he15).2
  rw [← hn15]
  exact he15

theorem leading11_nine_width18 (B : List Nat) (hB : ∀ x ∈ B, x≤18)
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
    Q7.length=18 ∧ Q8.length=18 ∧ Q9.length=18 ∧ Q10.length=18 ∧
      Q11.length=18 ∧ Q12.length=18 ∧ Q13.length=18 ∧ Q14.length=18 ∧
      Q15.length=18 ∧ (nextSeam 15 Q15).length=18 := by
  obtain ⟨h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := leading11_nine_original_edges B hB
  have w7 : (incomingTail 16 5 (elevenMiddle B)).length=18 := by
    simp [incomingTail,elevenMiddle,hlen]
  have w8 := (accepted_width_eq 7 (by decide) _ _ h7).trans w7
  have w9 := (accepted_width_eq 8 (by decide) _ _ h8).trans w8
  have w10 := (accepted_width_eq 9 (by decide) _ _ h9).trans w9
  have w11 := (accepted_width_eq 10 (by decide) _ _ h10).trans w10
  have w12 := (accepted_width_eq 11 (by decide) _ _ h11).trans w11
  have w13 := (accepted_width_eq 12 (by decide) _ _ h12).trans w12
  have w14 := (accepted_width_eq 13 (by decide) _ _ h13).trans w13
  have w15 := (accepted_width_eq 14 (by decide) _ _ h14).trans w14
  have w16 := (accepted_width_eq 15 (by decide) _ _ h15).trans w15
  exact ⟨w7,w8,w9,w10,w11,w12,w13,w14,w15,w16⟩

#print axioms leading11_phase15_source
#print axioms leading11_nine_original_edges
#print axioms leading11_nine_width18

end N76FlexibleCaps
