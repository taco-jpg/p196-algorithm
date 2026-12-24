import P196.Boundaries.Seam76.ForwardSeventeen.CompatibleElevenTransport
import P196.Boundaries.Seam76.ForwardSeventeen.PhaseFifteenInward
import P196.Boundaries.Seam76.ForwardSeventeen.TailFifteenSuffix
import P196.Boundaries.Seam76.ForwardSeventeen.PhaseSixteenFromTwelve

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

/-- The changed leading coefficients match the proposed earlier connector's
e=1 branch. Earlier ancestry is not an assumption or conclusion here. -/
def compatibleElevenMiddle (B : List Nat) : List Nat :=
  [11,11,17] ++ B ++ [3,9,10,4]

private theorem compatible_right_bound (B : List Nat) (hB : ∀ x ∈ B, x≤18) :
    ∀ x ∈ B ++ [3,9,10,4], x≤18 := by
  intro x hx
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with hx | rfl | rfl | rfl | rfl
  · exact hB x hx
  · decide
  · decide
  · decide
  · decide

private theorem compatible_left_bound (B : List Nat) (hB : ∀ x ∈ B, x≤18) :
    ∀ x ∈ [11,11,17] ++ B, x≤18 := by
  intro x hx
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with (rfl | rfl | rfl) | hx
  · decide
  · decide
  · decide
  · exact hB x hx

/- The existing Terminal39104Continuation supplies the five right-side
checks10..14; this composition only supplies its new head condition. -/
private theorem compatible_eight_edges (B : List Nat) (hB : ∀ x ∈ B, x≤18) :
    let K := compatibleElevenMiddle B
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
  let Q10 := oddNineOut (tailTenOut (tailOutCore 16 5 (compatibleElevenMiddle B)))
  have hR := compatible_right_bound B hB
  have hA := compatible_left_bound B hB
  have hK : ∀ x ∈ compatibleElevenMiddle B, x≤18 := by
    simpa only [compatibleElevenMiddle,List.append_assoc] using
      compatible_left_bound (B ++ [3,9,10,4]) hR
  obtain ⟨D,hD,hformR⟩ := mid39104_phase10_suffix ([11,11,17] ++ B) hA
  have hQ10R : Q10=D ++ [0,1,1,4] := hformR
  obtain ⟨F,n,hn,hformL⟩ := compatible11_phase10_prefix (B ++ [3,9,10,4]) hR
  have hQ10L : Q10=[5,17,17,n] ++ F := by
    simpa only [Q10,compatibleElevenMiddle,List.append_assoc] using hformL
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

/-- The exact shared original words supply an actual phase15 prefix11,9,q
with q10..13. All remainder bounds come from the original accepted edges. -/
theorem compatible11_phase15_source (B : List Nat) (hB : ∀ x ∈ B, x≤18) :
    let Q10 := oddNineOut (tailTenOut (tailOutCore 16 5 (compatibleElevenMiddle B)))
    let Q13 := nextSeam 12 (oddNineOut (nextSeam 10 Q10))
    let Q14 := oddThirteenOut Q13
    ∃ A q, 10≤q ∧ q≤13 ∧ (∀ x ∈ A, x≤18) ∧
      nextSeam 14 Q14=[11,9,q] ++ A := by
  let Q10 := oddNineOut (tailTenOut (tailOutCore 16 5 (compatibleElevenMiddle B)))
  let Q11 := nextSeam 10 Q10
  let Q12 := oddNineOut Q11
  let Q13 := nextSeam 12 Q12
  let Q14 := oddThirteenOut Q13
  obtain ⟨h7,h8,h9,h10,h11,h12,h13,h14⟩ := compatible_eight_edges B hB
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
  obtain ⟨F,n,hn,hform⟩ := compatible11_phase10_prefix
    (B ++ [3,9,10,4]) (compatible_right_bound B hB)
  have hQ10 : Q10=[5,17,17] ++ (n :: F) := by
    simpa only [Q10,compatibleElevenMiddle,List.append_assoc] using hform
  have hF : ∀ x ∈ n :: F, x≤18 := by
    intro x hx
    apply b10 x
    rw [hQ10]
    exact List.mem_append_right _ hx
  obtain ⟨G,hg⟩ := phase10_prefix_51717 (n :: F) hF
  have hQ11 : Q11=[11,13,16] ++ G := by
    change nextSeam 10 Q10=_
    rw [hQ10,hg]
  have hG : ∀ x ∈ G, x≤18 := by
    intro x hx
    apply b11 x
    rw [hQ11]
    exact List.mem_append_right _ hx
  obtain ⟨H,x,hx0,hx1,hh⟩ := phase11_prefix_111316 G hG
  have hQ12 : Q12=[4,8,x] ++ H := by
    change oddNineOut Q11=_
    rw [hQ11,hh]
  have hH : ∀ a ∈ H, a≤18 := by
    intro a ha
    apply b12 a
    rw [hQ12]
    exact List.mem_append_right _ ha
  obtain ⟨I,y,hy0,hy1,hi⟩ := phase12_prefix_48high x H hx0 hx1 hH
  have hQ13 : Q13=[6,12,y] ++ I := by
    change nextSeam 12 Q12=_
    rw [hQ12,hi]
  have hI : ∀ a ∈ I, a≤18 := by
    intro a ha
    apply b13 a
    rw [hQ13]
    exact List.mem_append_right _ ha
  obtain ⟨J,z,hz0,hz1,hj⟩ := phase13_prefix_612high y I hy0 hy1 hI
  have hQ14 : Q14=[13,5,z] ++ J := by
    change oddThirteenOut Q13=_
    rw [hQ13,hj]
  have hJ : ∀ a ∈ J, a≤18 := by
    intro a ha
    apply b14 a
    rw [hQ14]
    exact List.mem_append_right _ ha
  obtain ⟨A,q,hq0,hq1,hA,ha⟩ := phase14_prefix_135to8 z J hz0 hz1 hJ
  dsimp only
  change ∃ A q, 10≤q ∧ q≤13 ∧ (∀ x ∈ A, x≤18) ∧ nextSeam 14 Q14=[11,9,q] ++ A
  exact ⟨A,q,hq0,hq1,hA,by rw [hQ14,ha]⟩

private theorem compatible_nine_edges (B : List Nat) (hB : ∀ x ∈ B, x≤18) :
    let K := compatibleElevenMiddle B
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
  obtain ⟨h7,h8,h9,h10,h11,h12,h13,h14⟩ := compatible_eight_edges B hB
  refine ⟨h7,h8,h9,h10,h11,h12,h13,h14,?_⟩
  obtain ⟨A,q,hq0,hq1,hA,hform⟩ := compatible11_phase15_source B hB
  rw [hform]
  have he15 := phase15_high_third_accepted q A hq0 (by omega) hA
  have hn15 := ((accepted_iff_nextSeam 15 (by decide) _ _).mp he15).2
  rw [← hn15]
  exact he15

/-- The reused right-side propagation forces the new family's actual phase15
low exit0. Thus its complete successor ends10, with no supplied carry. -/
theorem compatible11_phase16_source (B : List Nat) (hB : ∀ x ∈ B, x≤18) :
    let Q10 := oddNineOut (tailTenOut (tailOutCore 16 5 (compatibleElevenMiddle B)))
    let Q13 := nextSeam 12 (oddNineOut (nextSeam 10 Q10))
    let Q15 := nextSeam 14 (oddThirteenOut Q13)
    ∃ D, (∀ x ∈ D, x≤18) ∧ nextSeam 15 Q15=D ++ [10] := by
  let Q10 := oddNineOut (tailTenOut (tailOutCore 16 5 (compatibleElevenMiddle B)))
  let Q13 := nextSeam 12 (oddNineOut (nextSeam 10 Q10))
  let Q15 := nextSeam 14 (oddThirteenOut Q13)
  obtain ⟨A,q,hq0,hq1,hA,hleft⟩ := compatible11_phase15_source B hB
  change Q15=[11,9,q] ++ A at hleft
  have hqA : ∀ x ∈ q :: A, x≤18 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact hA x hx
  have hQ15 : ∀ x ∈ Q15, x≤18 := by
    intro x hx
    rw [hleft] at hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl | rfl | rfl) | hx
    · decide
    · decide
    · omega
    · exact hA x hx
  obtain ⟨E,hE,hform10⟩ := mid39104_phase10_suffix ([11,11,17] ++ B)
    (compatible_left_bound B hB)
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
  have hAzero : (norm 10 (q :: A) 1).2=0 := by
    rw [hleft] at hzero
    exact hzero
  obtain ⟨D,hD,hd⟩ := fifteen_inward_zero_tail10 (q :: A) hqA hAzero
  have he15 := phase15_high_third_accepted q A hq0 (by omega) hA
  have hn15 := ((accepted_iff_nextSeam 15 (by decide) _ _).mp he15).2
  dsimp only
  change ∃ D, (∀ x ∈ D, x≤18) ∧ nextSeam 15 Q15=D ++ [10]
  exact ⟨D,hD,by rw [hleft,← hn15,hd]⟩

/-- Ten original consecutive edges7..16 for the changed11,11,17 family,
with exactly shared full words and no earlier ancestry or period claim. -/
theorem compatible11_ten_original_edges (B : List Nat) (hB : ∀ x ∈ B, x≤18) :
    let K := compatibleElevenMiddle B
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
  obtain ⟨h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := compatible_nine_edges B hB
  refine ⟨h7,h8,h9,h10,h11,h12,h13,h14,h15,?_⟩
  obtain ⟨D,hD,hform⟩ := compatible11_phase16_source B hB
  rw [hform]
  have he16 := phase16_tail10_accepted D hD
  have hn16 := ((accepted_iff_nextSeam 16 (by decide) _ _).mp he16).2
  rw [← hn16]
  exact he16

theorem compatible11_ten_width18 (B : List Nat) (hB : ∀ x ∈ B, x≤18)
    (hlen : B.length=8) :
    let K := compatibleElevenMiddle B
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
  obtain ⟨h7,h8,h9,h10,h11,h12,h13,h14,h15,h16⟩ := compatible11_ten_original_edges B hB
  have w7 : (incomingTail 16 5 (compatibleElevenMiddle B)).length=18 := by
    simp [incomingTail,compatibleElevenMiddle,hlen]
  have w8 := (accepted_width_eq 7 (by decide) _ _ h7).trans w7
  have w9 := (accepted_width_eq 8 (by decide) _ _ h8).trans w8
  have w10 := (accepted_width_eq 9 (by decide) _ _ h9).trans w9
  have w11 := (accepted_width_eq 10 (by decide) _ _ h10).trans w10
  have w12 := (accepted_width_eq 11 (by decide) _ _ h11).trans w11
  have w13 := (accepted_width_eq 12 (by decide) _ _ h12).trans w12
  have w14 := (accepted_width_eq 13 (by decide) _ _ h13).trans w13
  have w15 := (accepted_width_eq 14 (by decide) _ _ h14).trans w14
  have w16 := (accepted_width_eq 15 (by decide) _ _ h15).trans w15
  have w17 := (accepted_width_eq 16 (by decide) _ _ h16).trans w16
  exact ⟨w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17⟩

#print axioms compatible11_phase15_source
#print axioms compatible11_phase16_source
#print axioms compatible11_ten_original_edges
#print axioms compatible11_ten_width18

end N76FlexibleCaps
