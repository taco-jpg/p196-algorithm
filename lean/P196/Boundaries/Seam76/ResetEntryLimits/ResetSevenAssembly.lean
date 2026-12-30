import P196.Boundaries.Seam76.ResetEntryLimits.PhaseTwelveTailTen
import P196.Boundaries.Seam76.SevenEdgeLimit.PhaseNineEleven

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

def reset037Middle (U : List Nat) : List Nat := (10 :: U) ++ [0,3,7]

private theorem reset037_bound (U : List Nat) (hU : ∀ x ∈ U, x ≤ 18) :
    ∀ x ∈ reset037Middle U, x ≤ 18 := by
  intro x hx
  simp only [reset037Middle,List.mem_cons,List.mem_append,List.not_mem_nil,or_false,
    or_assoc] at hx
  rcases hx with rfl | hx | rfl | rfl | rfl
  · decide
  · exact hU x hx
  · decide
  · decide
  · decide

private theorem reset037_ports (U : List Nat) (hU : ∀ x ∈ U, x ≤ 18) :
    (norm 10 (reset037Middle U) 1).2=0 ∧
      (norm 10 (reset037Middle U).reverse 0).2=1 := by
  have hK := reset037_bound U hU
  have hA : ∀ x ∈ (10 :: U) ++ [0,3], x ≤ 18 := by
    intro x hx
    exact hK x (by simpa only [reset037Middle,List.append_assoc] using
      List.mem_append_left [7] hx)
  have hc := norm_carry_le_one 10 (by decide) ((10 :: U) ++ [0,3]) 1 hA (by decide)
  have hR : ∀ x ∈ (U ++ [0,3,7]).reverse, x ≤ 18 := by
    intro x hx
    apply hK x
    simpa only [reset037Middle,List.cons_append] using
      List.mem_cons_of_mem 10 (List.mem_reverse.mp hx)
  have he := norm_carry_le_one 10 (by decide) (U ++ [0,3,7]).reverse 0 hR (by decide)
  constructor
  · rw [show reset037Middle U=((10 :: U) ++ [0,3]) ++ [7] by
      simp [reset037Middle]]
    rw [norm_append]
    change (7+(norm 10 ((10 :: U) ++ [0,3]) 1).2)/10=0
    omega
  · rw [show (reset037Middle U).reverse=(U ++ [0,3,7]).reverse ++ [10] by
      simp [reset037Middle]]
    rw [norm_append]
    change (10+(norm 10 (U ++ [0,3,7]).reverse 0).2)/10=1
    omega

/- The head normalization is the same local identity used privately in
TailSevenAssembly; the new theorem below combines it with a different right reset. -/
private theorem odd_head12 (Z : List Nat) (hZ : ∀ x ∈ Z, x ≤ 18) :
    (oddNineOut (12 :: Z)).headD 0=5+(norm 10 Z.reverse 0).2 := by
  have hc := norm_carry_le_one 10 (by decide) Z.reverse 0
    (fun x hx => hZ x (List.mem_reverse.mp hx)) (by decide)
  have hm : (12+(norm 10 Z.reverse 0).2)%10=2+(norm 10 Z.reverse 0).2 := by omega
  unfold oddNineOut
  simp only [List.reverse_cons,norm_append,norm,Prod.fst,Prod.snd]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.cons_append,List.zipWith_cons_cons,List.headD_cons]
  rw [hm]
  omega

/-- Both boundary resets are explicit source coefficients. In particular,
there are no assumed actual carry values in this constructed family. -/
theorem reset037_phase10_next_shape (U : List Nat) (hU : ∀ x ∈ U, x ≤ 18) :
    let Q := oddNineOut (tailTenOut (tailOutCore 16 7 (reset037Middle U)))
    ∃ B h r, (∀ x ∈ B, x ≤ 18) ∧ 11 ≤ h ∧ h ≤ 12 ∧ 3 ≤ r ∧ r ≤ 4 ∧
      mwedgeOK 10 (localEdge 10 Q (nextSeam 10 Q))=true ∧
      nextSeam 10 Q=h :: (B ++ [r+1,5]) := by
  let K := reset037Middle U
  let Q9 := tailTenOut (tailOutCore 16 7 K)
  let Q := oddNineOut Q9
  have hK := reset037_bound U hU
  obtain ⟨hlo,hhi⟩ := reset037_ports U hU
  obtain ⟨T,hlenT,hT,hQ9⟩ := adjustable_phase9_shape 7 (by decide) (by decide) K hK
  change (norm 10 K 1).2=0 at hlo
  change (norm 10 K.reverse 0).2=1 at hhi
  rw [hlo,hhi] at hQ9
  change Q9=12 :: (T ++ [6]) at hQ9
  have hT6 : ∀ x ∈ T ++ [6], x ≤ 18 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hT x hx
    · have := List.mem_singleton.mp hx
      omega
  have hhQ : 5 ≤ Q.headD 0 ∧ Q.headD 0 ≤ 6 := by
    change 5 ≤ (oddNineOut Q9).headD 0 ∧ (oddNineOut Q9).headD 0 ≤ 6
    rw [hQ9,odd_head12 _ hT6]
    have hc := norm_carry_le_one 10 (by decide) (T ++ [6]).reverse 0
      (fun x hx => hT6 x (List.mem_reverse.mp hx)) (by decide)
    omega
  have hA : ∀ x ∈ 10 :: U, x ≤ 18 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · decide
    · exact hU x hx
  obtain ⟨R,r,hR,hr0,hr1,hQr⟩ := reset037_phase10_suffix (10 :: U) hA
  change Q=R ++ [r,1,13] at hQr
  cases R with
  | nil =>
    rw [hQr] at hhQ
    change 5 ≤ r ∧ r ≤ 6 at hhQ
    omega
  | cons h P =>
    have hh : 5 ≤ h ∧ h ≤ 6 := by
      simpa only [hQr,List.cons_append,List.headD_cons] using hhQ
    have hP : ∀ x ∈ P, x ≤ 18 := by
      intro x hx
      exact hR x (List.mem_cons_of_mem _ hx)
    obtain ⟨B,hlenB,hB,he,hn⟩ := phase10_reset037_next h r P hh.1 hh.2 hr0 hr1 hP
    change Q=h :: (P ++ [r,1,13]) at hQr
    dsimp only
    change ∃ B h r, (∀ x ∈ B, x ≤ 18) ∧ 11 ≤ h ∧ h ≤ 12 ∧ 3 ≤ r ∧ r ≤ 4 ∧
      mwedgeOK 10 (localEdge 10 Q (nextSeam 10 Q))=true ∧
      nextSeam 10 Q=h :: (B ++ [r+1,5])
    rw [hQr]
    refine ⟨B,h+6,r,hB,by omega,by omega,hr0,hr1,?_,hn⟩
    rw [hn]
    exact he

theorem reset037_later_edges (U : List Nat) (hU : ∀ x ∈ U, x ≤ 18) :
    let Q10 := oddNineOut (tailTenOut (tailOutCore 16 7 (reset037Middle U)))
    let Q11 := nextSeam 10 Q10
    let Q12 := oddNineOut Q11
    mwedgeOK 10 (localEdge 10 Q10 Q11)=true ∧
      mwedgeOK 10 (localEdge 11 Q11 Q12)=true ∧
      mwedgeOK 10 (localEdge 12 Q12 (nextSeam 12 Q12))=true := by
  obtain ⟨B,h,r,hB,hh0,hh1,hr0,hr1,h10,hshape⟩ := reset037_phase10_next_shape U hU
  dsimp only
  refine ⟨h10,?_,?_⟩
  · rw [hshape]
    have hBr : ∀ x ∈ B ++ [r+1], x ≤ 18 := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hB x hx
      · have := List.mem_singleton.mp hx
        omega
    have h11 := FrameTransport.phase11_head_tail_accepted h 5 (B ++ [r+1])
      (by omega) (by omega) (by decide) hBr
    simpa only [List.append_assoc] using h11
  · rw [hshape]
    have hC : ∀ x ∈ h :: B, x ≤ 18 := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact hB x hx
    obtain ⟨D,hD,hform⟩ := odd_small5_tail10 (h :: B) (r+1) hC (by omega)
    simp only [List.cons_append] at hform
    rw [hform]
    have he := phase12_tail10_accepted D hD
    have hn := ((accepted_iff_nextSeam 12 (by decide) _ _).mp he).2
    rw [← hn]
    exact he

/-- Six consecutive original checker edges, with the same complete word at
every junction, from a bounded free word and fixed boundary coefficients. -/
theorem reset037_six_original_edges (U : List Nat) (hU : ∀ x ∈ U, x ≤ 18) :
    let K := reset037Middle U
    let Q7 := incomingTail 16 7 K
    let Q8 := tailOut 16 7 K
    let Q9 := tailTenOut (tailOutCore 16 7 K)
    let Q10 := oddNineOut Q9
    let Q11 := nextSeam 10 Q10
    let Q12 := oddNineOut Q11
    mwedgeOK 10 (localEdge 7 Q7 Q8)=true ∧
      mwedgeOK 10 (localEdge 8 Q8 Q9)=true ∧
      mwedgeOK 10 (localEdge 9 Q9 Q10)=true ∧
      mwedgeOK 10 (localEdge 10 Q10 Q11)=true ∧
      mwedgeOK 10 (localEdge 11 Q11 Q12)=true ∧
      mwedgeOK 10 (localEdge 12 Q12 (nextSeam 12 Q12))=true := by
  have hK := reset037_bound U hU
  obtain ⟨h10,h11,h12⟩ := reset037_later_edges U hU
  exact ⟨phase7_tail_accepted 16 7 _ (by decide) (by decide) (by decide) hK,
    phase8_after_tail 16 7 _ (by decide) hK,
    phase9_after_adjustable_tail 7 (by decide) (by decide) _ hK,h10,h11,h12⟩

theorem reset037_six_width18 (U : List Nat) (hU : ∀ x ∈ U, x ≤ 18)
    (hlen : U.length=11) :
    let K := reset037Middle U
    let Q7 := incomingTail 16 7 K
    let Q8 := tailOut 16 7 K
    let Q9 := tailTenOut (tailOutCore 16 7 K)
    let Q10 := oddNineOut Q9
    let Q11 := nextSeam 10 Q10
    let Q12 := oddNineOut Q11
    Q7.length=18 ∧ Q8.length=18 ∧ Q9.length=18 ∧ Q10.length=18 ∧
      Q11.length=18 ∧ Q12.length=18 ∧ (nextSeam 12 Q12).length=18 := by
  obtain ⟨h7,h8,h9,h10,h11,h12⟩ := reset037_six_original_edges U hU
  have w7 : (incomingTail 16 7 (reset037Middle U)).length=18 := by
    simp [incomingTail,reset037Middle,hlen]
  have w8 := (accepted_width_eq 7 (by decide) _ _ h7).trans w7
  have w9 := (accepted_width_eq 8 (by decide) _ _ h8).trans w8
  have w10 := (accepted_width_eq 9 (by decide) _ _ h9).trans w9
  have w11 := (accepted_width_eq 10 (by decide) _ _ h10).trans w10
  have w12 := (accepted_width_eq 11 (by decide) _ _ h11).trans w11
  have w13 := (accepted_width_eq 12 (by decide) _ _ h12).trans w12
  exact ⟨w7,w8,w9,w10,w11,w12,w13⟩

#print axioms reset037_phase10_next_shape
#print axioms reset037_later_edges
#print axioms reset037_six_original_edges
#print axioms reset037_six_width18

end N76FlexibleCaps
