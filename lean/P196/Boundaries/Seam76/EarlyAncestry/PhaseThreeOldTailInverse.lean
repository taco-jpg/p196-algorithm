import P196.Boundaries.Seam76.EarlyAncestry.PhaseThreePairInverse
import P196.Boundaries.Seam76.EarlyAncestry.OriginalPhaseTwo

namespace N76FlexibleCaps.PhaseThreeOldTailAncestry
open Agent120.Neutral MovingWall N76CycleLift N76Construction
set_option Elab.async false

private theorem five_one_scalar (a b l : Nat)
    (ha : a≤18) (hb : b≤18) (hl : l≤1)
    (h1 : (a+l)%10+(a+b/10)%10=5)
    (h2 : (b+(a+l)/10)%10+b%10=1)
    (hzero : (b+(a+l)/10)/10=0) : a=12 ∧ b=0 ∧ l=1 := by
  let k := (a+l)/10
  have hk : k≤1 := by dsimp [k]; omega
  change (b+k)/10=0 at hzero
  change (b+k)%10+b%10=1 at h2
  have hb9 : b≤9 := by omega
  have hbd : b/10=0 := by omega
  have hbm : b%10=b := by omega
  have hbk : (b+k)%10=b+k := by omega
  rw [hbm,hbk] at h2
  have hbkval : b=0 ∧ k=1 := by omega
  obtain ⟨rfl,hk1⟩ := hbkval
  have had : (a+l)/10=1 := hk1
  have ha9 : 9≤a := by omega
  have hrow : (a+l)%10+a%10=5 := by simpa only [Nat.zero_div,Nat.add_zero] using h1
  by_cases haeq : a=9
  · have hl1 : l=1 := by omega
    subst a
    subst l
    contradiction
  · have ha10 : 10≤a := by omega
    have had0 : a/10=1 := by omega
    omega

private theorem last_nine_exit_one (c l : Nat)
    (hc : c≤18) (hl : l≤1)
    (he : (c+l)/10=1)
    (hr : (c+l)%10+(c+1)%10=9) : c=14 := by
  have hc9 : 9≤c := by omega
  by_cases hcEq : c=9
  · have hl1 : l=1 := by omega
    subst c
    subst l
    contradiction
  · have hc10 : 10≤c := by omega
    have hcd : (c+1)/10=1 := by omega
    omega

/-- Every original phase3 predecessor of a target ending9,5,1 must end
14,12,0. The terminal source bounds and carries come from acceptance. -/
theorem phase3_last_nine_five_one_source_tail (Q A : List Nat)
    (he : mwedgeOK 10 (localEdge 3 Q (A++[9,5,1]))=true) :
    ∃ B, Q=B++[14,12,0] := by
  have hform : A++[9,5,1]=(A++[9])++[5,1] := by simp [List.append_assoc]
  rw [hform] at he
  obtain ⟨P,a,b,hQ,hAlen,hbound,hprefix,hrows⟩ :=
    PhaseThreeAncestry.phase3_pair_projection Q (A++[9]) 5 1 he
  have hP : ∀ x ∈ P, x≤18 := by
    intro x hx
    exact hbound x (List.mem_append_left _ hx)
  have ha : a≤18 := hbound a (by simp)
  have hb : b≤18 := hbound b (by simp)
  let l := (norm 10 P 1).2
  have hl : l≤1 := norm_carry_le_one 10 (by decide) P 1 hP (by decide)
  dsimp only [PhaseThreeAncestry.lastRows] at hrows
  obtain ⟨h1,hrest1⟩ := List.cons.inj hrows
  obtain ⟨h2,hrest2⟩ := List.cons.inj hrest1
  have h3 := (List.cons.inj hrest2).1
  have hzero : (b+(a+l)/10)/10=0 := by omega
  obtain ⟨rfl,rfl,hl1⟩ := five_one_scalar a b l ha hb hl h1 h2 hzero
  change (norm 10 P 1).2=1 at hl1
  change List.zipWith (· + ·) (norm 10 P 1).1
    (norm 10 P.reverse 1).1.reverse=A++[9] at hprefix
  have hpos : 0<P.reverse.length := by
    simp only [List.length_append,List.length_cons,List.length_nil] at hAlen
    simp only [List.length_reverse]
    omega
  obtain ⟨c,D,hrev⟩ := List.exists_cons_of_length_pos (l := P.reverse) hpos
  let B := D.reverse
  have hdec : P=B++[c] := by
    have hh := congrArg List.reverse hrev
    simpa only [List.reverse_reverse,List.reverse_cons] using hh
  have hB : ∀ x ∈ B, x≤18 := by
    intro x hx
    apply hP x
    rw [hdec]
    exact List.mem_append_left _ hx
  have hc : c≤18 := by
    apply hP c
    rw [hdec]
    simp
  let i := (norm 10 B 1).2
  have hi : i≤1 := norm_carry_le_one 10 (by decide) B 1 hB (by decide)
  have hlow : (norm 10 P 1).1=(norm 10 B 1).1++[(c+i)%10] := by
    rw [hdec,norm_append]
    rfl
  have hhigh : (norm 10 P.reverse 1).1.reverse=
      (norm 10 B.reverse ((c+1)/10)).1.reverse++[(c+1)%10] := by
    rw [hdec,List.reverse_append,norm_append]
    simp [norm]
  rw [hlow,hhigh] at hprefix
  have hlen : (norm 10 B 1).1.length=
      (norm 10 B.reverse ((c+1)/10)).1.reverse.length := by
    simp [norm_length]
  rw [List.zipWith_append hlen] at hprefix
  have hsplit := List.append_inj' hprefix (by simp)
  have hr : (c+i)%10+(c+1)%10=9 := by
    exact (List.cons.inj hsplit.2).1
  have hcexit : (c+i)/10=1 := by
    rw [hdec,norm_append] at hl1
    exact hl1
  have hc14 := last_nine_exit_one c i hc hi hcexit hr
  refine ⟨B,?_⟩
  rw [hQ,hdec,hc14]
  simp [List.append_assoc]

/-- No pair of original edges2 and3 reaches a target ending9,5,1. -/
theorem no_two_edges_to_nine_five_one (Q2 Q3 A : List Nat)
    (h2 : mwedgeOK 10 (localEdge 2 Q2 Q3)=true)
    (h3 : mwedgeOK 10 (localEdge 3 Q3 (A++[9,5,1]))=true) : False := by
  obtain ⟨B,hQ3⟩ := phase3_last_nine_five_one_source_tail Q3 A h3
  apply PhaseTwoEntryLimit.phase2_large_s120_impossible Q2 B 14 (by decide)
  simpa only [hQ3] using h2

theorem original_target_no_two_edge_entry (Q2 Q3 P : List Nat)
    (h2 : mwedgeOK 10 (localEdge 2 Q2 Q3)=true)
    (h3 : mwedgeOK 10 (localEdge 3 Q3 (PhaseThreeEntry.target P))=true) : False := by
  have hform : PhaseThreeEntry.target P=
      ([2,2,9,1]++(P++[10,7,3,7,15]))++[9,5,1] := by
    simp [PhaseThreeEntry.target,List.append_assoc]
  rw [hform] at h3
  exact no_two_edges_to_nine_five_one Q2 Q3 _ h2 h3

#print axioms phase3_last_nine_five_one_source_tail
#print axioms no_two_edges_to_nine_five_one
#print axioms original_target_no_two_edge_entry
end N76FlexibleCaps.PhaseThreeOldTailAncestry
