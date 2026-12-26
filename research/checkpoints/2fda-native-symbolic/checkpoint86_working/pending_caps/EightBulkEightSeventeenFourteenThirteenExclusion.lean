import P196.NeutralNineCap.EightBulkFourteenThirteenZeroPredecessors
import P196.NeutralNineCap.EightBulkPhaseThreeSevenOneObstruction
import P196.NeutralNineCap.EightBulkSixElevenSmallCarryRecurrence
import P196.NeutralNineCap.EightBulkAfterCropTail
import P196.NeutralNineCap.EightBulkWidth

/-! Original predecessors8/17 before(14,13) force the same phase3
seven-before-one prefix. Both its carry alternatives are excluded by
the genuine later crop correlation and original padded opening. -/
namespace NeutralNineCap.EightBulkEightSeventeenFourteenThirteenExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private theorem time_bounds (k t : Nat) (hk : 0<k) (ht : t<27) :
    t<304*k ∧ t+1<304*k := by omega

private theorem actual_edge27 (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (t : Nat) (ht : t<27) :
    Accept (rightFrameAt t) (word t++R t) (word (t+1)++R (t+1)) := by
  have hb := time_bounds k t hk ht
  have he := h t hb.1
  have hm : (t+1)%(304*k)=t+1 := Nat.mod_eq_of_lt hb.2
  simpa only [hm,existingEightTailWordNext] using he

private theorem bounded_prefix (X P S : List Nat)
    (hX : bounded X) (he : X=P++S) : bounded P :=
  fun a ha => hX a (by rw [he]; exact List.mem_append_left S ha)

private theorem branch_zero (j : Nat) (h : 2+4*j=2) : j=0 := by omega

private theorem zero_options (x c : Nat)
    (h : EightBulkPhaseNineLatePredecessors.PredecessorOptions 0 x c) :
    EightBulkPhaseThreeSevenOneObstruction.LateOptions x := by
  change (0=0 ∧ (x=0 ∨ (x=1 ∧ c=0) ∨ x=5)) ∨
    (0=1 ∧ ((x=9 ∧ c=1) ∨ x=10 ∨ (x=11 ∧ c=0) ∨
      (x=14 ∧ c=1) ∨ x=15)) at h
  change x=0 ∨ x=1 ∨ x=5
  rcases h with ⟨_,hx⟩|⟨hbad,_⟩
  · rcases hx with hx|⟨hx,_⟩|hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  · exact False.elim ((by decide : (0:Nat)≠1) hbad)

private theorem genuine_crop_and_late
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P Q7 Q8 P9 : List Nat)
    (hroot : word 0++R 0=P++[6,11,10,5,5,5,1,4])
    (hrow7 : word 7++R 7=Q7++[14,10,8,10,4,5])
    (hrow8 : word 8++R 8=Q8++[10,1,18,0,9,10,10])
    (hrow9 : word 9++R 9=P9++[2,10,9,10,0,2]) :
    aligned Q7 (lowInAt 0 7) 1=[vPrevAt 0 7]++Q8 ∧
      ∃ V9 : List Nat, ∃ x : Nat,
        P9=V9++[x] ∧ EightBulkPhaseThreeSevenOneObstruction.LateOptions x := by
  obtain ⟨_P3,P9old,P15,j,_h3,_hc3,_hj,_h15,_hc15,_hlate,hcorrelated,hrec⟩ :=
    EightBulkSixElevenSmallCarryRecurrence.returning_full_six_eleven_small_carry_recurrence
      k R hk h P hroot
  obtain ⟨_O3,_O4,_O5,_O6,O7,O8,_a,_F,_G,_H,I,V,
    _hP3,_ha,_hcO3,_h4,_hcO4,_h5,_hcO5,_h6,h7,_hcO7,hcrop,h8,h9,_hc9,_formulas⟩ := hrec
  have h7time : word 7++R 7=O7++[I,10,8,10,4,5] := by
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h7
  have h7head : O7++[I]=Q7++[14] := by
    have hh : (O7++[I])++[10,8,10,4,5]=(Q7++[14])++[10,8,10,4,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using h7time.symm.trans hrow7
    exact List.append_cancel_right hh
  have hI : I=14 := last_cell_eq O7 Q7 I 14 h7head
  have hO7 : O7=Q7 := List.append_cancel_right (by simpa only [hI] using h7head)
  have h8time : word 8++R 8=O8++[V,1,18,0,9,10,10] := by
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h8
  have h8head : O8++[V]=Q8++[10] := by
    have hh : (O8++[V])++[1,18,0,9,10,10]=(Q8++[10])++[1,18,0,9,10,10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using h8time.symm.trans hrow8
    exact List.append_cancel_right hh
  have hV : V=10 := last_cell_eq O8 Q8 V 10 h8head
  have hO8 : O8=Q8 := List.append_cancel_right (by simpa only [hV] using h8head)
  have h9time : word 9++R 9=P9old++[2+4*j,10,9,10,0,2] := by
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h9
  have h9head : P9old++[2+4*j]=P9++[2] := by
    have hh : (P9old++[2+4*j])++[10,9,10,0,2]=(P9++[2])++[10,9,10,0,2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using h9time.symm.trans hrow9
    exact List.append_cancel_right hh
  have hj0 : j=0 := branch_zero j (last_cell_eq P9old P9 (2+4*j) 2 h9head)
  have hP9 : P9old=P9 := by
    have hh := h9head
    rw [hj0] at hh
    simp only [Nat.mul_zero,Nat.add_zero] at hh
    exact List.append_cancel_right hh
  have hc : aligned Q7 (lowInAt 0 7) 1=[vPrevAt 0 7]++Q8 := by
    simpa only [hO7,hO8,hI,Nat.reduceAdd,Nat.reduceDiv] using hcrop
  have hcorrelated0 : EightBulkPhaseNineLatePredecessors.PredecessorProfile 0 R P9 P15 0 := by
    simpa only [hj0,hP9] using hcorrelated
  obtain ⟨V9,_Q10,_Q11,_Q12,_Q13,_Q14,_Q15,x,_f,_g,_h,_i,_z,_s,
    hs,_hc,ho,_remaining⟩ := hcorrelated0
  exact ⟨hc,V9,x,hs,zero_options x (exitCarry V9 (lowInAt 0 9)) ho⟩

private theorem eighth_prefix_nonempty (R8 Q8 : List Nat)
    (h8 : word 8++R8=Q8++[10,1,18,0,9,10,10]) : Q8≠[] := by
  intro hnil
  have hlen := congrArg List.length h8
  have hw : (word 8).length=8 := by
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
      using wordAt_length 0 8
  rw [hnil] at hlen
  simp only [List.length_append,List.length_cons,List.length_nil,hw,
    Nat.zero_add,Nat.add_zero,Nat.reduceAdd] at hlen
  omega

private theorem first_thirteen (p c : Nat) (hp : p=8 ∨ p=17) (hc : c≤1) :
    4+(p+c)/10+(p+1)%10=13 := by
  have hcb : c=0 ∨ c=1 := by omega
  rcases hp with rfl|rfl <;> rcases hcb with rfl|rfl <;> decide

private theorem first_low_lower (p c : Nat) (hp : p=8 ∨ p=17) (hc : c≤1) :
    7≤(p+c)%10 := by
  have hcb : c=0 ∨ c=1 := by omega
  rcases hp with rfl|rfl <;> rcases hcb with rfl|rfl <;> decide

private theorem thirteen_case (c E d : Nat)
    (h : EightBulkFourteenThirteenZeroPredecessors.OpeningCases 13 c E d) :
    c=0 ∧ E=7 := by
  simp only [EightBulkFourteenThirteenZeroPredecessors.OpeningCases] at h
  omega

theorem returning_full_eight_seventeen_fourteen_thirteen_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (p : Nat) (hp : p=8 ∨ p=17)
    (hroot : word 0++R 0=P++[p,14,13,6,11,10,5,5,5,1,4]) : False := by
  have hroot14 : word 0++R 0=(P++[p])++[14,13,6,11,10,5,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨U1,U2,T,Q5,Q7,Q8,P9,_h1,_hcU1,_hU1,h2,_hU2,h3,_hcT,_hT,
    h5,hcQ5,h7,hcQ7,h8,h9,_hcP9,hinner⟩ :=
    EightBulkFourteenThirteenZeroPredecessors.returning_full_fourteen_thirteen_zero_predecessors
      k R hk h (P++[p]) hroot14
  obtain ⟨Q,S1,S2,S3,p0,A,B,E,hPsplit,hQb,_hpopts,_hU1split,hAeq,hS1,
    hU2split,hBeq,hS2,hTsplit,_hEeq,hS3,hcases,_hphase3⟩ := hinner
  have hp0 : p0=p := last_cell_eq Q P p0 p hPsplit.symm
  have hQ : Q=P := List.append_cancel_right (by simpa only [hp0] using hPsplit.symm)
  subst p0
  subst Q
  have hcP : exitCarry P 1≤1 := exit_bound P 1 (by decide) hQb
  have hA13 : A=13 := hAeq.trans (first_thirteen p (exitCarry P 1) hp hcP)
  have hcase13 := thirteen_case (exitCarry S1 0) E (exitCarry S3 0)
    (by simpa only [hA13] using hcases)
  have hcS1 : exitCarry S1 0=0 := hcase13.1
  have hE7 : E=7 := hcase13.2
  have hB7 : B=7 := by
    simpa only [hA13,hcS1,Nat.reduceAdd,Nat.reduceMod] using hBeq
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hX2 : X 2=S2++[B,0,1,17,6,13,1,1,13,10] := by
    simpa only [X,hU2split,List.append_assoc,List.cons_append,List.nil_append] using h2
  have hX3 : X 3=S3++[7,1,9,14,10,5,2,5,5] := by
    simpa only [X,hTsplit,hE7,List.append_assoc,List.cons_append,List.nil_append] using h3
  have hbS2 : bounded S2 := bounded_prefix (X 2) S2
    [B,0,1,17,6,13,1,1,13,10] (hW.source_bounded 2 (by decide)) hX2
  have hbS3 : bounded S3 := bounded_prefix (X 3) S3
    [7,1,9,14,10,5,2,5,5] (hW.source_bounded 3 (by decide)) hX3
  have hcS2 : exitCarry S2 1≤1 := exit_bound S2 1 (by decide) hbS2
  have hmS2 : (7+exitCarry S2 1)%10=7+exitCarry S2 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hS3seven : S3=window S2 1 0 [7+exitCarry S2 1] [9] [] := by
    simpa only [hB7,Nat.reduceDiv,hmS2] using hS3
  have hroot6 : word 0++R 0=(P++[p,14,13])++[6,11,10,5,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨hcrop,hlate⟩ := genuine_crop_and_late k R hk h (P++[p,14,13])
    Q7 Q8 P9 hroot6 h7 h8 h9
  have he7 := actual_edge27 k R hk h 7 (by decide)
  have he8 := actual_edge27 k R hk h 8 (by decide)
  have hb7 : bounded (X 7) := he7.1
  have hb8 : bounded (X 8) := he8.1
  have he8cut : Accept (rightFrameAtCut 0 8) (X 8) (X 9) := by
    simpa only [right_frame_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero,X] using he8
  have hw8 := existingEightAfterCropWindow8 0 (X 8) (X 9) he8cut
  have hQ8ne : Q8≠[] := eighth_prefix_nonempty (R 8) Q8 h8
  have hnotone : exitCarry S3 0≠1 := by
    intro hone
    exact EightBulkPhaseThreeSevenOneObstruction.phase3_seven_one_carry_one_impossible
      X C (fun _ => 9) hW S3 Q5 Q7 Q8 P9 (lowInAt 0 7) (lowInAt 0 8)
      (highAAt 0 8) (vPrevAt 0 7) rfl (lowInAt_le 0 7) (lowInAt_le 0 8)
      hb7 hb8 hX3 hone h5 hcQ5 h7 hcQ7 hcrop hQ8ne h8 hw8 h9 hlate
  have hcS3b : exitCarry S3 0≤1 := exit_bound S3 0 (by decide) hbS3
  have hcS3 : exitCarry S3 0=0 := by omega
  have hlow : 7≤(p+exitCarry P 1)%10 := first_low_lower p (exitCarry P 1) hp hcP
  exact EightBulkPhaseThreeSevenOneObstruction.seven_low_zero_prefix_impossible
    P S1 S2 S3 ((p+1)/10) ((p+exitCarry P 1)%10) hlow hS1 hcS1 hS2 hS3seven hcS3

theorem returning_cap_eight_seventeen_fourteen_thirteen_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (p : Nat) (hp : p=8 ∨ p=17)
    (hroot : R 0=P++[p,14,13,6,11,10,5,5,5,1,4]) : False := by
  have hfull : word 0++R 0=(word 0++P)++[p,14,13,6,11,10,5,5,5,1,4] := by
    rw [hroot,List.append_assoc]
  exact returning_full_eight_seventeen_fourteen_thirteen_impossible
    k R hk h (word 0++P) p hp hfull

#print axioms returning_full_eight_seventeen_fourteen_thirteen_impossible
#print axioms returning_cap_eight_seventeen_fourteen_thirteen_impossible
end NeutralNineCap.EightBulkEightSeventeenFourteenThirteenExclusion
