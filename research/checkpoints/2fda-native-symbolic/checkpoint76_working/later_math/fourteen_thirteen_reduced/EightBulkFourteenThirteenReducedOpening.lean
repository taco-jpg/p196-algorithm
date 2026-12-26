import P196.NeutralNineCap.EightBulkFourThirteenFourteenThirteenExclusion
import P196.NeutralNineCap.EightBulkPhaseThreeThreeFiveOneObstruction

/-! The genuine original(14,13) profile excludes predecessors4/13 and6/15.
For7/16 only the actual phase1 inner carry1 alternative survives. All
retained rows and prefix witnesses are those of the original return. -/
namespace NeutralNineCap.EightBulkFourteenThirteenReducedOpening
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def OriginalCarryCases (p c1 : Nat) : Prop :=
  (p=5 ∨ p=14) ∨
  ((p=7 ∨ p=16) ∧ c1=1) ∨
  ((p=8 ∨ p=17) ∧ c1=0) ∨
  (p=18 ∧ c1=1)

def OpeningCases (A c1 E c3 : Nat) : Prop :=
  (A=10 ∧ c1=0 ∧ E=1 ∧ c3=1) ∨
  (A=10 ∧ c1=1 ∧ E=2) ∨
  (A=12 ∧ c1=1 ∧ E=6) ∨
  (A=13 ∧ c1=0 ∧ E=7) ∨
  (A=14 ∧ c1=1 ∧ E=1 ∧ c3=1)

def InnerProfile (X : Nat → List Nat) (C : Nat → Nat)
    (P U1 U2 T Q5 Q7 : List Nat) : Prop :=
  ∃ Q S1 S2 S3 : List Nat, ∃ p A B E : Nat,
    P=Q++[p] ∧ bounded Q ∧ OriginalCarryCases p (exitCarry S1 0) ∧
    U1=S1++[A] ∧
    A=4+(p+exitCarry Q 1)/10+(p+1)%10 ∧
    S1=window Q 1 ((p+1)/10) [(p+exitCarry Q 1)%10] [9] [] ∧
    U2=S2++[B] ∧ B=(A+exitCarry S1 0)%10+(A+1)%10 ∧
    S2=aligned S1 0 1 ∧
    T=S3++[E] ∧ E=(B+exitCarry S2 1)/10+B%10 ∧
    S3=window S2 1 (B/10) [(B+exitCarry S2 1)%10] [9] [] ∧
    OpeningCases A (exitCarry S1 0) E (exitCarry S3 0) ∧
    EightBulkPhaseThreeOneSmallPredecessors.PrefixProfile X C S3 Q5 Q7 E

def RootProfile (R : Nat → List Nat) (P : List Nat) : Prop :=
  ∃ U1 U2 T Q5 Q7 Q8 P9 : List Nat,
    word 1++R 1=U1++[9,10,8,3,6,10,10,6,5] ∧ exitCarry U1 0=1 ∧
    U1=window P 1 1 [4+exitCarry P 1] [9] [] ∧
    word 2++R 2=U2++[0,1,17,6,13,1,1,13,10] ∧ U2=aligned U1 0 1 ∧
    word 3++R 3=T++[1,9,14,10,5,2,5,5] ∧ exitCarry T 0=0 ∧
    T=window U2 1 0 [exitCarry U2 1] [9] [] ∧
    word 5++R 5=Q5++[12,18,10,3,6,5,2] ∧ exitCarry Q5 0=0 ∧
    word 7++R 7=Q7++[14,10,8,10,4,5] ∧ exitCarry Q7 (lowInAt 0 7)=1 ∧
    word 8++R 8=Q8++[10,1,18,0,9,10,10] ∧
    word 9++R 9=P9++[2,10,9,10,0,2] ∧ exitCarry P9 (lowInAt 0 9)=0 ∧
    InnerProfile (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0)
      P U1 U2 T Q5 Q7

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
    EightBulkPhaseThreeThreeFiveOneObstruction.LateOptions x := by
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
        P9=V9++[x] ∧ EightBulkPhaseThreeThreeFiveOneObstruction.LateOptions x := by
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

private theorem bit (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem padded_window_append (S : List Nat) (t h low J : Nat) :
    window (S++[t]) 1 h [low] [J] [] =
      window S 1 ((t+h)/10) [(t+exitCarry S 1)%10] [J] []++
        [low+(t+h)%10] := by
  have hlo : digits (S++[t]) 1=digits S 1++[(t+exitCarry S 1)%10] := by
    simp [digits_append,digits]
  have hhi : (digits (S++[t]).reverse h).reverse=
      (digits S.reverse ((t+h)/10)).reverse++[(t+h)%10] := by
    simp [List.reverse_append,digits_append,digits,exitCarry]
  unfold window
  rw [hlo,hhi]
  simp only [List.append_nil]
  have hz := List.zipWith_append (f := fun x y : Nat => x+y)
    (l₁ := digits S 1++[(t+exitCarry S 1)%10])
    (l₂ := [J]++(digits S.reverse ((t+h)/10)).reverse)
    (l₁' := [low]) (l₂' := [(t+h)%10]) (by simp [digits_length])
  simpa only [List.append_assoc,List.cons_append,List.nil_append,
    List.zipWith_cons_cons,List.zipWith_nil_left] using hz

private theorem window_last_lower (Y : List Nat) (h low J : Nat) :
    ∃ S : List Nat, ∃ n : Nat,
      window Y 1 h [low] [J] []=S++[n] ∧ low≤n := by
  rcases List.eq_nil_or_concat Y with hy|⟨S,s,hY⟩
  · rw [hy]
    exact ⟨[],low+J,rfl,by omega⟩
  · rw [List.concat_eq_append] at hY
    let V := window S 1 ((s+h)/10) [(s+exitCarry S 1)%10] [J] []
    refine ⟨V,low+(s+h)%10,?_,by omega⟩
    rw [hY]
    exact padded_window_append S s h low J

private theorem first_nine_original (p c : Nat) (hc : c≤1)
    (hp : EightBulkFourteenThirteenZeroPredecessors.OriginalOptions p)
    (hA : 4+(p+c)/10+(p+1)%10=9) : p=4 ∨ p=13 := by
  have hps : p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨
      p=13 ∨ p=14 ∨ p=15 ∨ p=16 ∨ p=17 ∨ p=18 := by
    rcases hp with hp|hp <;> omega
  rcases hps with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit c hc with rfl|rfl <;> simp_all

private theorem original_carry_cases (p c c1 E c3 : Nat) (hc : c≤1)
    (hp : EightBulkFourteenThirteenZeroPredecessors.OriginalOptions p)
    (ho : OpeningCases (4+(p+c)/10+(p+1)%10) c1 E c3) :
    OriginalCarryCases p c1 := by
  have hps : p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨
      p=13 ∨ p=14 ∨ p=15 ∨ p=16 ∨ p=17 ∨ p=18 := by
    rcases hp with hp|hp <;> omega
  rcases hps with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit c hc with rfl|rfl <;> simp_all [OpeningCases,OriginalCarryCases]

private theorem low_prefix_impossible
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (S2 S3 Q5 Q7 Q8 P9 : List Nat) (a l7 l8 J8 v : Nat)
    (ha : a=3 ∨ a=5) (hbS2 : bounded S2)
    (hS3 : S3=window S2 1 (a/10) [(a+exitCarry S2 1)%10] [9] [])
    (hl7 : l7≤1) (hl8 : l8≤1) (hb7 : bounded (X 7)) (hb8 : bounded (X 8))
    (hrow3 : X 3=S3++[a,1,9,14,10,5,2,5,5]) (hcS3 : exitCarry S3 (C 3)=0)
    (hrow5 : X 5=Q5++[12,18,10,3,6,5,2]) (hcQ5 : exitCarry Q5 (C 5)=0)
    (hrow7 : X 7=Q7++[14,10,8,10,4,5]) (hcarry7 : exitCarry Q7 l7=1)
    (hcrop : aligned Q7 l7 1=[v]++Q8) (hQ8ne : Q8≠[])
    (hrow8 : X 8=Q8++[10,1,18,0,9,10,10])
    (hwindow8 : window (X 8) l8 0 [4+exitCarry (X 8) l8] [J8] []=X 9++[5])
    (hrow9 : X 9=P9++[2,10,9,10,0,2])
    (hlate : ∃ V9 : List Nat, ∃ x : Nat,
      P9=V9++[x] ∧ EightBulkPhaseThreeThreeFiveOneObstruction.LateOptions x) : False := by
  have hc2 : exitCarry S2 1≤1 := exit_bound S2 1 (by decide) hbS2
  have ha5 : a≤5 := by rcases ha with h|h <;> omega
  have hsmall : a+exitCarry S2 1<10 := by omega
  have hmod : (a+exitCarry S2 1)%10=a+exitCarry S2 1 := Nat.mod_eq_of_lt hsmall
  obtain ⟨V,m,hwindow,hm⟩ := window_last_lower S2 (a/10) ((a+exitCarry S2 1)%10) 9
  have hsplit : S3=V++[m] := hS3.trans hwindow
  have hma : a≤m := by rw [hmod] at hm; omega
  exact EightBulkPhaseThreeThreeFiveOneObstruction.phase3_three_five_one_low_impossible
    X C J hW S3 Q5 Q7 Q8 P9 a l7 l8 J8 v ha hl7 hl8 hb7 hb8 hrow3 hcS3
    ⟨V,m,hsplit,hma⟩ hrow5 hcQ5 hrow7 hcarry7 hcrop hQ8ne hrow8 hwindow8 hrow9 hlate

theorem returning_full_fourteen_thirteen_reduced_opening
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[14,13,6,11,10,5,5,5,1,4]) :
    RootProfile R P := by
  obtain ⟨U1,U2,T,Q5,Q7,Q8,P9,h1,hcU1,hU1,h2,hU2,h3,hcT,hT,
    h5,hcQ5,h7,hcQ7,h8,h9,hcP9,hinner⟩ :=
    EightBulkFourteenThirteenZeroPredecessors.returning_full_fourteen_thirteen_zero_predecessors
      k R hk h P hroot
  obtain ⟨Q,S1,S2,S3,p,A,B,E,hPsplit,hQb,hpopts,hU1split,hAeq,hS1,
    hU2split,hBeq,hS2,hTsplit,hEeq,hS3,hcases,hphase3⟩ := hinner
  have hcQ : exitCarry Q 1≤1 := exit_bound Q 1 (by decide) hQb
  have hrootExtended : word 0++R 0=Q++[p,14,13,6,11,10,5,5,5,1,4] := by
    simpa only [hPsplit,List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hAnot9 : A≠9 := by
    intro hA9
    have hp : p=4 ∨ p=13 :=
      first_nine_original p (exitCarry Q 1) hcQ hpopts (hAeq.symm.trans hA9)
    exact EightBulkFourThirteenFourteenThirteenExclusion.returning_full_four_thirteen_fourteen_thirteen_impossible
      k R hk h Q p hp hrootExtended
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hX2 : X 2=S2++[B,0,1,17,6,13,1,1,13,10] := by
    simpa only [X,hU2split,List.append_assoc,List.cons_append,List.nil_append] using h2
  have hX3 : X 3=S3++[E,1,9,14,10,5,2,5,5] := by
    simpa only [X,hTsplit,List.append_assoc,List.cons_append,List.nil_append] using h3
  have hbS2 : bounded S2 := bounded_prefix (X 2) S2
    [B,0,1,17,6,13,1,1,13,10] (hW.source_bounded 2 (by decide)) hX2
  have hroot6 : word 0++R 0=(P++[14,13])++[6,11,10,5,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨hcrop,hlate⟩ := genuine_crop_and_late k R hk h (P++[14,13])
    Q7 Q8 P9 hroot6 h7 h8 h9
  have he7 := actual_edge27 k R hk h 7 (by decide)
  have he8 := actual_edge27 k R hk h 8 (by decide)
  have hb7 : bounded (X 7) := he7.1
  have hb8 : bounded (X 8) := he8.1
  have he8cut : Accept (rightFrameAtCut 0 8) (X 8) (X 9) := by
    simpa only [right_frame_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero,X] using he8
  have hw8 := existingEightAfterCropWindow8 0 (X 8) (X 9) he8cut
  have hQ8ne : Q8≠[] := eighth_prefix_nonempty (R 8) Q8 h8
  have hno : (E=3 ∨ E=5) → exitCarry S3 0=0 → B=E → False := by
    intro ha hcS3 hBE
    have hwin : S3=window S2 1 (E/10) [(E+exitCarry S2 1)%10] [9] [] := by
      simpa only [hBE] using hS3
    exact low_prefix_impossible X C (fun _ => 9) hW S2 S3 Q5 Q7 Q8 P9 E
      (lowInAt 0 7) (lowInAt 0 8) (highAAt 0 8) (vPrevAt 0 7) ha hbS2 hwin
      (lowInAt_le 0 7) (lowInAt_le 0 8) hb7 hb8 hX3 hcS3 h5 hcQ5 h7 hcQ7
      hcrop hQ8ne h8 hw8 h9 hlate
  have hnew : OpeningCases A (exitCarry S1 0) E (exitCarry S3 0) := by
    rcases hcases with hcase|hcase|hcase|hcase|hcase|hcase|hcase|hcase
    · exact False.elim (hAnot9 hcase.1)
    · exact Or.inl hcase
    · exact Or.inr (Or.inl hcase)
    · obtain ⟨hA11,hc1,hE3,hc3⟩ := hcase
      have hBE : B=E := by
        simpa only [hA11,hc1,hE3,Nat.reduceAdd,Nat.reduceMod] using hBeq
      exact False.elim (hno (Or.inl hE3) hc3 hBE)
    · obtain ⟨hA12,hc1,hE5,hc3⟩ := hcase
      have hBE : B=E := by
        simpa only [hA12,hc1,hE5,Nat.reduceAdd,Nat.reduceMod] using hBeq
      exact False.elim (hno (Or.inr hE5) hc3 hBE)
    · exact Or.inr (Or.inr (Or.inl hcase))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hcase)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hcase)))
  have hpnew : OriginalCarryCases p (exitCarry S1 0) :=
    original_carry_cases p (exitCarry Q 1) (exitCarry S1 0) E (exitCarry S3 0)
      hcQ hpopts (by simpa only [hAeq] using hnew)
  have hnewInner : InnerProfile X C P U1 U2 T Q5 Q7 :=
    ⟨Q,S1,S2,S3,p,A,B,E,hPsplit,hQb,hpnew,hU1split,hAeq,hS1,
      hU2split,hBeq,hS2,hTsplit,hEeq,hS3,hnew,hphase3⟩
  exact ⟨U1,U2,T,Q5,Q7,Q8,P9,h1,hcU1,hU1,h2,hU2,h3,hcT,hT,h5,hcQ5,
    h7,hcQ7,h8,h9,hcP9,hnewInner⟩

theorem returning_cap_fourteen_thirteen_reduced_opening
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[14,13,6,11,10,5,5,5,1,4]) :
    RootProfile R (word 0++P) := by
  have hfull : word 0++R 0=(word 0++P)++[14,13,6,11,10,5,5,5,1,4] := by
    rw [hroot,List.append_assoc]
  exact returning_full_fourteen_thirteen_reduced_opening k R hk h (word 0++P) hfull

#print axioms returning_full_fourteen_thirteen_reduced_opening
#print axioms returning_cap_fourteen_thirteen_reduced_opening
end NeutralNineCap.EightBulkFourteenThirteenReducedOpening
