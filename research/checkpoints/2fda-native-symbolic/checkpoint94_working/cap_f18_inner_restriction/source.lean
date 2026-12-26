import P196.NeutralNineCap.EightBulkThirteenFourteenNineInnerFourthZero
import P196.NeutralNineCap.EightBulkSixthNineNinthZero

/-! The same original F18 witness cannot have a last-nine fifth prefix.
The genuine inner window chain then retains only four source coefficients;
the original carry-zero alternative and every previous physical row remain. -/
namespace NeutralNineCap.EightBulkThirteenFourteenNineInnerFour
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem time_bounds (k t : Nat) (hk : 0<k) (ht : t<27) :
    t<304*k ∧ t+1<304*k := by omega

private theorem actual_edge27 (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (t : Nat) (ht : t<27) :
    Accept (rightFrameAt t) (word t++R t) (word (t+1)++R (t+1)) := by
  have hb := time_bounds k t hk ht
  have he := h t hb.1
  have hm : (t+1)%(304*k)=t+1 := Nat.mod_eq_of_lt hb.2
  simpa only [hm,existingEightTailWordNext] using he

private theorem bit (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem odd_window_prefix (P S : List Nat) (l k : Nat) :
    window (P++S) l 0 [k+exitCarry (P++S) l] [] [k] =
      aligned P l (exitCarry S.reverse 0)++oddTail S (exitCarry P l) k := by
  rw [odd_window,aligned_append,exit_append]
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left]
  simp only [oddTail,List.append_assoc,Nat.two_mul,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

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

private theorem aligned_last (U : List Nat) (m : Nat) :
    aligned (U++[m]) 0 0=
      aligned U 0 (m/10)++[(m+exitCarry U 0)%10+m%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

private theorem aligned_last_one (U : List Nat) (a : Nat) :
    aligned (U++[a]) 0 1=
      aligned U 0 ((a+1)/10)++[(a+exitCarry U 0)%10+(a+1)%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

private theorem image5 :
    oddTail [7,9,4,6,12,18,10,3,6,5,2] 1 5=
      [15,18,8,13,5,18,1,7,12,10,4,10] := rfl

private theorem actual_six_prefix
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (U5 U6 : List Nat) (hC5 : C 5=0)
    (h5 : X 5=U5++[7,9,4,6,12,18,10,3,6,5,2])
    (hU5one : exitCarry U5 0=1)
    (h6 : X 6=U6++[15,18,8,13,5,18,1,7,12,10,4]) :
    U6=aligned U5 0 0 := by
  have hs := odd_window_prefix U5 [7,9,4,6,12,18,10,3,6,5,2] (C 5) 5
  have hw := hW.window5
  rw [h5] at hw
  have hh := hs.symm.trans hw
  have hr : exitCarry [7,9,4,6,12,18,10,3,6,5,2].reverse 0=0 := rfl
  rw [hC5,hr,hU5one,image5] at hh
  have he :
      (aligned U5 0 0++[15,18,8,13,5,18,1,7,12,10,4])++[10]=
        (U6++[15,18,8,13,5,18,1,7,12,10,4])++[10] := by
    simpa only [h6,List.append_assoc,List.cons_append,List.nil_append] using hh
  exact (List.append_cancel_right (List.append_cancel_right he)).symm

private theorem nine_incoming (q : Nat) (hq : q≤1) (h : (9+q)/10=1) :
    q=1 := by omega

private theorem profile_fifth_not_nine
    (r : Nat) (R : Nat → List Nat) (C J : Nat → Nat)
    (hOpen : OpeningWindows (fun t => wordAt r t++R t) C J)
    (P4 U5 P7 P8 : List Nat)
    (h4 : wordAt r 4++R 4=P4++[9,17,1,3,3,9,9,1,11,4,10,10])
    (hzero4 : exitCarry P4 1=0)
    (h5 : wordAt r 5++R 5=U5++[7,9,4,6,12,18,10,3,6,5,2])
    (hC4 : C 4=1) (hC5 : C 5=0) (hC6 : C 6=1)
    (hLow7 : lowInAt r 7=0) (hLow8 : lowInAt r 8=1) (hLow9 : lowInAt r 9=0)
    (hprefix : EightBulkPhaseThreeNineEighteenCarryOne.PrefixProfile r R C P7 P8)
    (hrow8 : wordAt r 8++R 8=P8++[6,0,10,1,18,0,9,10,10])
    (hstep7 : Accept (rightFrameAtCut r 7) (wordAt r 7++R 7) (wordAt r 8++R 8))
    (hstep8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R 8) (wordAt r 9++R 9))
    (hstep9 : Accept (rightFrameAtCut r 9) (wordAt r 9++R 9) (wordAt r 10++R 10)) :
    ∀ K : List Nat, U5≠K++[9] := by
  intro K hK
  obtain ⟨Q4,V5,U6,U7,U8,V9,c4,A,B,a,
    hc4,_hbc4,h4p,h5p,hU5carry,hA,h6,h7,_hP7,hB,_hB9,_hB16,
    hP8,hcrop,ha,h9,hoptions,_h9one⟩ := hprefix
  have hQ4 : Q4=P4 := List.append_cancel_right (h4p.symm.trans h4)
  subst Q4
  have hc4zero : c4=0 := by
    simpa only [hC4,hzero4] using hc4
  have hV5row : wordAt r 5++R 5=
      V5++[7,9,4,6,12,18,10,3,6,5,2] := by
    simpa only [hc4zero,Nat.add_zero] using h5p
  have hV5 : V5=U5 := List.append_cancel_right (hV5row.symm.trans h5)
  subst V5
  have hU5one : exitCarry U5 0=1 := by
    simpa only [hC5] using hU5carry
  have hA15 : A=15 := by
    simpa only [hc4zero,Nat.mul_zero,Nat.add_zero] using hA
  have hrow6 : wordAt r 6++R 6=U6++[15,18,8,13,5,18,1,7,12,10,4] := by
    simpa only [hA15] using h6
  have hrow7 : wordAt r 7++R 7=U7++[15,17,12,9,14,10,8,10,4,5] := by
    simpa only [hA15] using h7
  have hU6row := actual_six_prefix (fun t => wordAt r t++R t) C J hOpen
    U5 U6 hC5 h5 hU5one hrow6
  have hKbounded : bounded K := fun x hx => hOpen.source_bounded 5 (by decide) x (by
    rw [h5,hK]
    exact List.mem_append_left _ (List.mem_append_left [9] hx))
  have hcK : exitCarry K 0≤1 := exit_bound K 0 (by decide) hKbounded
  have heK : (9+exitCarry K 0)/10=1 := by
    simpa only [hK,exit_append,exitCarry] using hU5one
  have hcKone := nine_incoming (exitCarry K 0) hcK heK
  have hU6split : U6=aligned K 0 0++[9] := by
    rw [hU6row,hK,aligned_last]
    simp only [hcKone,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hU7b : bounded U7 := fun x hx => hstep7.1 x (by
    rw [hrow7]
    exact List.mem_append_left _ hx)
  have h8 : wordAt r 8++R 8=U8++[B,16,6,0,10,1,18,0,9,10,10] := by
    simpa only [hP8,List.append_assoc,List.cons_append,List.nil_append] using hrow8
  have hU8b : bounded U8 := fun x hx => hstep8.1 x (by
    rw [h8]
    exact List.mem_append_left _ hx)
  have hV9b : bounded V9 := fun x hx => hstep9.1 x (by
    rw [h9]
    exact List.mem_append_left _ hx)
  have hBformula : B=30+exitCarry U7 0-19 := by
    simpa only [hA15,hLow7,Nat.reduceMul] using hB
  have hBnot : B≠9 := by omega
  change a=(if B=9 then 6+exitCarry U8 (lowInAt r 8) else B-2) at ha
  have ha' : a=B-2 := by simpa only [if_neg hBnot] using ha
  have hcrop' : aligned U7 0 1=[0]++U8 := by
    simpa only [hLow7] using hcrop
  have hw8 := existingEightAfterCropWindow8 r
    (wordAt r 8++R 8) (wordAt r 9++R 9) hstep8
  have hw8' : window (wordAt r 8++R 8) 1 0
      [4+exitCarry (wordAt r 8++R 8) 1] [highAAt r 8] []=
        (wordAt r 9++R 9)++[5] := by
    simpa only [hLow8] using hw8
  obtain ⟨_hc7,_hB11,ha9,hzero9⟩ :=
    EightBulkSixthNineNinthZero.sixth_nine_forces_ninth_zero
      (fun t => wordAt r t++R t) C J hOpen (aligned K 0 0)
      U6 U7 U8 V9 (highAAt r 8) B a hC6 hU6split hrow6 hrow7
      hU7b hU8b hV9b hcrop' hBformula ha' h8 h9 hw8'
  have hoptions' : EightBulkPhaseNineBeforeThirteenPredecessors.PredecessorOptions
      a (exitCarry V9 0) := by
    simpa only [hLow9] using hoptions
  rcases hoptions' with ⟨_ha9,hc9⟩|ha10|⟨ha14,_hc14⟩
  · exact (by decide : (0:Nat)≠1) (hzero9.symm.trans hc9)
  · exact (by decide : (9:Nat)≠10) (ha9.symm.trans ha10)
  · exact (by decide : (9:Nat)≠14) (ha9.symm.trans ha14)

private def innerA (s c : Nat) : Nat :=
  (((s+1)%10+c)%10)+((s+1)%10)%10

private def innerD (s c d : Nat) : Nat :=
  (innerA s c+d)/10+(innerA s c)%10

private def innerE (s c d e : Nat) : Nat :=
  (innerD s c d+e)%10+(innerD s c d+1)%10

private theorem bad_inner_last (s c d e f : Nat)
    (hs : s=11 ∨ s=13 ∨ s=17 ∨ s=18)
    (hc : c≤1) (hd : d≤1) (he : e≤1) (hf : f≤1)
    (hu0 : ((s+1)%10+c)/10=0)
    (hd0 : (innerD s c d+e)/10=0)
    (he0 : (innerE s c d e+f)/10=0) :
    innerE s c d e=9 := by
  rcases hs with rfl|rfl|rfl|rfl <;>
    rcases bit c hc with rfl|rfl <;> rcases bit d hd with rfl|rfl <;>
    rcases bit e he with rfl|rfl <;> rcases bit f hf with rfl|rfl
  all_goals simp_all [innerA,innerD,innerE]

private theorem other_four (s : Nat)
    (hs : s=9 ∨ s=10 ∨ s=11 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=17 ∨ s=18)
    (hn : ¬ (s=9 ∨ s=10 ∨ s=14 ∨ s=15)) :
    s=11 ∨ s=13 ∨ s=17 ∨ s=18 := by omega

private theorem inner_four
    (V S U K D E F : List Nat) (s J : Nat)
    (hs : s=9 ∨ s=10 ∨ s=11 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=17 ∨ s=18)
    (hSsplit : S=V++[s])
    (hU : bounded U) (hK : bounded K) (hD : bounded D) (hE : bounded E)
    (hUrow : U=window S 1 1 [0] [J] []) (hUzero : exitCarry U 0=0)
    (hKrow : K=aligned U 0 0)
    (hDrow : D=window K 1 0 [exitCarry K 1] [J] []) (hDzero : exitCarry D 0=0)
    (hErow : E=aligned D 0 1) (hEzero : exitCarry E 1=0)
    (hFrow : F=window E 1 1 [(9+exitCarry E 1)%10] [J] [])
    (hnot9 : ∀ M : List Nat, F≠M++[9]) :
    s=9 ∨ s=10 ∨ s=14 ∨ s=15 := by
  apply Classical.byContradiction
  intro hn
  have hbad := other_four s hs hn
  let U0 := window V 1 ((s+1)/10) [(s+exitCarry V 1)%10] [J] []
  let u := (s+1)%10
  have hUsplit : U=U0++[u] := by
    rw [hUrow,hSsplit,padded_window_append]
    simp only [Nat.zero_add,U0,u]
  have hU0 : bounded U0 := fun x hx => hU x (by
    rw [hUsplit]
    exact List.mem_append_left [u] hx)
  let cU := exitCarry U0 0
  have hcU : cU≤1 := exit_bound U0 0 (by decide) hU0
  have hUcarry : (u+cU)/10=0 := by
    simpa only [hUsplit,exit_append,exitCarry] using hUzero
  let K0 := aligned U0 0 (u/10)
  let a := (u+cU)%10+u%10
  have hKsplit : K=K0++[a] := by
    rw [hKrow,hUsplit,aligned_last]
  have hK0 : bounded K0 := fun x hx => hK x (by
    rw [hKsplit]
    exact List.mem_append_left [a] hx)
  let cK := exitCarry K0 1
  have hcK : cK≤1 := exit_bound K0 1 (by decide) hK0
  have hKcarry : exitCarry K 1=(a+cK)/10 := by
    simp only [hKsplit,exit_append,exitCarry]
  let D0 := window K0 1 (a/10) [(a+exitCarry K0 1)%10] [J] []
  let d := (a+cK)/10+a%10
  have hDsplit : D=D0++[d] := by
    rw [hDrow,hKcarry,hKsplit,padded_window_append]
    simp only [Nat.add_zero,D0,d,cK]
  have hD0 : bounded D0 := fun x hx => hD x (by
    rw [hDsplit]
    exact List.mem_append_left [d] hx)
  let cD := exitCarry D0 0
  have hcD : cD≤1 := exit_bound D0 0 (by decide) hD0
  have hDcarry : (d+cD)/10=0 := by
    simpa only [hDsplit,exit_append,exitCarry] using hDzero
  let E0 := aligned D0 0 ((d+1)/10)
  let p := (d+cD)%10+(d+1)%10
  have hEsplit : E=E0++[p] := by
    rw [hErow,hDsplit,aligned_last_one]
  have hE0 : bounded E0 := fun x hx => hE x (by
    rw [hEsplit]
    exact List.mem_append_left [p] hx)
  let cE := exitCarry E0 1
  have hcE : cE≤1 := exit_bound E0 1 (by decide) hE0
  have hEcarry : (p+cE)/10=0 := by
    simpa only [hEsplit,exit_append,exitCarry] using hEzero
  have hp9 : p=9 :=
    bad_inner_last s cU cK cD cE hbad hcU hcK hcD hcE hUcarry hDcarry hEcarry
  let F0 := window E0 1 1 [(9+exitCarry E0 1)%10] [J] []
  have hFsplit : F=F0++[9] := by
    rw [hFrow,hEzero,hEsplit,padded_window_append]
    simp only [hp9,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero,F0]
  exact hnot9 F0 hFsplit

def InnerOptions (R : Nat → List Nat) (T : List Nat) : Prop :=
  exitCarry T 1=0 ∨
    ∃ S D P4 U5 V : List Nat, ∃ s : Nat,
      T=S++[9] ∧ exitCarry S 1=1 ∧ S=V++[s] ∧
      (s=9 ∨ s=10 ∨ s=14 ∨ s=15) ∧
      word 3++R 3=D++[9,18,10,1,1,9,14,10,5,2,5,5] ∧ exitCarry D 0=0 ∧
      word 4++R 4=P4++[9,17,1,3,3,9,9,1,11,4,10,10] ∧ exitCarry P4 1=0 ∧
      word 5++R 5=U5++[7,9,4,6,12,18,10,3,6,5,2] ∧ exitCarry U5 0=1 ∧
      (∀ M : List Nat, U5≠M++[9]) ∧ EightBulkNineInnerActualOpening.InnerWindows S D P4 U5

def RootProfile (R : Nat → List Nat) (Q : List Nat) : Prop :=
  EightBulkThirteenFourteenNineInnerFourthZero.RootProfile R Q ∧
    ∃ T : List Nat, Q=T++[9] ∧ InnerOptions R T

theorem returning_full_fourteen_fourteen_nine_inner_four
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (P : List Nat)
    (hroot : word 0++R 0=P++[14,14,13,6,11,10,5,5,5,1,4])
    (hzero : exitCarry (window P 1 1 [(14+exitCarry P 1)%10] [9] []) 0=0) :
    ∃ Q : List Nat, P=Q++[13] ∧ RootProfile R Q := by
  obtain ⟨Q,hP,hprofile⟩ :=
    EightBulkThirteenFourteenNineInnerFourthZero.returning_full_fourteen_fourteen_nine_inner_fourth_zero
      k R hk h P hroot hzero
  obtain ⟨T,hQsplit,hoptions⟩ := hprofile.2
  obtain ⟨T0,hQsplit0,hcarryOptions⟩ := hprofile.1.1.2
  have hT0 : T0=T := List.append_cancel_right (hQsplit0.symm.trans hQsplit)
  rw [hT0] at hcarryOptions
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hOpen : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hOpenCut : OpeningWindows (fun t => wordAt 0 t++R t) C (fun _ => 9) := by
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using hOpen
  have hstep7 : Accept (rightFrameAtCut 0 7) (wordAt 0 7++R 7) (wordAt 0 8++R 8) := by
    simpa only [right_frame_time,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using
      actual_edge27 k R hk h 7 (by decide)
  have hstep8 : Accept (rightFrameAtCut 0 8) (wordAt 0 8++R 8) (wordAt 0 9++R 9) := by
    simpa only [right_frame_time,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using
      actual_edge27 k R hk h 8 (by decide)
  have hstep9 : Accept (rightFrameAtCut 0 9) (wordAt 0 9++R 9) (wordAt 0 10++R 10) := by
    simpa only [right_frame_time,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using
      actual_edge27 k R hk h 9 (by decide)
  have hnew : InnerOptions R T := by
    rcases hoptions with h0|⟨S,D,P4,U5,V,s,hT,hSone,hSsplit,hs,h3,hDzero,h4,hzero4,h5,hU5one,hInner⟩
    · exact Or.inl h0
    · have hTone : exitCarry T 1=1 := by
        simp only [hT,exit_append,exitCarry,hSone,Nat.reduceAdd,Nat.reduceDiv]
      have hPrefix : ∃ P7 P8 : List Nat,
          word 8++R 8=P8++[6,0,10,1,18,0,9,10,10] ∧
          EightBulkPhaseThreeNineEighteenCarryOne.PrefixProfile 0 R C P7 P8 := by
        rcases hcarryOptions with hTzero|⟨_S0,_D0,P7,P8,_hT,_hSone,_h3,_hDzero,
          _h7,_hcrop,h8,hprefix⟩
        · exact False.elim ((by decide : (0:Nat)≠1) (hTzero.symm.trans hTone))
        · exact ⟨P7,P8,h8,hprefix⟩
      obtain ⟨P7,P8,hrow8,hprefix⟩ := hPrefix
      have h4cut : wordAt 0 4++R 4=P4++[9,17,1,3,3,9,9,1,11,4,10,10] := by
        simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h4
      have h5cut : wordAt 0 5++R 5=U5++[7,9,4,6,12,18,10,3,6,5,2] := by
        simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h5
      have h8cut : wordAt 0 8++R 8=P8++[6,0,10,1,18,0,9,10,10] := by
        simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using hrow8
      have hnot9 := profile_fifth_not_nine 0 R C (fun _ => 9) hOpenCut
        P4 U5 P7 P8 h4cut hzero4 h5cut (by rfl) (by rfl) (by rfl)
        (by rfl) (by rfl) (by rfl) hprefix h8cut hstep7 hstep8 hstep9
      have hDb : bounded D := fun x hx => hOpen.source_bounded 3 (by decide) x (by
        change x∈word 3++R 3
        rw [h3]
        exact List.mem_append_left _ hx)
      have hP4b : bounded P4 := fun x hx => hOpen.source_bounded 4 (by decide) x (by
        change x∈word 4++R 4
        rw [h4]
        exact List.mem_append_left _ hx)
      have hInnerCopy := hInner
      obtain ⟨U,K,hUb,hKb,hUrow,hUzero,hKrow,hDrow,hP4row,hU5row⟩ := hInnerCopy
      have hsFour := inner_four V S U K D P4 U5 s 9 hs hSsplit
        hUb hKb hDb hP4b hUrow hUzero hKrow hDrow hDzero hP4row hzero4 hU5row hnot9
      exact Or.inr ⟨S,D,P4,U5,V,s,hT,hSone,hSsplit,hsFour,h3,hDzero,h4,hzero4,
        h5,hU5one,hnot9,hInner⟩
  exact ⟨Q,hP,hprofile,T,hQsplit,hnew⟩

theorem returning_cap_fourteen_fourteen_nine_inner_four
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (P : List Nat)
    (hroot : R 0=P++[14,14,13,6,11,10,5,5,5,1,4])
    (hzero : exitCarry (window (word 0++P) 1 1
      [(14+exitCarry (word 0++P) 1)%10] [9] []) 0=0) :
    ∃ Q : List Nat, word 0++P=Q++[13] ∧ RootProfile R Q := by
  exact returning_full_fourteen_fourteen_nine_inner_four k R hk h (word 0++P)
    (by simpa only [List.append_assoc] using congrArg (word 0++·) hroot) hzero

#print axioms returning_full_fourteen_fourteen_nine_inner_four
#print axioms returning_cap_fourteen_fourteen_nine_inner_four
end NeutralNineCap.EightBulkThirteenFourteenNineInnerFour
