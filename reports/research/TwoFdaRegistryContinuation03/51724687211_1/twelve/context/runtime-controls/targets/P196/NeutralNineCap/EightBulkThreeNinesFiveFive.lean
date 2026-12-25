import Lean.PrivateName
import P196.NeutralNineCap.EightBulkSixSixCorridor
import P196.NeutralNineCap.EightBulkNineFiveFive

/-! The retained eight-cell collar supplies a predecessor before the
seven-cell suffix. Its actual opening prefixes conflict with the
same phase6 prefix exit forced by SixSixCorridor. -/
namespace NeutralNineCap.EightBulkThreeNinesFiveFive
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingThreeNinesPrefixBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkNineFiveFive
    `NeutralNineCap.EightBulkNineFiveFive.prefix_bound))

private theorem image0 (z c : Nat) (hz : z≤9) (hc : (z+c)/10=0) :
    evenTail [z,9,9,9,5,5,1,4] c 1 0=[9+z,18,18,14,10,6,5,5] := by
  have hm : z%10=z := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hc,hm]

private theorem image1 (z c : Nat) (hz : z≤9) (hc : c≤1) :
    oddTail [9+z,18,18,14,10,6,5] c 5=
      [(9+z+c)%10+z,17+(9+z+c)/10,18,10,1,13,10,10] := by
  have hq : (9+z+c)/10≤1 := by omega
  have hd : (18+(9+z+c)/10)/10=1 := by omega
  have hm : (18+(9+z+c)/10)%10=8+(9+z+c)/10 := by omega
  have hzmod : (9+z+1)%10=z := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,hzmod] <;> omega

private theorem image2 (L q c : Nat) (hL : L≤18) (hq : q≤1) (hc : c≤1) :
    evenTail [L,17+q,18,10,1,13,10] c 1 0=
      [7+q+(L+c)/10+(L+1)%10,17+q,10,2,5,5,2] := by
  have hp : (L+c)/10≤1 := by omega
  have hd : (17+q+(L+c)/10)/10=1 := by omega
  have hm : (17+q+(L+c)/10)%10=7+q+(L+c)/10 := by omega
  have hd' : (17+q+1)/10=1 := by omega
  have hm' : (17+q+1)%10=8+q := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hd',hm'] <;> omega

private theorem image3 (M q c : Nat) (hM : M≤18) (hq : q≤1) (hc : c≤1) :
    oddTail [M,17+q,10,2,5,5] c 2=
      [(M+c)%10+(M+1)%10,15+2*q+(M+c)/10,1,5,10,10,4] := by
  have hp : (M+c)/10≤1 := by omega
  have hd : (17+q+(M+c)/10)/10=1 := by omega
  have hm : (17+q+(M+c)/10)%10=7+q+(M+c)/10 := by omega
  have hd' : (17+q+1)/10=1 := by omega
  have hm' : (17+q+1)%10=8+q := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,hd',hm'] <;> omega

private theorem image4 (N u c : Nat)
    (hN : N≤18) (hu : 15≤u ∧ u≤18) (hc : c≤1) :
    evenTail [N,u,1,5,10,10] c 0 4=
      [u-10+(N+c)/10+(N+1)%10,u-8,6,6,2,5] := by
  have hp : (N+c)/10≤1 := by omega
  have hd : (u+(N+c)/10)/10=1 := by omega
  have hm : (u+(N+c)/10)%10=u-10+(N+c)/10 := by omega
  have huq : u/10=1 := by omega
  have hum : u%10=u-10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm,huq,hum] <;> omega

private theorem image5 (F c : Nat) (hF : F=16 ∨ F=17) (hc : c≤1) :
    oddTail [F,9,6,6,2] c 5=
      [(F+c)%10+F%10,9,13,12,4,10] := by
  have hd : (F+c)/10=1 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd]

private theorem prefix_selection
    (L c2 c3 c4 e5 M N F : Nat)
    (hL : L≤18) (hc2 : c2≤1) (hc3 : c3≤1)
    (hc4 : c4≤1) (he5 : e5≤1)
    (hM : M=8+(L+c2)/10+(L+1)%10)
    (hMexit : (M+c3)/10=0)
    (hN : N=(M+c3)%10+(M+1)%10)
    (hF : F=7+(N+c4)/10+(N+1)%10)
    (hFexit : (F+e5)/10=1) : F=16 ∨ F=17 := by
  have hM9 : M≤9 := by omega
  have hLopt : L=0 ∨ L=9 := by
    by_cases hlo : L<9
    · have hd : (L+c2)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : (L+1)%10=L+1 := Nat.mod_eq_of_lt (by omega)
      exact Or.inl (by omega)
    · by_cases heq : L=9
      · exact Or.inr heq
      · have hd : (L+c2)/10=1 := by omega
        have hm : (L+1)%10=L-9 := by omega
        omega
  have hMne : M≠9 := by
    intro h9
    have hc30 : c3=0 := by omega
    have hm : (M+c3)%10=9 := by omega
    have hm' : (M+1)%10=0 := by omega
    have hN9 : N=9 := by omega
    have hd : (N+c4)/10=c4 := by omega
    have hn : (N+1)%10=0 := by omega
    omega
  have hL9 : L=9 := by
    rcases hLopt with h0|h9
    · have hd : (L+c2)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : (L+1)%10=1 := by omega
      have hh : M=9 := by omega
      exact False.elim (hMne hh)
    · exact h9
  have hq : (L+c2)/10=c2 := by omega
  have hr : (L+1)%10=0 := by omega
  have hc20 : c2=0 := by omega
  have hM8 : M=8 := by omega
  have hm : (M+c3)%10=8+c3 := by omega
  have hm' : (M+1)%10=9 := by omega
  have hNval : N=17+c3 := by omega
  have hd : (N+c4)/10=1 := by omega
  have hn : (N+1)%10=N-9 := by omega
  omega

private theorem image5_first_ge_twelve (F c : Nat)
    (hF : F=16 ∨ F=17) (hc : c≤1) :
    12≤(F+c)%10+F%10 := by
  have hm : F%10=F-10 := by omega
  have hm' : (F+c)%10=F+c-10 := by omega
  omega

private theorem large_first_exit_nonzero (E c : Nat) (hE : 12≤E) :
    (E+c)/10≠0 := by omega

/-- The earlier root predecessor is supplied by the complete bulk8.
Three consecutive nines before[5,5,1,4] contradict the same phase6
prefix carry reached from the actual opening windows. -/
theorem returning_full_not_three_nines_five_five_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : word 0++R 0=P0++[9,9,9,5,5,1,4]) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hs : word 0++R 0=(P0++[9,9])++[9,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hz := EightBulkNineFiveFive.returning_full_nine_five_five_prefix_zero
    k R hk h (P0++[9,9]) hs
  have hP0b : exitCarry P0 1≤1 := by
    exact existingThreeNinesPrefixBound X C _ hW 0 (by decide) P0 _ hroot
  have h9 : (9+exitCarry P0 1)/10=exitCarry P0 1 := by omega
  have hP0 : exitCarry P0 1=0 := by
    simpa only [exit_append,exitCarry,h9] using hz
  have hne : P0≠[] := by
    intro hnil
    have hl := congrArg List.length hroot
    have hbulk : (word 0).length=8 := by rfl
    simp only [hnil,List.length_append,hbulk,List.length_cons,List.length_nil] at hl
    omega
  rcases List.eq_nil_or_concat P0 with hnil|⟨P,z,hPz⟩
  · exact False.elim (hne hnil)
  · rw [List.concat_eq_append] at hPz
    have h0 : X 0=P++[z,9,9,9,5,5,1,4] := by
      simpa only [hPz,List.append_assoc,List.singleton_append] using hroot
    let c0 := exitCarry P (C 0)
    have hzq : (z+c0)/10=0 := by
      simpa only [hPz,exit_append,exitCarry] using hP0
    have hz9 : z≤9 := by omega
    obtain ⟨P1,hw0⟩ := even_window_split P [9,9,9,5,5,1,4] z (C 0) 1 0 9
    have h1 : X 1=P1++[9+z,18,18,14,10,6,5] := by
      have he := hw0.symm.trans (by simpa only [h0,Nat.zero_add] using hW.window0)
      change P1++evenTail [z,9,9,9,5,5,1,4] c0 1 0=X 1++[5] at he
      rw [image0 z c0 hz9 hzq] at he
      have hh : (P1++[9+z,18,18,14,10,6,5])++[5]=X 1++[5] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    let c1 := exitCarry P1 (C 1)
    have hc1 : c1≤1 := existingThreeNinesPrefixBound X C _ hW 1 (by decide) P1 _ h1
    let q1 := (9+z+c1)/10
    let L := (9+z+c1)%10+z
    have hq1 : q1≤1 := by dsimp only [q1]; omega
    obtain ⟨P2,hw1⟩ := odd_window_split P1 [9+z,18,18,14,10,6,5] (C 1) 5
    have h2 : X 2=P2++[L,17+q1,18,10,1,13,10] := by
      have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
      change P2++oddTail [9+z,18,18,14,10,6,5] c1 5=X 2++[10] at he
      rw [image1 z c1 hz9 hc1] at he
      have hh : (P2++[L,17+q1,18,10,1,13,10])++[10]=X 2++[10] := by
        simpa only [L,q1,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hL : L≤18 := hW.source_bounded 2 (by decide) L (by rw [h2]; simp)
    let c2 := exitCarry P2 (C 2)
    have hc2 : c2≤1 := existingThreeNinesPrefixBound X C _ hW 2 (by decide) P2 _ h2
    let M := 7+q1+(L+c2)/10+(L+1)%10
    obtain ⟨P3,hw2⟩ := even_window_split P2 [17+q1,18,10,1,13,10]
      L (C 2) 1 0 9
    have h3 : X 3=P3++[M,17+q1,10,2,5,5] := by
      have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
      change P3++evenTail [L,17+q1,18,10,1,13,10] c2 1 0=X 3++[2] at he
      rw [image2 L q1 c2 hL hq1 hc2] at he
      have hh : (P3++[M,17+q1,10,2,5,5])++[2]=X 3++[2] := by
        simpa only [M,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hM : M≤18 := hW.source_bounded 3 (by decide) M (by rw [h3]; simp)
    let c3 := exitCarry P3 (C 3)
    have hc3 : c3≤1 := existingThreeNinesPrefixBound X C _ hW 3 (by decide) P3 _ h3
    let p3 := (M+c3)/10
    let N := (M+c3)%10+(M+1)%10
    let u := 15+2*q1+p3
    have hp3 : p3≤1 := by dsimp only [p3]; omega
    have hu : 15≤u ∧ u≤18 := by dsimp only [u]; omega
    obtain ⟨P4,hw3⟩ := odd_window_split P3 [M,17+q1,10,2,5,5] (C 3) 2
    have h4 : X 4=P4++[N,u,1,5,10,10] := by
      have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
      change P4++oddTail [M,17+q1,10,2,5,5] c3 2=X 4++[4] at he
      rw [image3 M q1 c3 hM hq1 hc3] at he
      have hh : (P4++[N,u,1,5,10,10])++[4]=X 4++[4] := by
        simpa only [N,u,p3,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hN : N≤18 := hW.source_bounded 4 (by decide) N (by rw [h4]; simp)
    let c4 := exitCarry P4 (C 4)
    have hc4 : c4≤1 := existingThreeNinesPrefixBound X C _ hW 4 (by decide) P4 _ h4
    let F := u-10+(N+c4)/10+(N+1)%10
    let d := u-8
    have hd : 7≤d ∧ d≤10 := by dsimp only [d]; omega
    obtain ⟨P5,hw4⟩ := even_window_split P4 [u,1,5,10,10] N (C 4) 0 4 9
    have h5 : X 5=P5++[F,d,6,6,2] := by
      have he := hw4.symm.trans (by simpa only [h4] using hW.window4)
      change P5++evenTail [N,u,1,5,10,10] c4 0 4=X 5++[5] at he
      rw [image4 N u c4 hN hu hc4] at he
      have hh : (P5++[F,d,6,6,2])++[5]=X 5++[5] := by
        simpa only [F,d,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hs5 : wordAt 0 5++R 5=(P5++[F])++[d,6,6,2] := by
      change X 5=(P5++[F])++[d,6,6,2]
      simpa only [List.append_assoc,List.singleton_append] using h5
    have hsteps : ∀ t, 5≤t → t<15 →
        Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
          (wordAt 0 (t+1)++R (t+1)) := by
      intro t _ ht
      simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
        Nat.zero_mod,Nat.add_zero] using
        (existingCorridorMiddleEdge k R hk h t (by omega))
    obtain ⟨hd9,hQ5,V6,hV6,hVcarry⟩ :=
      EightBulkSixSixCorridor.phase5_small_six_six_corridor
        0 R (P5++[F]) d hd hs5 hsteps
    have hu17 : u=17 := by dsimp only [d] at hd9; omega
    have hsplit : q1=1 ∧ p3=0 := by
      have he : 15+2*q1+p3=17 := hu17
      omega
    have hq11 : q1=1 := hsplit.1
    have hp30 : p3=0 := hsplit.2
    let c5 := exitCarry P5 (C 5)
    have hc5 : c5≤1 := existingThreeNinesPrefixBound X C _ hW 5 (by decide) P5 _ h5
    have hFcarry : (F+c5)/10=1 := by
      change exitCarry (P5++[F]) 0=1 at hQ5
      simpa only [exit_append,exitCarry] using hQ5
    have hMdef : M=8+(L+c2)/10+(L+1)%10 := by
      simp only [M,hq11,Nat.reduceAdd]
    have hFdef : F=7+(N+c4)/10+(N+1)%10 := by
      simp only [F,hu17,Nat.reduceSub]
    have hFopt : F=16 ∨ F=17 :=
      prefix_selection L c2 c3 c4 c5 M N F hL hc2 hc3 hc4 hc5
        hMdef hp30 rfl hFdef hFcarry
    have hs5' : X 5=P5++[F,9,6,6,2] := by
      simpa only [hd9] using h5
    let E := (F+c5)%10+F%10
    have hE : 12≤E := image5_first_ge_twelve F c5 hFopt hc5
    obtain ⟨W6,hw5⟩ := odd_window_split P5 [F,9,6,6,2] (lowInAt 0 5) 5
    have hs6 : wordAt 0 6++R 6=W6++[E,9,13,12,4] := by
      have he := hw5.symm.trans (by
        simpa only [hs5'] using
          existingCorridorRefinementWindow5 0 (X 5) (X 6)
            (hsteps 5 (by decide) (by decide)))
      change W6++oddTail [F,9,6,6,2] c5 5=(wordAt 0 6++R 6)++[10] at he
      rw [image5 F c5 hFopt hc5] at he
      have hh : (W6++[E,9,13,12,4])++[10]=(wordAt 0 6++R 6)++[10] := by
        simpa only [E,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hprefix : V6=W6++[E] := by
      have he : V6++[9,13,12,4]=(W6++[E])++[9,13,12,4] := by
        simpa only [List.append_assoc,List.singleton_append] using hV6.symm.trans hs6
      exact List.append_cancel_right he
    change exitCarry V6 1=0 at hVcarry
    rw [hprefix,exit_append] at hVcarry
    simp only [exitCarry] at hVcarry
    exact large_first_exit_nonzero E (exitCarry W6 1) hE hVcarry

theorem returning_cap_not_three_nines_five_five_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[9,9,9,5,5,1,4]) : False := by
  apply returning_full_not_three_nines_five_five_tail k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_not_three_nines_five_five_tail
#print axioms returning_cap_not_three_nines_five_five_tail
end NeutralNineCap.EightBulkThreeNinesFiveFive
