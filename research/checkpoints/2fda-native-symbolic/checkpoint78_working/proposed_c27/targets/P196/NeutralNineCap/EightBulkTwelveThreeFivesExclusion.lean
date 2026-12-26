import P196.NeutralNineCap.EightBulkTwelveThreeFivesPredecessors
import P196.NeutralNineCap.EightBulkSixSixPrefixObstructions

/-! Exclusion of the entire12,5,5,5,1,4 branch. The actual bulk supplies
the preceding coefficient. Five actual opening windows then reach one of
the two excluded phase5 prefixes, or the already excluded phase5 ten tail.
No independent carry choices or shifted clock are introduced. -/
namespace NeutralNineCap.EightBulkTwelveThreeFivesExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkFiveFivePredecessors
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem image0 (v c : Nat) (hv : v≤18) (hc : c≤1) :
    evenTail [v,18,12,5,5,5,1,4] c 1 0=
      [8+(v+c)/10+(v+1)%10,12,8,10,10,6,5,5] := by
  have hq : (v+c)/10≤1 := by omega
  have hd : (18+(v+c)/10)/10=1 := by omega
  have hm : (18+(v+c)/10)%10=8+(v+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm] <;> omega

private theorem image1 (W c : Nat) (hW : W≤18) (hc : c≤1) :
    oddTail [W,12,8,10,10,6,5] c 5=
      [(W+c)%10+(W+1)%10,4+(W+c)/10,18,1,1,13,10,10] := by
  have hq : (W+c)/10≤1 := by omega
  have hd : (12+(W+c)/10)/10=1 := by omega
  have hm : (12+(W+c)/10)%10=2+(W+c)/10 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm] <;> omega

private theorem image2 (B q c : Nat)
    (hB : B≤18) (hq : q≤1) (hc : c≤1) :
    evenTail [B,4+q,18,1,1,13,10] c 1 0=
      [4+q+(B+c)/10+B%10,13+q,10,2,5,5,2] := by
  have hbq : (B+c)/10≤1 := by omega
  have hd : (4+q+(B+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (4+q+(B+c)/10)%10=4+q+(B+c)/10 :=
    Nat.mod_eq_of_lt (by omega)
  have hdr : (4+q+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hmr : (4+q+1)%10=5+q := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hdr,hmr] <;> omega

private theorem image3 (F q c : Nat)
    (hF : F≤18) (hq : q≤1) (hc : c≤1) :
    oddTail [F,13+q,10,2,5,5] c 2=
      [(F+c)%10+(F+1)%10,7+2*q+(F+c)/10,1,5,10,10,4] := by
  have hfq : (F+c)/10≤1 := by omega
  have hd : (13+q+(F+c)/10)/10=1 := by omega
  have hm : (13+q+(F+c)/10)%10=3+q+(F+c)/10 := by omega
  have hdr : (13+q+1)/10=1 := by omega
  have hmr : (13+q+1)%10=4+q := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,hdr,hmr] <;> omega

private theorem image4 (H K c : Nat)
    (hH : H≤18) (hK : 7≤K ∧ K≤10) (hc : c≤1) :
    evenTail [H,K,1,5,10,10] c 0 4=
      [(K+(H+c)/10)%10+(H+K/10)%10,
       1+(K+(H+c)/10)/10+K%10,6,6,2,5] := by
  have hhq : (H+c)/10≤1 := by omega
  have hkq : (K+(H+c)/10)/10≤1 := by omega
  have hd : (1+(K+(H+c)/10)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (1+(K+(H+c)/10)/10)%10=1+(K+(H+c)/10)/10 :=
    Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm] <;> omega

private theorem fifth_cases
    (W c1 B c2 F c3 H c4 K J D c5 : Nat)
    (hW : 8≤W ∧ W≤18) (hc1 : c1≤1) (hc2 : c2≤1)
    (hF18 : F≤18) (hc3 : c3≤1) (hH18 : H≤18)
    (hc4 : c4≤1) (hc5 : c5≤1)
    (hB : B=(W+c1)%10+(W+1)%10)
    (hF : F=4+(W+c1)/10+(B+c2)/10+B%10)
    (hH : H=(F+c3)%10+(F+1)%10)
    (hK : K=7+2*((W+c1)/10)+(F+c3)/10)
    (hJ : J=(K+(H+c4)/10)%10+(H+K/10)%10)
    (hD : D=1+(K+(H+c4)/10)/10+K%10)
    (hreset : (D+c5)/10=1) :
    (D=9 ∧ (J=9 ∨ 13≤J)) ∨ D=10 ∨ (D=11 ∧ J≤9) := by
  have hq1 : (W+c1)/10≤1 := by
    clear hB hF hH hK hJ hD hreset
    omega
  have hq3 : (F+c3)/10≤1 := by
    clear hB hF hH hK hJ hD hreset
    omega
  have hq4 : (H+c4)/10≤1 := by
    clear hB hF hH hK hJ hD hreset
    omega
  have hKb : 7≤K ∧ K≤10 := by
    clear hB hF hH hJ hD hreset
    omega
  have hDlo : 9≤D := by
    clear hB hF hH hK hJ hD
    omega
  have hKopt : K=8 ∨ K=9 := by
    clear hB hF hH hK hJ hreset
    omega
  rcases hKopt with hK8|hK9
  · have hq10 : (W+c1)/10=0 := by
      clear hB hF hH hJ hD hreset
      omega
    have hq31 : (F+c3)/10=1 := by
      clear hB hF hH hJ hD hreset
      omega
    have hD9 : D=9 := by
      clear hB hF hH hK hJ hreset
      omega
    have hWopt : W=8 ∨ W=9 := by
      clear hB hF hH hK hJ hD hreset
      omega
    have hFb : 12≤F ∧ F≤14 := by
      rcases hWopt with hW8|hW9
      · have hBc : B=17+c1 := by
          clear hF hH hK hJ hD hreset
          omega
        have hBq : (B+c2)/10=1 := by
          clear hB hF hH hK hJ hD hreset
          omega
        have hBm : B%10=7+c1 := by
          clear hB hF hH hK hJ hD hreset
          omega
        clear hB hH hK hJ hD hreset
        omega
      · have hc10 : c1=0 := by
          clear hB hF hH hK hJ hD hreset
          omega
        have hB9 : B=9 := by
          clear hF hH hK hJ hD hreset
          omega
        have hBq : (B+c2)/10≤1 := by
          clear hB hF hH hK hJ hD hreset
          omega
        have hBm : B%10=9 := by
          clear hB hF hH hK hJ hD hreset
          omega
        clear hB hH hK hJ hD hreset
        omega
    have hHb : 5≤H ∧ H≤10 := by
      clear hB hF hK hJ hD hreset
      omega
    apply Or.inl
    refine ⟨hD9,?_⟩
    by_cases hH10 : H=10
    · exact Or.inl (by
        clear hB hF hH hK hD hreset
        omega)
    · exact Or.inr (by
        clear hB hF hH hK hD hreset
        omega)
  · by_cases hq40 : (H+c4)/10=0
    · exact Or.inr (Or.inl (by
        clear hB hF hH hK hJ hreset
        omega))
    · exact Or.inr (Or.inr ⟨by
        clear hB hF hH hK hJ hreset
        omega,by
        clear hB hF hH hK hD hreset
        omega⟩)

private theorem opening_twelve_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (v : Nat)
    (hroot : word 0++R 0=P++[v,18,12,5,5,5,1,4]) : False := by
  have hbase : word 0++R 0=(P++[v,18])++[12,5,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hroute := EightBulkFiveFiveTwoCrop.returning_three_fives_crop_routes
    k R hk h (P++[v,18]) 12 hbase
  rcases hroute with h10|⟨_,Q3,Q5,Q7,_,_,hQ5,hQ5carry,_,_⟩
  · exact (by decide : ¬(12=10)) h10
  · let X : Nat → List Nat := fun t => word t++R t
    let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
    have hW : OpeningWindows X C (fun _ => 9) :=
      existingSevenTailOpeningWindows k R hk h
    change X 0=P++[v,18,12,5,5,5,1,4] at hroot
    change X 5=Q5++[6,6,2] at hQ5
    change exitCarry Q5 (C 5)=1 at hQ5carry
    have hv18 : v≤18 := hW.source_bounded 0 (by decide) v (by rw [hroot]; simp)
    let c0 := exitCarry P (C 0)
    have hc0 : c0≤1 :=
      existingGeneralFiveFivePrefixBound X C _ hW 0 (by decide) P _ hroot
    let W := 8+(v+c0)/10+(v+1)%10
    obtain ⟨P1,hw0⟩ := even_window_split P [18,12,5,5,5,1,4] v (C 0) 1 0 9
    have h1 : X 1=P1++[W,12,8,10,10,6,5] := by
      have he := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
      change P1++evenTail [v,18,12,5,5,5,1,4] c0 1 0=X 1++[5] at he
      rw [image0 v c0 hv18 hc0] at he
      have hh : (P1++[W,12,8,10,10,6,5])++[5]=X 1++[5] := by
        simpa only [W,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hW18 : W≤18 := hW.source_bounded 1 (by decide) W (by rw [h1]; simp)
    have hW8 : 8≤W := by dsimp only [W]; omega
    let c1 := exitCarry P1 (C 1)
    have hc1 : c1≤1 :=
      existingGeneralFiveFivePrefixBound X C _ hW 1 (by decide) P1 _ h1
    let q1 := (W+c1)/10
    have hq1 : q1≤1 := by dsimp only [q1]; omega
    let B := (W+c1)%10+(W+1)%10
    obtain ⟨P2,hw1⟩ := odd_window_split P1 [W,12,8,10,10,6,5] (C 1) 5
    have h2 : X 2=P2++[B,4+q1,18,1,1,13,10] := by
      have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
      change P2++oddTail [W,12,8,10,10,6,5] c1 5=X 2++[10] at he
      rw [image1 W c1 hW18 hc1] at he
      have hh : (P2++[B,4+q1,18,1,1,13,10])++[10]=X 2++[10] := by
        simpa only [B,q1,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hB18 : B≤18 := hW.source_bounded 2 (by decide) B (by rw [h2]; simp)
    let c2 := exitCarry P2 (C 2)
    have hc2 : c2≤1 :=
      existingGeneralFiveFivePrefixBound X C _ hW 2 (by decide) P2 _ h2
    let F := 4+q1+(B+c2)/10+B%10
    obtain ⟨P3,hw2⟩ := even_window_split P2 [4+q1,18,1,1,13,10] B (C 2) 1 0 9
    have h3 : X 3=P3++[F,13+q1,10,2,5,5] := by
      have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
      change P3++evenTail [B,4+q1,18,1,1,13,10] c2 1 0=X 3++[2] at he
      rw [image2 B q1 c2 hB18 hq1 hc2] at he
      have hh : (P3++[F,13+q1,10,2,5,5])++[2]=X 3++[2] := by
        simpa only [F,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hF18 : F≤18 := hW.source_bounded 3 (by decide) F (by rw [h3]; simp)
    let c3 := exitCarry P3 (C 3)
    have hc3 : c3≤1 :=
      existingGeneralFiveFivePrefixBound X C _ hW 3 (by decide) P3 _ h3
    let H := (F+c3)%10+(F+1)%10
    let K := 7+2*q1+(F+c3)/10
    have hK : 7≤K ∧ K≤10 := by dsimp only [K]; omega
    obtain ⟨P4,hw3⟩ := odd_window_split P3 [F,13+q1,10,2,5,5] (C 3) 2
    have h4 : X 4=P4++[H,K,1,5,10,10] := by
      have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
      change P4++oddTail [F,13+q1,10,2,5,5] c3 2=X 4++[4] at he
      rw [image3 F q1 c3 hF18 hq1 hc3] at he
      have hh : (P4++[H,K,1,5,10,10])++[4]=X 4++[4] := by
        simpa only [H,K,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hH18 : H≤18 := hW.source_bounded 4 (by decide) H (by rw [h4]; simp)
    let c4 := exitCarry P4 (C 4)
    have hc4 : c4≤1 :=
      existingGeneralFiveFivePrefixBound X C _ hW 4 (by decide) P4 _ h4
    let J := (K+(H+c4)/10)%10+(H+K/10)%10
    let D := 1+(K+(H+c4)/10)/10+K%10
    obtain ⟨P5,hw4⟩ := even_window_split P4 [K,1,5,10,10] H (C 4) 0 4 9
    have h5 : X 5=P5++[J,D,6,6,2] := by
      have he := hw4.symm.trans (by simpa only [h4,Nat.zero_add] using hW.window4)
      change P5++evenTail [H,K,1,5,10,10] c4 0 4=X 5++[5] at he
      rw [image4 H K c4 hH18 hK hc4] at he
      have hh : (P5++[J,D,6,6,2])++[5]=X 5++[5] := by
        simpa only [J,D,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hshort5 : X 5=(P5++[J])++[D,6,6,2] := by
      simpa only [List.append_assoc,List.singleton_append] using h5
    have hQ5P : Q5=(P5++[J])++[D] := by
      have he : Q5++[6,6,2]=((P5++[J])++[D])++[6,6,2] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append]
          using hQ5.symm.trans h5
      exact List.append_cancel_right he
    let c5 := exitCarry (P5++[J]) (C 5)
    have hc5 : c5≤1 :=
      existingGeneralFiveFivePrefixBound X C _ hW 5 (by decide) (P5++[J]) _ hshort5
    have hcarry5 : (D+c5)/10=1 := by
      rw [hQ5P,exit_append] at hQ5carry
      change (D+c5)/10=1 at hQ5carry
      exact hQ5carry
    have hcases := fifth_cases W c1 B c2 F c3 H c4 K J D c5
      ⟨hW8,hW18⟩ hc1 hc2 hF18 hc3 hH18 hc4 hc5
      rfl rfl rfl rfl rfl rfl hcarry5
    have hs5 : wordAt 0 5++R 5=P5++[J,D,6,6,2] := by
      change X 5=P5++[J,D,6,6,2]
      exact h5
    have hsteps : ∀ t, 5≤t → t<15 →
        Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
          (wordAt 0 (t+1)++R (t+1)) := by
      intro t _ht5 ht
      have ht19 : t<19 := Nat.lt_trans ht (by decide : 15<19)
      simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
        Nat.zero_mod,Nat.add_zero] using existingCorridorMiddleEdge k R hk h t ht19
    rcases hcases with ⟨hD9,hJ⟩|hD10|⟨hD11,hJ⟩
    · apply EightBulkSixSixPrefixObstructions.phase5_nine_large_prefix_impossible
        0 R P5 J hJ
      · simpa only [hD9] using hs5
      · exact hsteps
    · have hshort : wordAt 0 5++R 5=(P5++[J])++[10,6,6,2] := by
        simpa only [hD10,List.append_assoc,List.singleton_append] using hs5
      have hbad := EightBulkSixSixCorridor.phase5_small_six_six_corridor
        0 R (P5++[J]) 10 ⟨by decide,by decide⟩ hshort hsteps
      exact (by decide : ¬(10=9)) hbad.1
    · apply EightBulkSixSixPrefixObstructions.phase5_eleven_small_prefix_impossible
        0 R P5 J hJ
      · simpa only [hD11] using hs5
      · exact hsteps

/-- No positive whole-clock returned family has this full twelve tail. -/
theorem returning_full_twelve_three_fives_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[12,5,5,5,1,4]) : False := by
  obtain ⟨Q,hQ⟩ :=
    EightBulkTwelveThreeFivesPredecessors.returning_full_twelve_three_fives_has_eighteen
      k R hk h P hroot
  have hbulk : (word 0).length=8 := by rfl
  have hQne : Q≠[] := by
    intro hz
    have hl := congrArg List.length hQ
    simp only [hz,List.length_append,hbulk,List.length_cons,List.length_nil] at hl
    omega
  rcases List.eq_nil_or_concat Q with hz|⟨T,v,hT⟩
  · exact hQne hz
  · rw [List.concat_eq_append] at hT
    apply opening_twelve_impossible k R hk h T v
    simpa only [hT,List.append_assoc,List.singleton_append] using hQ

/-- The free-cap version follows from the full physical collar. -/
theorem returning_cap_twelve_three_fives_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[12,5,5,5,1,4]) : False := by
  apply returning_full_twelve_three_fives_impossible k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_twelve_three_fives_impossible
#print axioms returning_cap_twelve_three_fives_impossible
end NeutralNineCap.EightBulkTwelveThreeFivesExclusion
