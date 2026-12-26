import Lean.PrivateName
import P196.NeutralNineCap.EightBulkThirteenTenNinePrefix
import P196.NeutralNineCap.EightBulkTenPhaseTwo

/-! An actual phase5 obstruction removes the high phase3 carry in the
fourth13 opening corridor. Every prefix and the first moving crop
belong to the same supplied rows. -/
namespace NeutralNineCap.EightBulkThirteenTenSevenReset
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "thirteenSevenResetRoute" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenNinePrefix
    `NeutralNineCap.EightBulkThirteenTenNinePrefix.phase5_six_seven_route))

macro "thirteenSevenResetPredSix" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenNinePrefix
    `NeutralNineCap.EightBulkThirteenTenNinePrefix.phase5_seven_predecessor_eq_six))

macro "thirteenSevenResetFiveImage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenNinePrefix
    `NeutralNineCap.EightBulkThirteenTenNinePrefix.fifth_seven_image))

macro "thirteenSevenResetSixImage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenNinePrefix
    `NeutralNineCap.EightBulkThirteenTenNinePrefix.sixth_seven_image))

macro "thirteenSevenResetThreeImage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenNinePrefix
    `NeutralNineCap.EightBulkThirteenTenNinePrefix.third_image))

macro "thirteenSevenResetFourImage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenNinePrefix
    `NeutralNineCap.EightBulkThirteenTenNinePrefix.fourth_image))

macro "thirteenSevenResetWindow3" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTenPhaseTwo
    `NeutralNineCap.EightBulkTenPhaseTwo.window3))

macro "thirteenSevenResetWindow4" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTenPhaseTwo
    `NeutralNineCap.EightBulkTenPhaseTwo.window4))

private theorem eighth_extended_image (Z c : Nat)
    (hZ : 16≤Z ∧ Z≤18) (hc : c≤1) :
    evenTail [Z,12,4,10,10] c 0 4=[Z-6,7,5,2,5] := by
  have hq : (Z+c)/10=1 := by omega
  have hm : (Z+1)%10=Z-9 := by omega
  have he : 3+(Z-9)=Z-6 := by omega
  simp [evenTail,digits,exitCarry,hq,hm,he]

private theorem ninth_extended_image (B c : Nat)
    (hB : 10≤B ∧ B≤12) (hc : c≤1) :
    oddTail [B,7,5,2] c 5=
      [(B+c)%10+B%10,15,10,4,10] := by
  have hq : (B+c)/10=1 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

/-- The preceding cell is part of the actual phase5 row. A value at
least6 before [7,5,5,2] conflicts with the same phase7 prefix reset. -/
theorem phase5_large_seven_impossible
    (r : Nat) (R : Nat → List Nat) (P : List Nat) (N : Nat)
    (hN : 6≤N)
    (hsource : wordAt r 5++R 5=P++[N,7,5,5,2])
    (hsteps : ∀ t, 5≤t → t≤14 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) : False := by
  have e5 := hsteps 5 (by decide) (by decide)
  have e6 := hsteps 6 (by decide) (by decide)
  have e7 := hsteps 7 (by decide) (by decide)
  have e8 := hsteps 8 (by decide) (by decide)
  have e9 := hsteps 9 (by decide) (by decide)
  have e10 := hsteps 10 (by decide) (by decide)
  have e11 := hsteps 11 (by decide) (by decide)
  have e12 := hsteps 12 (by decide) (by decide)
  have e13 := hsteps 13 (by decide) (by decide)
  have e14 := hsteps 14 (by decide) (by decide)
  have hshort : wordAt r 5++R 5=(P++[N])++[7,5,5,2] := by
    simpa only [List.append_assoc,List.singleton_append] using hsource
  have hroute := thirteenSevenResetRoute r R (P++[N]) 7
    (Or.inr rfl) hshort hsteps
  rcases hroute with ⟨hbad,_⟩|⟨_,hreset,Q7,h7known,hQ7⟩
  · omega
  · have hresetN : (N+exitCarry P (lowInAt r 5))/10=0 := by
      simpa only [exit_append,exitCarry] using hreset
    have hN6 := thirteenSevenResetPredSix r R P N hN hsource
      hresetN Q7 h7known hQ7 e5 e6
    subst N
    let c5 := exitCarry P (lowInAt r 5)
    have hc5 : c5≤1 := exit_bound P (lowInAt r 5) (lowInAt_le r 5) (by
      intro z hz
      apply e5.1 z
      rw [hsource]
      exact List.mem_append_left _ hz)
    let T := 12+c5
    obtain ⟨P6,hw5⟩ := odd_window_split P [6,7,5,5,2] (lowInAt r 5) 5
    have h6 : wordAt r 6++R 6=P6++[T,14,10,10,4] := by
      have he := hw5.symm.trans (by
        simpa only [hsource] using existingCorridorRefinementWindow5 r _ _ e5)
      change P6++oddTail [6,7,5,5,2] c5 5=(wordAt r 6++R 6)++[10] at he
      rw [thirteenSevenResetFiveImage 6 c5 hresetN] at he
      have hh : (P6++[T,14,10,10,4])++[10]=(wordAt r 6++R 6)++[10] := by
        simpa only [T,Nat.reduceMul,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hT : T≤18 := e6.1 T (by rw [h6]; simp)
    have hTbounds : 12≤T ∧ T≤13 := by dsimp only [T]; omega
    let c6 := exitCarry P6 (lowInAt r 6)
    have hc6 : c6≤1 := exit_bound P6 (lowInAt r 6) (lowInAt_le r 6) (by
      intro z hz
      apply e6.1 z
      rw [h6]
      exact List.mem_append_left _ hz)
    let A := 4+(T+c6)/10+(T+1)%10
    have hAval : A=8+c5 := by
      have hd : (T+c6)/10=1 := by omega
      have hm : (T+1)%10=T-9 := by omega
      dsimp only [A]
      rw [hd,hm]
      dsimp only [T]
      omega
    obtain ⟨P7,hw6⟩ := even_window_split P6 [14,10,10,4] T
      (lowInAt r 6) 1 0 (highAAt r 6)
    have h7 : wordAt r 7++R 7=P7++[A,6,2,5] := by
      have he := hw6.symm.trans (by
        simpa only [h6,Nat.zero_add] using existingCorridorRefinementWindow6 r _ _ e6)
      change P7++evenTail [T,14,10,10,4] c6 1 0=(wordAt r 7++R 7)++[5] at he
      rw [thirteenSevenResetSixImage T c6 hT hc6] at he
      have hh : (P7++[A,6,2,5])++[5]=(wordAt r 7++R 7)++[5] := by
        simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hprefix : Q7=P7++[A] := by
      have hh : Q7++[6,2,5]=(P7++[A])++[6,2,5] := by
        simpa only [List.append_assoc,List.singleton_append] using h7known.symm.trans h7
      exact List.append_cancel_right hh
    let c7 := exitCarry P7 (lowInAt r 7)
    have hc7 : c7≤1 := exit_bound P7 (lowInAt r 7) (lowInAt_le r 7) (by
      intro z hz
      apply e7.1 z
      rw [h7]
      exact List.mem_append_left _ hz)
    have hAq : (A+c7)/10=0 := by
      rw [hprefix,exit_append] at hQ7
      exact hQ7
    have hAbounds : 8≤A ∧ A≤9 := by omega
    let Z := 2*A+c7
    have hZ : 16≤Z ∧ Z≤18 := by
      have hsmall : A+c7<10 := by omega
      dsimp only [Z]
      omega
    have hAd : A/10=0 := Nat.div_eq_of_lt (by omega)
    have hAm : A%10=A := Nat.mod_eq_of_lt (by omega)
    have hAcm : (A+c7)%10=A+c7 := Nat.mod_eq_of_lt (by omega)
    have hcrop := (EightBulkOuterTail.first_crop_outer_tail r (R 7) (R 8) (R 9) e7 e8).2.2.2
    rw [h7,aligned_append] at hcrop
    change (NeutralRunInverse.aligned P7 (lowInAt r 7) (A/10)++
      [(A+c7)%10+A%10,(6+(A+c7)/10)%10+6,
        (2+(6+(A+c7)/10)/10)%10+2,
        (5+(2+(6+(A+c7)/10)/10)/10)%10+5])++[10]=
          [vPrevAt r 7]++(wordAt r 8++R 8) at hcrop
    rw [hAd,hAq,hAm,hAcm] at hcrop
    have hZsum : A+c7+A=Z := by dsimp only [Z]; omega
    simp only [Nat.add_zero,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,hZsum] at hcrop
    cases hw : NeutralRunInverse.aligned P7 (lowInAt r 7) 0 with
    | nil =>
        rw [hw] at hcrop
        have hl := congrArg List.length hcrop
        simp only [List.length_append,List.length_cons,List.length_nil,
          EightBulkWidth.wordAt_length] at hl
        omega
    | cons v P8 =>
        rw [hw] at hcrop
        have h8 : wordAt r 8++R 8=P8++[Z,12,4,10,10] := by
          have hh := congrArg List.tail hcrop
          simpa only [List.cons_append,List.tail_cons,List.append_assoc,List.nil_append] using hh.symm
        let c8 := exitCarry P8 (lowInAt r 8)
        have hc8 : c8≤1 := exit_bound P8 (lowInAt r 8) (lowInAt_le r 8) (by
          intro z hz
          apply e8.1 z
          rw [h8]
          exact List.mem_append_left _ hz)
        let B := Z-6
        have hB : 10≤B ∧ B≤12 := by dsimp only [B]; omega
        obtain ⟨P9,hw8⟩ := even_window_split P8 [12,4,10,10] Z
          (lowInAt r 8) 0 4 (highAAt r 8)
        have h9 : wordAt r 9++R 9=P9++[B,7,5,2] := by
          have he := hw8.symm.trans (by
            simpa only [h8] using thirteenThirteenAfterEightWindow r _ _ e8)
          change P9++evenTail [Z,12,4,10,10] c8 0 4=(wordAt r 9++R 9)++[5] at he
          rw [eighth_extended_image Z c8 hZ hc8] at he
          have hh : (P9++[B,7,5,2])++[5]=(wordAt r 9++R 9)++[5] := by
            simpa only [B,List.append_assoc,List.cons_append,List.nil_append] using he
          exact (List.append_cancel_right hh).symm
        let c9 := exitCarry P9 (lowInAt r 9)
        have hc9 : c9≤1 := exit_bound P9 (lowInAt r 9) (lowInAt_le r 9) (by
          intro z hz
          apply e9.1 z
          rw [h9]
          exact List.mem_append_left _ hz)
        let E := (B+c9)%10+B%10
        obtain ⟨P10,hw9⟩ := odd_window_split P9 [B,7,5,2] (lowInAt r 9) 5
        have h10 : wordAt r 10++R 10=P10++[E,15,10,4] := by
          have he := hw9.symm.trans (by
            simpa only [h9] using existingFirstCropFiveWindowNine r _ _ e9)
          change P10++oddTail [B,7,5,2] c9 5=(wordAt r 10++R 10)++[10] at he
          rw [ninth_extended_image B c9 hB hc9] at he
          have hh : (P10++[E,15,10,4])++[10]=(wordAt r 10++R 10)++[10] := by
            simpa only [E,List.append_assoc,List.cons_append,List.nil_append] using he
          exact (List.append_cancel_right hh).symm
        have e10' : Accept (rightFrameAtCut r 10)
            ((P10++[E])++[15,10,4]) (wordAt r 11++R 11) := by
          simpa only [h10,List.append_assoc,List.singleton_append] using e10
        have hallowed := (EightBulkFirstCropFiveMiddle.phase10_one_or_ten_four
          r (P10++[E]) 15 10 (Or.inr rfl)
          (wordAt r 11++R 11) (wordAt r 12++R 12)
          (wordAt r 13++R 13) (wordAt r 14++R 14)
          (wordAt r 15++R 15) e10' e11 e12 e13 e14).1
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hallowed
        omega

/-- The prefix before [12,10,6,5,5] is the actual phase3 prefix.
Its exit is zero for every supplied continuation through phase14. -/
theorem phase3_twelve_ten_prefix_exit_zero
    (r : Nat) (R : Nat → List Nat) (P : List Nat) (V : Nat)
    (hsource : wordAt r 3++R 3=P++[V,12,10,6,5,5])
    (hsteps : ∀ t, 3≤t → t≤14 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) :
    exitCarry (P++[V]) (lowInAt r 3)=0 := by
  have e3 := hsteps 3 (by decide) (by decide)
  have e4 := hsteps 4 (by decide) (by decide)
  have hV : V≤18 := e3.1 V (by rw [hsource]; simp)
  let c3 := exitCarry P (lowInAt r 3)
  have hc3 : c3≤1 := exit_bound P (lowInAt r 3) (lowInAt_le r 3) (by
    intro z hz
    apply e3.1 z
    rw [hsource]
    exact List.mem_append_left _ hz)
  have hq : (V+c3)/10≤1 := by omega
  have hq0 : (V+c3)/10=0 := by
    by_cases hz : (V+c3)/10=0
    · exact hz
    · have hq1 : (V+c3)/10=1 := by omega
      let M := (V+c3)%10+(V+1)%10
      obtain ⟨P4,hw3⟩ := odd_window_split P [V,12,10,6,5,5] (lowInAt r 3) 2
      have h4 : wordAt r 4++R 4=P4++[M,6,1,13,10,10] := by
        have he := hw3.symm.trans (by
          simpa only [hsource] using thirteenSevenResetWindow3 r _ _ e3)
        change P4++oddTail [V,12,10,6,5,5] c3 2=(wordAt r 4++R 4)++[4] at he
        rw [thirteenSevenResetThreeImage V c3 hV hc3,hq1] at he
        have hh : (P4++[M,6,1,13,10,10])++[4]=(wordAt r 4++R 4)++[4] := by
          simpa only [M,Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using he
        exact (List.append_cancel_right hh).symm
      have hM : M≤18 := e4.1 M (by rw [h4]; simp)
      let c4 := exitCarry P4 (lowInAt r 4)
      have hc4 : c4≤1 := exit_bound P4 (lowInAt r 4) (lowInAt_le r 4) (by
        intro z hz
        apply e4.1 z
        rw [h4]
        exact List.mem_append_left _ hz)
      let N := 6+(M+c4)/10+M%10
      have hN : 6≤N := by dsimp only [N]; omega
      obtain ⟨P5,hw4⟩ := even_window_split P4 [6,1,13,10,10] M
        (lowInAt r 4) 0 4 (highAAt r 4)
      have h5 : wordAt r 5++R 5=P5++[N,7,5,5,2] := by
        have he := hw4.symm.trans (by
          simpa only [h4] using thirteenSevenResetWindow4 r _ _ e4)
        change P5++evenTail [M,6,1,13,10,10] c4 0 4=(wordAt r 5++R 5)++[5] at he
        rw [thirteenSevenResetFourImage M 6 c4 hM (Or.inr rfl) hc4] at he
        have hh : (P5++[N,7,5,5,2])++[5]=(wordAt r 5++R 5)++[5] := by
          simpa only [N,Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using he
        exact (List.append_cancel_right hh).symm
      have htail : ∀ t, 5≤t → t≤14 →
          Accept (rightFrameAtCut r t) (wordAt r t++R t)
            (wordAt r (t+1)++R (t+1)) := by
        intro t ht hmax
        exact hsteps t (by omega) hmax
      exact False.elim (phase5_large_seven_impossible r R P5 N hN h5 htail)
  simpa only [exit_append,exitCarry,c3] using hq0

#print axioms phase5_large_seven_impossible
#print axioms phase3_twelve_ten_prefix_exit_zero
end NeutralNineCap.EightBulkThirteenTenSevenReset
