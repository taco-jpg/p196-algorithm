import P196.NeutralNineCap.EightBulkSeventeenBranches

/-! The surviving root17 branch supplies a real predecessor before the
phase5 triple-eleven suffix. The retained bulk provides that predecessor;
the prefix and its inlet are preserved through both actual opening windows. -/
namespace NeutralNineCap.EightBulkSeventeenElevenBridge

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

private theorem odd_three (L c : Nat) (hq : (L+c)/10=1) :
    oddTail [L,7,7,3,7,5] c 2=
      [(L+c)%10+L%10,15,14,6,14,10,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem even_four (w c : Nat) (hw : w≤18) (hc : c≤1) :
    evenTail [w,15,14,6,14,10] c 0 4=
      [5+(w+c)/10+(w+1)%10,11,11,11,6,5] := by
  have hq : (w+c)/10≤1 := by omega
  have hm : (15+(w+c)/10)%10=5+(w+c)/10 := by omega
  have hd : (15+(w+c)/10)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem predecessor_lower (w c : Nat) :
    5≤5+(w+c)/10+(w+1)%10 := by omega

/-- The actual phase3 seven-seven branch produces a phase5 predecessor
at least5 before the complete suffix[11,11,11,6]. -/
theorem returning_phase_three_seven_seven_predecessor
    (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hsource : word 3++R 3=P++[7,7,3,7,5])
    (hcarry : exitCarry P 0=1) :
    ∃ P5 D, word 5++R 5=P5++[D,11,11,11,6] ∧ 5≤D := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 3=P++[7,7,3,7,5] at hsource
  have hlen : (word 3).length=8 := by
    change (wordAt 0 3).length=8
    exact NeutralNineCap.EightBulkWidth.wordAt_length 0 3
  have hPne : P≠[] := by
    intro hz
    have hl := congrArg List.length hsource
    simp only [X,hz,List.length_append,List.length_cons,List.length_nil,hlen] at hl
    omega
  rcases List.eq_nil_or_concat P with hz|⟨Q,L,hP⟩
  · exact False.elim (hPne hz)
  · rw [List.concat_eq_append] at hP
    have hs3 : X 3=Q++[L,7,7,3,7,5] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hsource
    let c := exitCarry Q (C 3)
    have hq : (L+c)/10=1 := by
      have hh : exitCarry P (C 3)=1 := hcarry
      rw [hP,exit_append] at hh
      simpa only [exitCarry,c] using hh
    let w := (L+c)%10+L%10
    have hw3 := hW.window3
    rw [hs3] at hw3
    obtain ⟨P4,hP4⟩ := odd_window_split Q [L,7,7,3,7,5] (C 3) 2
    have hs4 : X 4=P4++[w,15,14,6,14,10] := by
      have he := hP4.symm.trans hw3
      change P4++oddTail [L,7,7,3,7,5] c 2=X 4++[4] at he
      rw [odd_three L c hq] at he
      have hh : (P4++[w,15,14,6,14,10])++[4]=X 4++[4] := by
        simpa only [w,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hw : w≤18 := hW.source_bounded 4 (by decide) w (by
      rw [hs4]
      simp)
    let c4 := exitCarry P4 (C 4)
    have hc4 : c4≤1 := exit_bound P4 (C 4) (hW.low_binary 4 (by decide)) (by
      intro z hz
      apply hW.source_bounded 4 (by decide) z
      rw [hs4]
      exact List.mem_append_left [w,15,14,6,14,10] hz)
    let D := 5+(w+c4)/10+(w+1)%10
    have hw4 := hW.window4
    rw [hs4] at hw4
    obtain ⟨P5,hP5⟩ := even_window_split P4 [15,14,6,14,10] w (C 4) 0 4 9
    have hs5 : X 5=P5++[D,11,11,11,6] := by
      have he := hP5.symm.trans hw4
      change P5++evenTail [w,15,14,6,14,10] c4 0 4=X 5++[5] at he
      rw [even_four w c4 hw hc4] at he
      have hh : (P5++[D,11,11,11,6])++[5]=X 5++[5] := by
        simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    exact ⟨P5,D,hs5,predecessor_lower w c4⟩

/-- Every full root17 return enters this actual triple-eleven corridor. -/
theorem returning_full_seventeen_eleven_predecessor
    (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[17,9,0,1,1,4]) :
    ∃ P5 D, word 5++R 5=P5++[D,11,11,11,6] ∧ 5≤D := by
  obtain ⟨P3,h3,hc3⟩ :=
    EightBulkSeventeenBranches.returning_full_seventeen_seven_phase3 k R hk h P hroot
  exact returning_phase_three_seven_seven_predecessor k R hk h P3 h3 hc3

/-- Free-cap form with the complete physical bulk retained. -/
theorem returning_cap_seventeen_eleven_predecessor
    (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : R 0=P++[17,9,0,1,1,4]) :
    ∃ P5 D, word 5++R 5=P5++[D,11,11,11,6] ∧ 5≤D := by
  apply returning_full_seventeen_eleven_predecessor k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms returning_phase_three_seven_seven_predecessor
#print axioms returning_full_seventeen_eleven_predecessor
#print axioms returning_cap_seventeen_eleven_predecessor
end NeutralNineCap.EightBulkSeventeenElevenBridge
