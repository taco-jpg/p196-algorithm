import Lean.PrivateName
import P196.NeutralNineCap.EightBulkTenOpeningImages
import P196.NeutralNineCap.EightBulkFifteenTail

/-! Follow the ten branch into the unchanged actual phase1 five-corridor.
The existing correlated and physical arguments are reused from their
actual-row interfaces; no new returned family is introduced. -/
namespace NeutralNineCap.EightBulkTenFifteenTail
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

macro "existingTenFifteenPhaseOne" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFifteenPredecessors
    `NeutralNineCap.EightBulkFifteenPredecessors.phase_one_five))

macro "existingTenFifteenEvenPair" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFifteenPredecessors
    `NeutralNineCap.EightBulkFifteenPredecessors.even_two_pair))

macro "existingTenFifteenPrefixBounds" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFifteenPredecessors
    `NeutralNineCap.EightBulkFifteenPredecessors.prefix_bounds))

macro "existingTenFifteenOddThree" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFifteenPredecessors
    `NeutralNineCap.EightBulkFifteenPredecessors.odd_three_pair))

macro "existingTenFifteenEvenFour" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFifteenPredecessors
    `NeutralNineCap.EightBulkFifteenPredecessors.even_four_pair))

macro "existingTenFifteenSelectFifteen" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFifteenPredecessors
    `NeutralNineCap.EightBulkFifteenPredecessors.select_fifteen))

macro "existingTenFifteenEvenBase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFifteenTail
    `NeutralNineCap.EightBulkFifteenTail.even_four_base))

macro "existingTenFifteenEvenExtended" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFifteenTail
    `NeutralNineCap.EightBulkFifteenTail.even_four_extended))

macro "existingTenFifteenForcedNine" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFifteenTail
    `NeutralNineCap.EightBulkFifteenTail.forced_nine))

/-- Reuse the physical contradiction from the actual phase3/phase5
corridor, with both carries belonging to the displayed actual prefixes. -/
private theorem returning_three_five_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (Q3 Q5 : List Nat)
    (hs3 : word 3++R 3=Q3++[9,2,3,7,5]) (hc3 : exitCarry Q3 0=1)
    (hs5 : word 5++R 5=Q5++[15,11,11,6]) (hc5 : exitCarry Q5 0=1) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 3=Q3++[9,2,3,7,5] at hs3
  change X 5=Q5++[15,11,11,6] at hs5
  have hw3 := hW.window3
  rw [hs3] at hw3
  obtain ⟨Q4,hQ4⟩ := odd_window_split Q3 [9,2,3,7,5] (C 3) 2
  have hs4 : X 4=Q4++[9,5,6,14,10] := by
    have he := hQ4.symm.trans hw3
    change Q4++oddTail [9,2,3,7,5] (exitCarry Q3 0) 2=X 4++[4] at he
    rw [hc3] at he
    have ht : oddTail [9,2,3,7,5] 1 2=[9,5,6,14,10,4] := by
      simpa only [Nat.reduceAdd,Nat.reduceMod] using
        existingTenFifteenOddThree 9 1 (by decide)
    rw [ht] at he
    have hh : (Q4++[9,5,6,14,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c := exitCarry Q4 (C 4)
  have hc : c≤1 := exit_bound Q4 (C 4) (hW.low_binary 4 (by decide)) (by
    intro z hz
    apply hW.source_bounded 4 (by decide) z
    rw [hs4]
    exact List.mem_append_left [9,5,6,14,10] hz)
  have hw4 := hW.window4
  rw [hs4] at hw4
  obtain ⟨V5,hV5⟩ := even_window_split Q4 [5,6,14,10] 9 (C 4) 0 4 9
  have hs5' : X 5=V5++[14+c,11,11,6] := by
    have he := hV5.symm.trans hw4
    change V5++evenTail [9,5,6,14,10] c 0 4=X 5++[5] at he
    rw [existingTenFifteenEvenBase c hc] at he
    have hh : (V5++[14+c,11,11,6])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hc1 : c=1 := by
    have he : (Q5++[15])++[11,11,6]=(V5++[14+c])++[11,11,6] := by
      simpa only [List.append_assoc,List.singleton_append] using hs5.symm.trans hs5'
    have hl := congrArg (fun L : List Nat => L.getLastD 0)
      (List.append_cancel_right he)
    have hh : 15=14+c := by
      simpa only [List.getLastD_concat] using hl
    omega
  have hlen : (word 4).length=8 := by
    change (wordAt 0 4).length=8
    exact EightBulkWidth.wordAt_length 0 4
  have hQne : Q4≠[] := by
    intro hz
    have hl := congrArg List.length hs4
    simp only [X,hz,List.length_append,List.length_cons,List.length_nil,hlen] at hl
    omega
  rcases List.eq_nil_or_concat Q4 with hz|⟨P4,w,hP4⟩
  · exact False.elim (hQne hz)
  · rw [List.concat_eq_append] at hP4
    have hs4' : X 4=P4++[w,9,5,6,14,10] := by
      simpa only [hP4,List.append_assoc,List.singleton_append] using hs4
    have hw : w≤18 := hW.source_bounded 4 (by decide) w (by rw [hs4']; simp)
    let c4 := exitCarry P4 (C 4)
    have hc4 : c4≤1 := exit_bound P4 (C 4) (hW.low_binary 4 (by decide)) (by
      intro z hz
      apply hW.source_bounded 4 (by decide) z
      rw [hs4']
      exact List.mem_append_left [w,9,5,6,14,10] hz)
    have hq : (w+c4)/10=1 := by
      have hcopy : exitCarry Q4 (C 4)=1 := hc1
      rw [hP4,exit_append] at hcopy
      simpa only [exitCarry,c4] using hcopy
    have hw4' := hW.window4
    rw [hs4'] at hw4'
    obtain ⟨P5,hP5⟩ := even_window_split P4 [9,5,6,14,10] w (C 4) 0 4 9
    have hs5ext : X 5=P5++[w%10,15,11,11,6] := by
      have he := hP5.symm.trans hw4'
      change P5++evenTail [w,9,5,6,14,10] c4 0 4=X 5++[5] at he
      rw [existingTenFifteenEvenExtended w c4 hq] at he
      have hh : (P5++[w%10,15,11,11,6])++[5]=X 5++[5] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hp5 : Q5=P5++[w%10] := by
      have he : Q5++[15,11,11,6]=(P5++[w%10])++[15,11,11,6] := by
        simpa only [List.append_assoc,List.singleton_append] using hs5.symm.trans hs5ext
      exact List.append_cancel_right he
    let c5 := exitCarry P5 (C 5)
    have hc5' : c5≤1 := exit_bound P5 (C 5) (hW.low_binary 5 (by decide)) (by
      intro z hz
      apply hW.source_bounded 5 (by decide) z
      rw [hs5ext]
      exact List.mem_append_left [w%10,15,11,11,6] hz)
    have hq5 : (w%10+c5)/10=1 := by
      rw [hp5,exit_append] at hc5
      simpa only [exitCarry,c5,C] using hc5
    obtain ⟨hw9,hc51⟩ := existingTenFifteenForcedNine w c5 hw hc5' hq5
    have hs5final : wordAt 0 5++R 5=P5++[9,15,11,11,6] := by
      simpa only [hw9,Nat.reduceMod] using hs5ext
    apply EightBulkFifteenTail.phase_five_nine_fifteen_impossible 0 R P5 hs5final
    · exact hc51
    · intro t _htlo hthi
      have hcut : rightFrameAtCut 0 t=rightFrameAt t := by
        simpa only [cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
          using right_frame_time 0 t
      have hword : ∀ u, wordAt 0 u=word u := by
        intro u
        simpa only [cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
          using wordAt_time 0 u
      simpa only [hcut,hword] using
        (existingCorridorMiddleEdge k R hk h t (by omega))

/-- An actual phase1 entry with predecessor at least five forces the
existing incompatible phase3/phase5 corridor. -/
theorem returning_phase_one_large_five_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P1 : List Nat) (s : Nat) (hs5 : 5≤s)
    (hsource : word 1++R 1=P1++[s,5,10,1,2,5]) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have h1 : X 1=P1++[s,5,10,1,2,5] := hsource
  let Q1 := P1++[s]
  have hQ1 : word 1++R 1=Q1++[5,10,1,2,5] := by
    simpa only [Q1,List.append_assoc,List.singleton_append] using h1
  obtain ⟨hcQ1,Q3,hQ3,hcQ3⟩ :=
    existingTenFifteenPhaseOne k R hk h Q1 hQ1
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro z hz
    apply hW.source_bounded 1 (by decide) z
    rw [h1]
    exact List.mem_append_left [s,5,10,1,2,5] hz)
  have hpref1 : Q1=P1++[s] := by
    have he : Q1++[5,10,1,2,5]=(P1++[s])++[5,10,1,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ1.symm.trans h1
    exact List.append_cancel_right he
  have hq1 : (s+c1)/10=0 := by
    rw [hpref1,exit_append] at hcQ1
    simpa only [exitCarry,c1,C] using hcQ1
  have hsc : s+c1<10 := by omega
  have hm : s%10=s := Nat.mod_eq_of_lt (by omega)
  have hm' : (s+c1)%10=s+c1 := Nat.mod_eq_of_lt hsc
  let t := 2*s+c1
  have hsum : s+c1+s=t := by dsimp only [t]; omega
  have hw1 := hW.window1
  rw [h1] at hw1
  obtain ⟨P2,hP2⟩ := odd_window_split P1 [s,5,10,1,2,5] (C 1) 5
  have h2 : X 2=P2++[t,11,0,3,4,10] := by
    have he := hP2.symm.trans hw1
    change P2++oddTail [s,5,10,1,2,5] c1 5=X 2++[10] at he
    have hf := existingFifteenOddPair s 5 c1 (by decide) (by omega)
    simp only [hq1,hm,hm',hsum,Nat.reduceMul,Nat.add_zero,Nat.reduceAdd] at hf
    rw [hf] at he
    have hh : (P2++[t,11,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro z hz
    apply hW.source_bounded 2 (by decide) z
    rw [h2]
    exact List.mem_append_left [t,11,0,3,4,10] hz)
  have ht18 : t≤18 := hW.source_bounded 2 (by decide) t (by rw [h2]; simp)
  let L := 1+(t+c2)/10+(t+1)%10
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨P3,hP3⟩ := even_window_split P2 [11,0,3,4,10] t (C 2) 1 0 9
  have h3 : X 3=P3++[L,2,3,7,5] := by
    have he := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change P3++evenTail [t,11,0,3,4,10] c2 1 0=X 3++[2] at he
    rw [existingTenFifteenEvenPair t c2 ht18 hc2] at he
    have hh : (P3++[L,2,3,7,5])++[2]=X 3++[2] := by
      simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := exit_bound P3 (C 3) (hW.low_binary 3 (by decide)) (by
    intro z hz
    apply hW.source_bounded 3 (by decide) z
    rw [h3]
    exact List.mem_append_left [L,2,3,7,5] hz)
  have hpref3 : Q3=P3++[L] := by
    have he : Q3++[2,3,7,5]=(P3++[L])++[2,3,7,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
    exact List.append_cancel_right he
  have hq3 : (L+c3)/10=1 := by
    rw [hpref3,exit_append] at hcQ3
    simpa only [exitCarry,c3,C] using hcQ3
  have hshape := existingTenFifteenPrefixBounds s t L c1 c2 c3 hs5 hc1 hc2 hc3 rfl ht18 rfl hq3
  let A := (L+c3)%10+L%10
  have hw3 := hW.window3
  rw [h3] at hw3
  obtain ⟨P4,hP4⟩ := odd_window_split P3 [L,2,3,7,5] (C 3) 2
  have h4 : X 4=P4++[A,5,6,14,10] := by
    have he := hP4.symm.trans hw3
    change P4++oddTail [L,2,3,7,5] c3 2=X 4++[4] at he
    rw [existingTenFifteenOddThree L c3 hq3] at he
    have hh : (P4++[A,5,6,14,10])++[4]=X 4++[4] := by
      simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hA18 : A≤18 := hW.source_bounded 4 (by decide) A (by rw [h4]; simp)
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := exit_bound P4 (C 4) (hW.low_binary 4 (by decide)) (by
    intro z hz
    apply hW.source_bounded 4 (by decide) z
    rw [h4]
    exact List.mem_append_left [A,5,6,14,10] hz)
  let T := 5+(A+c4)/10+A%10
  have hw4 := hW.window4
  rw [h4] at hw4
  obtain ⟨P5,hP5⟩ := even_window_split P4 [5,6,14,10] A (C 4) 0 4 9
  have h5 : X 5=P5++[T,11,11,6] := by
    have he := hP5.symm.trans hw4
    change P5++evenTail [A,5,6,14,10] c4 0 4=X 5++[5] at he
    rw [existingTenFifteenEvenFour A c4 hA18 hc4] at he
    have hh : (P5++[T,11,11,6])++[5]=X 5++[5] := by
      simpa only [T,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hpairs := EightBulkDoubleElevenCorridor.phase_five_double_eleven_options
    0 R P5 T h5 (fun t _htlo hthi => by
      have hcut : rightFrameAtCut 0 t=rightFrameAt t := by
        simpa only [cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
          using right_frame_time 0 t
      have hword : ∀ u, wordAt 0 u=word u := by
        intro u
        simpa only [cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
          using wordAt_time 0 u
      simpa only [hcut,hword] using
        (existingCorridorMiddleEdge k R hk h t (by omega)))
  have hsel := existingTenFifteenSelectFifteen L A T c3 c4 (exitCarry P5 (lowInAt 0 5))
    hshape.1 hshape.2.1 hc3 hc4 hq3 rfl rfl hpairs
  have hs3' : word 3++R 3=P3++[9,2,3,7,5] := by
    simpa only [hsel.1] using h3
  have hs5' : word 5++R 5=P5++[15,11,11,6] := by
    simpa only [hsel.2.2.2.1] using h5
  exact returning_three_five_impossible k R hk h P3 P5
    hs3' hsel.2.1 hs5' hsel.2.2.2.2

/-- The actual ten-root first image has predecessor at least five.
The whole original positive304*k return remains the only family. -/
theorem returning_full_not_fifteen_ten_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[15,9,0,1,10,4]) : False := by
  have hPne : P≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    have hb : (word 0).length=8 := by decide
    simp only [hz,List.length_append,List.length_cons,List.length_nil,hb] at hl
    omega
  obtain ⟨Q,a,hP⟩ : ∃ Q a, P=Q++[a] := by
    rcases List.eq_nil_or_concat P with hz|⟨Q,a,hQ⟩
    · exact False.elim (hPne hz)
    · exact ⟨Q,a,by simpa only [List.concat_eq_append] using hQ⟩
  have hr : word 0++R 0=Q++[a,10+5,9,0,1,10,4] := by
    simpa only [hP,Nat.reduceAdd,List.append_assoc,List.singleton_append] using hroot
  obtain ⟨P1,h1⟩ := EightBulkTenOpeningImages.returning_ten_first_pair
    k R hk h Q a 5 (by decide) hr
  exact returning_phase_one_large_five_impossible k R hk h P1
    (5+(a+exitCarry Q 1)/10+(a+1)%10) (by omega) h1

/-- Free-cap form, retaining the complete physical collar. -/
theorem returning_cap_not_fifteen_ten_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[15,9,0,1,10,4]) : False := by
  apply returning_full_not_fifteen_ten_tail k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

end NeutralNineCap.EightBulkTenFifteenTail
#print axioms NeutralNineCap.EightBulkTenFifteenTail.returning_phase_one_large_five_impossible
#print axioms NeutralNineCap.EightBulkTenFifteenTail.returning_full_not_fifteen_ten_tail
#print axioms NeutralNineCap.EightBulkTenFifteenTail.returning_cap_not_fifteen_ten_tail
