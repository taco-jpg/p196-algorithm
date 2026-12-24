import Lean.PrivateName
import P196.NeutralNineCap.EightBulkSeventeenElevenOptions
import P196.NeutralNineCap.EightBulkSeventeenSecondPredecessors

/-! The actual phase3 predecessor9 or10 reduces the six phase5
carry pairs to two, preserving each complete row and its own prefix. -/
namespace NeutralNineCap.EightBulkSeventeenFiveSeven
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

macro "existingFiveSevenOddThree" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSeventeenElevenBridge
    `NeutralNineCap.EightBulkSeventeenElevenBridge.odd_three))
macro "existingFiveSevenEvenFour" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSeventeenElevenBridge
    `NeutralNineCap.EightBulkSeventeenElevenBridge.even_four))

private theorem phase_four_options (S c w : Nat)
    (hS : S=9 ∨ S=10) (hc : c≤1) (hq : (S+c)/10=1)
    (hw : w=(S+c)%10+S%10) : w=0 ∨ w=1 ∨ w=9 := by
  rcases hS with h9|h10
  · have hc1 : c=1 := by omega
    right
    right
    omega
  · have hm : (S+c)%10=c := by omega
    have hz : S%10=0 := by omega
    omega

private theorem phase_five_range (w c D : Nat)
    (hw : w=0 ∨ w=1 ∨ w=9) (hc : c≤1)
    (hD : D=5+(w+c)/10+(w+1)%10) : D=5 ∨ D=6 ∨ D=7 := by
  rcases hw with rfl|rfl|rfl <;> omega

private theorem two_options (D c : Nat) (hD : D=5 ∨ D=6 ∨ D=7)
    (hopt : EightBulkElevenPredecessorArithmetic.Options D c) :
    (D=5 ∧ c=0) ∨ (D=7 ∧ c=1) := by
  unfold EightBulkElevenPredecessorArithmetic.Options at hopt
  omega

/-- The actual phase3 prefix9 or10 forces two correlated phase5 pairs.
The original complete positive304*k return is retained. -/
theorem returning_phase_three_nine_ten_five_seven
    (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (S : Nat)
    (hsource : word 3++R 3=P++[S,7,7,3,7,5])
    (hS : S=9 ∨ S=10)
    (hcarry : exitCarry (P++[S]) 0=1) :
    ∃ P5 D, word 5++R 5=P5++[D,11,11,11,6] ∧
      ((D=5 ∧ exitCarry P5 (lowInAt 0 5)=0) ∨
       (D=7 ∧ exitCarry P5 (lowInAt 0 5)=1)) := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 3=P++[S,7,7,3,7,5] at hsource
  let c3 := exitCarry P (C 3)
  have hc3 : c3≤1 := exit_bound P (C 3) (hW.low_binary 3 (by decide)) (by
    intro z hz
    apply hW.source_bounded 3 (by decide) z
    rw [hsource]
    exact List.mem_append_left [S,7,7,3,7,5] hz)
  have hq : (S+c3)/10=1 := by
    rw [exit_append] at hcarry
    simpa only [exitCarry,c3,C] using hcarry
  let w := (S+c3)%10+S%10
  have hwopts : w=0 ∨ w=1 ∨ w=9 :=
    phase_four_options S c3 w hS hc3 hq rfl
  have hw3 := hW.window3
  rw [hsource] at hw3
  obtain ⟨P4,hP4⟩ := odd_window_split P [S,7,7,3,7,5] (C 3) 2
  have hs4 : X 4=P4++[w,15,14,6,14,10] := by
    have he := hP4.symm.trans hw3
    change P4++oddTail [S,7,7,3,7,5] c3 2=X 4++[4] at he
    rw [existingFiveSevenOddThree S c3 hq] at he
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
  have hDopts : D=5 ∨ D=6 ∨ D=7 := phase_five_range w c4 D hwopts hc4 rfl
  have hD : 5≤D := by omega
  have hw4 := hW.window4
  rw [hs4] at hw4
  obtain ⟨P5,hP5⟩ := even_window_split P4 [15,14,6,14,10] w (C 4) 0 4 9
  have hs5 : X 5=P5++[D,11,11,11,6] := by
    have he := hP5.symm.trans hw4
    change P5++evenTail [w,15,14,6,14,10] c4 0 4=X 5++[5] at he
    rw [existingFiveSevenEvenFour w c4 hw hc4] at he
    have hh : (P5++[D,11,11,11,6])++[5]=X 5++[5] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hopt : EightBulkElevenPredecessorArithmetic.Options D
      (exitCarry P5 (lowInAt 0 5)) := by
    apply EightBulkElevenPredecessors.phase_five_eleven_predecessor_options
      0 R P5 D hD hs5
    intro t _htlo hthi
    have he := existingCorridorMiddleEdge k R hk h t
      (Nat.lt_of_le_of_lt hthi (by decide : 18<19))
    simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
      Nat.zero_mod,Nat.add_zero] using he
  exact ⟨P5,D,hs5,two_options D _ hDopts hopt⟩

/-- Every full root17 return reaches one of the two correlated phase5
pairs. The retained eight-cell bulk supplies the two earlier coefficients. -/
theorem returning_full_seventeen_five_seven
    (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[17,9,0,1,1,4]) :
    ∃ P5 D, word 5++R 5=P5++[D,11,11,11,6] ∧
      ((D=5 ∧ exitCarry P5 (lowInAt 0 5)=0) ∨
       (D=7 ∧ exitCarry P5 (lowInAt 0 5)=1)) := by
  have hlen : 2≤P.length := by
    have hl := congrArg List.length hroot
    have hbulk : (word 0).length=8 := by decide
    simp only [List.length_append,List.length_cons,List.length_nil,hbulk] at hl
    omega
  have hPne : P≠[] := by intro hz; simp only [hz,List.length_nil] at hlen; omega
  obtain ⟨Q,a,hP⟩ : ∃ Q a, P=Q++[a] := by
    rcases List.eq_nil_or_concat P with hz|⟨Q,a,hQ⟩
    · exact False.elim (hPne hz)
    · exact ⟨Q,a,by simpa only [List.concat_eq_append] using hQ⟩
  have hQne : Q≠[] := by
    intro hz
    rw [hP,hz] at hlen
    simp only [List.nil_append,List.length_cons,List.length_nil] at hlen
    omega
  obtain ⟨T,z,hQ⟩ : ∃ T z, Q=T++[z] := by
    rcases List.eq_nil_or_concat Q with hz|⟨T,z,hT⟩
    · exact False.elim (hQne hz)
    · exact ⟨T,z,by simpa only [List.concat_eq_append] using hT⟩
  have hroot2 : word 0++R 0=T++[z,a,17,9,0,1,1,4] := by
    simpa only [hP,hQ,List.append_assoc,List.singleton_append] using hroot
  have himages :=
    (EightBulkSeventeenSecondPredecessors.returning_full_seventeen_second_corridor
      k R hk h T z a hroot2).2.2.2
  obtain ⟨_,_,P3,S,_,_,h3,hS,_,hc3⟩ := himages
  exact returning_phase_three_nine_ten_five_seven k R hk h P3 S h3 hS hc3

/-- The free-cap form retains the whole actual bulk in the proof. -/
theorem returning_cap_seventeen_five_seven
    (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : R 0=P++[17,9,0,1,1,4]) :
    ∃ P5 D, word 5++R 5=P5++[D,11,11,11,6] ∧
      ((D=5 ∧ exitCarry P5 (lowInAt 0 5)=0) ∨
       (D=7 ∧ exitCarry P5 (lowInAt 0 5)=1)) := by
  apply returning_full_seventeen_five_seven k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_seventeen_five_seven
#print axioms returning_cap_seventeen_five_seven

#print axioms returning_phase_three_nine_ten_five_seven
end NeutralNineCap.EightBulkSeventeenFiveSeven
