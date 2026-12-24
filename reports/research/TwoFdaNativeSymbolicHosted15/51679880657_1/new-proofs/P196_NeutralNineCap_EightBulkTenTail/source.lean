import P196.NeutralNineCap.EightBulkTenPhaseTwo
import P196.NeutralNineCap.EightBulkTenRefinedPredecessors

/-! The true return and its actual opening carries feed the local
phase2…14 obstruction. The unspecified root prefix is arbitrary.
This strengthens the earlier leading-nine/matched-bulk exclusions;
it does not assert an obstruction for an unrelated carry projection. -/
namespace NeutralNineCap.EightBulkTenTail

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- A complete positive whole-clock return cannot have this full root suffix.
No fixed width, copied bulk prefix, or independently selected carry is assumed. -/
theorem returning_full_not_ten_tail (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[10,9,0,1,1,4]) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hPn : P≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    change (wordAt 0 0++R 0).length=(P++[10,9,0,1,1,4]).length at hl
    simp only [hz,List.length_append,EightBulkWidth.wordAt_length,
      List.length_cons,List.length_nil] at hl
    omega
  rcases List.eq_nil_or_concat P with hz|⟨P0,a,hP⟩
  · exact False.elim (hPn hz)
  · rw [List.concat_eq_append] at hP
    have hs0 : X 0=P0++[a,10,9,0,1,1,4] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    have haopts :=
      EightBulkTenRefinedPredecessors.returning_full_ten_predecessor_eight_seventeen
        k R hk h P0 a hs0
    have ha : a≤18 := hW.source_bounded 0 (by decide) a (by rw [hs0]; simp)
    let c0 := exitCarry P0 (C 0)
    have hc0 : c0≤1 := exit_bound P0 (C 0) (hW.low_binary 0 (by decide)) (by
      intro b hb
      apply hW.source_bounded 0 (by decide) b
      rw [hs0]
      exact List.mem_append_left [a,10,9,0,1,1,4] hb)
    have hs : (a+c0)/10+(a+1)%10=9 := by
      rcases haopts with ha8|ha17
      · have hd : (a+c0)/10=0 := Nat.div_eq_of_lt (by omega)
        rw [hd,ha8] <;> rfl
      · have hd : (a+c0)/10=1 := by omega
        rw [hd,ha17] <;> rfl
    have hw0 := hW.window0
    rw [hs0] at hw0
    obtain ⟨P1,hP1⟩ := even_window_split P0 [10,9,0,1,1,4] a (C 0) 1 0 9
    have hs1 : X 1=P1++[9,0,10,1,2,5] := by
      have he := hP1.symm.trans (by simpa only [Nat.zero_add] using hw0)
      change P1++evenTail [a,10,9,0,1,1,4] c0 1 0=X 1++[5] at he
      have hf := existingTenPrefixFirstPair a 0 c0 ha (by decide) hc0
      simp only [Nat.zero_add,Nat.add_zero,hs] at hf
      rw [hf] at he
      have hh : (P1++[9,0,10,1,2,5])++[5]=X 1++[5] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    obtain ⟨Q1,_,_,hQ1,hcQ1,_,_,_,_⟩ :=
      EightBulkTenCorridor.returning_full_ten_corridor k R hk h P hroot
    have hpref : Q1=P1++[9] := by
      have he : Q1++[0,10,1,2,5]=(P1++[9])++[0,10,1,2,5] := by
        simpa only [List.append_assoc,List.singleton_append] using hQ1.symm.trans hs1
      exact List.append_cancel_right he
    let c1 := exitCarry P1 (C 1)
    have hc1 : c1≤1 := exit_bound P1 (C 1) (hW.low_binary 1 (by decide)) (by
      intro b hb
      apply hW.source_bounded 1 (by decide) b
      rw [hs1]
      exact List.mem_append_left [9,0,10,1,2,5] hb)
    have hcarry : (9+c1)/10=1 := by
      rw [hpref,exit_append] at hcQ1
      simpa only [exitCarry,c1,C] using hcQ1
    have hc11 : c1=1 := by omega
    have hw1 := hW.window1
    rw [hs1] at hw1
    obtain ⟨P2,hP2⟩ := odd_window_split P1 [9,0,10,1,2,5] (C 1) 5
    have hs2 : X 2=P2++[9,2,0,3,4,10] := by
      have he := hP2.symm.trans hw1
      change P2++oddTail [9,0,10,1,2,5] c1 5=X 2++[10] at he
      rw [hc11] at he
      have hf : oddTail [9,0,10,1,2,5] 1 5=[9,2,0,3,4,10,10] := rfl
      rw [hf] at he
      have hh : (P2++[9,2,0,3,4,10])++[10]=X 2++[10] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    apply EightBulkTenPhaseTwo.phase_two_nine_two_suffix_impossible 0 R P2 hs2
    intro t _ht0 ht1
    have hcut : rightFrameAtCut 0 t=rightFrameAt t := by
      simpa only [cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
        using right_frame_time 0 t
    have hword : ∀ u, wordAt 0 u=word u := by
      intro u
      simpa only [cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
        using wordAt_time 0 u
    simpa only [hcut,hword] using
      (existingCorridorMiddleEdge k R hk h t (by omega))

/-- The full collar remains in the arbitrary prefix in the free-cap version. -/
theorem returning_cap_not_ten_tail (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[10,9,0,1,1,4]) : False := by
  apply returning_full_not_ten_tail k R hk h (word 0++P)
  rw [hroot,List.append_assoc]

#print axioms returning_full_not_ten_tail
#print axioms returning_cap_not_ten_tail
end NeutralNineCap.EightBulkTenTail
