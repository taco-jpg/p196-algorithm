import P196.W20ScalarT240.Terminal65ThirteenEightTenFifthActual
import P196.W20ScalarT240.Terminal69OneFiveClosedActual

namespace W20ScalarT240.Terminal65ThirteenEightTenSevenHigh
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196LateLowerEdge
private abbrev take_value := p196SeventyThreeFourteenTakeValue

private theorem seven_low_row69 : ∀ b c d : Fin 2,
    Terminal65ThirteenEightTenFifth.row69 7 0 b c d=[12,10,1,4+c.val] := by
  decide +kernel

theorem caps_phase65_thirteen_eight_ten_seven_low_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+65) []).take 5=[5,13,8,10,7])
    (low : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=0) :
    False := by
  have entry4 : (rows.getD (base+65) []).take 4=[5,13,8,10] := by
    simpa only [List.take_take,Nat.min_eq_left (by decide : 4≤5)]
      using congrArg (List.take 4) entry
  obtain ⟨w,a,b,c,d,prior⟩ :=
    Terminal65ThirteenEightTenFifth.caps_phase65_thirteen_eight_ten_fifth_profile
      width rows hc base hb entry4
  have wseven : w.val=7 := prior.wval.trans (take_value _ _ 5 4 (by decide) entry)
  have weq : w=(7 : Fin 19) := Fin.ext wseven
  have azero : a.val=0 := prior.acut.trans low
  have aeq : a=(0 : Fin 2) := Fin.ext azero
  subst w
  subst a
  have q69 : (rows.getD (base+69) []).take 4=[12,10,1,4+c.val] :=
    prior.q69.trans (seven_low_row69 b c d)
  have small69 : (rows.getD (base+69) []).take 3=[12,10,1] := by
    simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤4)]
      using congrArg (List.take 3) q69
  have value69 : (rows.getD (base+69) []).getD 3 0=4+c.val :=
    take_value _ _ 4 3 (by decide) q69
  have retained69 := Terminal69OneFourthRefined.caps_phase69_one_fourth_refined_profile
    width rows hc base hb small69
  have domain := retained69.fourth69
  rw [value69] at domain
  have cb := c.isLt
  have cone : c.val=1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at domain
    omega
  have forbidden : (rows.getD (base+69) []).take 4=[12,10,1,5] := by
    simpa only [cone] using q69
  exact Terminal69OneFiveClosed.caps_phase69_one_five_excluded
    width rows hc base hb forbidden

theorem caps_phase65_thirteen_eight_ten_seven_high_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+65) []).take 5=[5,13,8,10,7]) :
    ∃ b c d : Fin 2,
      Terminal65ThirteenEightTenFifth.ActualProfile rows base 7 1 b c d := by
  have entry4 : (rows.getD (base+65) []).take 4=[5,13,8,10] := by
    simpa only [List.take_take,Nat.min_eq_left (by decide : 4≤5)]
      using congrArg (List.take 4) entry
  obtain ⟨w,a,b,c,d,prior⟩ :=
    Terminal65ThirteenEightTenFifth.caps_phase65_thirteen_eight_ten_fifth_profile
      width rows hc base hb entry4
  have wseven : w.val=7 := prior.wval.trans (take_value _ _ 5 4 (by decide) entry)
  have weq : w=(7 : Fin 19) := Fin.ext wseven
  have aone : a.val=1 := by
    have ab := a.isLt
    by_cases azero : a.val=0
    · have low : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=0 :=
        prior.acut.symm.trans azero
      exact False.elim
        (caps_phase65_thirteen_eight_ten_seven_low_excluded width rows hc base hb entry low)
    · omega
  have aeq : a=(1 : Fin 2) := Fin.ext aone
  subst w
  subst a
  exact ⟨b,c,d,prior⟩

theorem caps_phase65_thirteen_eight_ten_seven_cut5
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+65) []).take 5=[5,13,8,10,7]) :
    highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=1 := by
  obtain ⟨b,c,d,p⟩ :=
    caps_phase65_thirteen_eight_ten_seven_high_profile width rows hc base hb entry
  exact p.acut.symm

#print axioms caps_phase65_thirteen_eight_ten_seven_low_excluded
#print axioms caps_phase65_thirteen_eight_ten_seven_high_profile
#print axioms caps_phase65_thirteen_eight_ten_seven_cut5
end W20ScalarT240.Terminal65ThirteenEightTenSevenHigh
