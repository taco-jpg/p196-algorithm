import P196.Boundaries.UniformCaps.UniformCapAccounting.LeftPhase
import P196.Boundaries.UniformCaps.UniformCapAccounting.Forced

namespace N76UniformCapAccounting

open N76LiteralBridge N76UniformCapGluing Agent2Exterior

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def leftPhaseResidue (width r t : Nat) : Int :=
  if t%2=1 then leftPhaseChargeOffset r width ((t+227)%228)%11
  else (phaseCoefficient ((t+227)%228)*leftPhaseChargeOffset r width ((t+226)%228)+
    leftPhaseChargeOffset r width ((t+227)%228))%11

/-- Every actual cap row has a forced charge.  Shifted frames reset it;
the next aligned frame propagates it.  Wrapped predecessors use the genuine
227-to-zero return, preserving three independently indexed 76-phase laps. -/
theorem returning_left_all_phase_charge (r : Nat) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (h : ReturningLeftCap r Q) (t : Fin 228) :
    alternatingSum (Q t)%11=leftPhaseResidue (Q 0).length r t := by
  let p := (t.val+227)%228
  let q := (t.val+226)%228
  have hp : p<228 := Nat.mod_lt _ (by decide)
  have hq : q<228 := Nat.mod_lt _ (by decide)
  have ht := t.isLt
  have hpn : (p+1)%228=t.val := by dsimp [p]; omega
  have hqn : (q+1)%228=p := by dsimp [p,q]; omega
  have hP := returning_left_charge_step r Q hW h p hp
  rw [hpn] at hP
  unfold leftPhaseResidue
  by_cases ho : t.val%2=1
  · have he : p%2=0 := by dsimp [p]; omega
    have hz := phaseCoefficient_even p he
    simpa only [ho,ite_true,hz,Int.zero_mul,Int.zero_add,p] using hP
  · have he : q%2=0 := by dsimp [q]; omega
    have hz := phaseCoefficient_even q he
    have hQ := returning_left_charge_step r Q hW h q hq
    rw [hqn,hz] at hQ
    simp only [Int.zero_mul,Int.zero_add] at hQ
    simp only [ho,ite_false]
    change alternatingSum (Q t.val)%11=
      (phaseCoefficient p*leftPhaseChargeOffset r (Q 0).length q+
        leftPhaseChargeOffset r (Q 0).length p)%11
    rcases phaseCoefficient_cases p with hC | hC | hC <;>
      rw [hC] at hP ⊢ <;> omega

theorem checked_left_all_phase_charge (r : Nat) (rows : List (List Nat))
    (hW : ConstantCapWidth (rowFn rows)) (h : leftRowsB r rows=true) (t : Fin 228) :
    alternatingSum (rowFn rows t)%11=
      leftPhaseResidue (rowFn rows 0).length r t := by
  exact returning_left_all_phase_charge r (rowFn rows) hW
    (returning_left_of_checked r rows h) t

#print axioms returning_left_all_phase_charge
#print axioms checked_left_all_phase_charge
end N76UniformCapAccounting
