import P196.Boundaries.UniformCaps.UniformCapAccounting.Phase

namespace N76UniformCapAccounting

open N76LiteralBridge N76UniformCapGluing Agent2Exterior

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem table_alignment : ∀ i : Fin 76,
    (tableFrame i).highLeft0.length=1-i.val%2 := by decide

theorem phaseCoefficient_even (t : Nat) (ht : t%2=0) : phaseCoefficient t=0 := by
  have hm : (t%76)%2=0 := by omega
  have hh := table_alignment ⟨t%76,Nat.mod_lt _ (by decide)⟩
  simp only [Fin.val_mk,hm,Nat.sub_zero] at hh
  simp only [phaseCoefficient,chargeCoefficient,hh,paritySign]
  simp

theorem phaseCoefficient_cases (t : Nat) :
    phaseCoefficient t = -2 ∨ phaseCoefficient t = 0 ∨ phaseCoefficient t = 2 := by
  rcases paritySign_cases (tableFrame (t%76)).targetLeft.length with ha | ha <;>
    rcases paritySign_cases (tableFrame (t%76)).highLeft0.length with hb | hb <;>
    simp [phaseCoefficient,chargeCoefficient,ha,hb]

def rightPhaseResidue (width r t : Nat) : Int :=
  if t%2=1 then phaseChargeOffset r width ((t+227)%228)%11
  else (phaseCoefficient ((t+227)%228)*phaseChargeOffset r width ((t+226)%228)+
    phaseChargeOffset r width ((t+227)%228))%11

/-- Every actual cap row has a forced charge.  Shifted frames reset it;
the next aligned frame propagates it.  Wrapped predecessors use the genuine
227-to-zero return, preserving three independently indexed 76-phase laps. -/
theorem returning_right_all_phase_charge (r : Nat) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (h : ReturningRightCap r Q) (t : Fin 228) :
    alternatingSum (Q t)%11=rightPhaseResidue (Q 0).length r t := by
  let p := (t.val+227)%228
  let q := (t.val+226)%228
  have hp : p<228 := Nat.mod_lt _ (by decide)
  have hq : q<228 := Nat.mod_lt _ (by decide)
  have ht := t.isLt
  have hpn : (p+1)%228=t.val := by dsimp [p]; omega
  have hqn : (q+1)%228=p := by dsimp [p,q]; omega
  have hP := returning_right_charge_step r Q hW h p hp
  rw [hpn] at hP
  unfold rightPhaseResidue
  by_cases ho : t.val%2=1
  · have he : p%2=0 := by dsimp [p]; omega
    have hz := phaseCoefficient_even p he
    simpa only [ho,ite_true,hz,Int.zero_mul,Int.zero_add,p] using hP
  · have he : q%2=0 := by dsimp [q]; omega
    have hz := phaseCoefficient_even q he
    have hQ := returning_right_charge_step r Q hW h q hq
    rw [hqn,hz] at hQ
    simp only [Int.zero_mul,Int.zero_add] at hQ
    simp only [ho,ite_false]
    change alternatingSum (Q t.val)%11=
      (phaseCoefficient p*phaseChargeOffset r (Q 0).length q+
        phaseChargeOffset r (Q 0).length p)%11
    rcases phaseCoefficient_cases p with hC | hC | hC <;>
      rw [hC] at hP ⊢ <;> omega

theorem checked_right_all_phase_charge (r : Nat) (rows : List (List Nat))
    (hW : ConstantCapWidth (rowFn rows)) (h : rightRowsB r rows=true) (t : Fin 228) :
    alternatingSum (rowFn rows t)%11=
      rightPhaseResidue (rowFn rows 0).length r t := by
  exact returning_right_all_phase_charge r (rowFn rows) hW
    (returning_right_of_checked r rows h) t

#print axioms phaseCoefficient_even
#print axioms phaseCoefficient_cases
#print axioms returning_right_all_phase_charge
#print axioms checked_right_all_phase_charge
end N76UniformCapAccounting
