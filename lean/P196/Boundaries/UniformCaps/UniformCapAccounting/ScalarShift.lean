import P196.Boundaries.UniformCaps.UniformCapAccounting.Affine
import P196.Boundaries.UniformCaps.UniformCapAccounting.Parity

namespace N76UniformCapAccounting
open N76UniformCapGluing N76LiteralBridge Agent2Exterior
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def uniformHalf (r t : Nat) : Int := (uniformValue t r / 2:Int)

private theorem uniformHalf_double (r t : Nat) :
    2*uniformHalf r t=(uniformValue t r:Int) := by
  have hh := six_next228 r ((t+227)%228)
  have hn : (((t+227)%228+1)%228)=t%228 := by omega
  rw [hn,sixValue_mod228] at hh
  unfold uniformHalf
  rw [value_eq]
  omega

private theorem uniformHalf_next (r t : Nat) :
    uniformHalf r ((t+1)%228)=(uniformDigit t r:Int) := by
  unfold uniformHalf
  rw [value_eq,digit_eq,six_next228]
  omega

private theorem uniform_digit_decomposition (r t : Nat) :
    (uniformValue t r:Int)=(uniformDigit t r:Int)+9*(uniformCarry t r:Int) := by
  have hc : 9*uniformCarry t r≤uniformValue t r := by
    unfold uniformCarry
    split <;> omega
  unfold uniformDigit
  omega

private theorem coefficient_link (f : CapFrame) (hf : Shape f) :
    2*affineDigitCoefficient f+chargeCoefficient f=2 := by
  have hhs := hf.highSum
  have hts := hf.targetSum
  have hH : f.highLeft0.length=0 ∨ f.highLeft0.length=1 := by omega
  have hM : f.targetLeft.length=0 ∨ f.targetLeft.length=1 := by omega
  rcases hH with hH | hH <;> rcases hM with hM | hM <;>
    simp [affineDigitCoefficient,chargeCoefficient,hH,hM,paritySign]

def affineScalarOffset (r t : Nat) : Int :=
  affineCoefficient t*(uniformCarry t r:Int)+
    (affineData t).2.1*(uniformDigit t r:Int)

/-- The known six-cycle supplies a particular solution of the cap-charge
recurrence.  Only the physical-border constant remains to be added. -/
theorem uniformHalf_step (r t : Nat) :
    uniformHalf r ((t+1)%228)%11 =
      (affineCoefficient t*uniformHalf r t+affineScalarOffset r t)%11 := by
  have hU := uniformHalf_double r t
  have hD := uniform_digit_decomposition r t
  have hf := affineFrameData_sound (t%76) (Nat.mod_lt _ (by decide))
  have hA : chargeCoefficient (tableFrame (t%76))=affineCoefficient t :=
    congrArg Prod.fst hf
  have hB : affineDigitCoefficient (tableFrame (t%76))=(affineData t).2.1 :=
    congrArg (fun x : Int × Int × Int × Int => x.2.1) hf
  have hlink := coefficient_link (tableFrame (t%76))
    (table_shape (t%76) (Nat.mod_lt _ (by decide)))
  rw [hA,hB] at hlink
  rw [uniformHalf_next]
  unfold affineScalarOffset
  have hcases := phaseCoefficient_cases t
  rw [phaseCoefficient_affine] at hcases
  rcases hcases with hC | hC | hC
  · have hb : (affineData t).2.1=2 := by omega
    rw [hC,hb]
    omega
  · have hb : (affineData t).2.1=1 := by omega
    rw [hC,hb]
    omega
  · have hb : (affineData t).2.1=0 := by omega
    rw [hC,hb]
    omega


def affineBorderResidue (K : Nat → Int) (t : Nat) : Int :=
  if t%2=1 then K ((t+227)%228)
  else affineCoefficient ((t+227)%228)*K ((t+226)%228)+K ((t+227)%228)

private def affineGeneralResidue (K : Nat → Int) (r t : Nat) : Int :=
  if t%2=1 then (affineScalarOffset r ((t+227)%228)+K ((t+227)%228))%11
  else (affineCoefficient ((t+227)%228)*
    (affineScalarOffset r ((t+226)%228)+K ((t+226)%228))+
    (affineScalarOffset r ((t+227)%228)+K ((t+227)%228)))%11

private theorem affineGeneralResidue_half (K : Nat → Int) (r : Nat) (t : Fin 228) :
    affineGeneralResidue K r t=(uniformHalf r t+affineBorderResidue K t)%11 := by
  let p := (t.val+227)%228
  let q := (t.val+226)%228
  have ht := t.isLt
  have hpn : (p+1)%228=t.val := by dsimp [p]; omega
  have hqn : (q+1)%228=p := by dsimp [p,q]; omega
  have hP := uniformHalf_step r p
  rw [hpn] at hP
  unfold affineGeneralResidue affineBorderResidue
  by_cases ho : t.val%2=1
  · have he : p%2=0 := by dsimp [p]; omega
    have hz : affineCoefficient p=0 := by
      rw [← phaseCoefficient_affine]
      exact phaseCoefficient_even p he
    rw [hz] at hP
    simp only [Int.zero_mul,Int.zero_add] at hP
    simp only [ho,ite_true]
    change (affineScalarOffset r p+K p)%11=(uniformHalf r t.val+K p)%11
    omega
  · have he : q%2=0 := by dsimp [q]; omega
    have hz : affineCoefficient q=0 := by
      rw [← phaseCoefficient_affine]
      exact phaseCoefficient_even q he
    have hQ := uniformHalf_step r q
    rw [hqn,hz] at hQ
    simp only [Int.zero_mul,Int.zero_add] at hQ
    simp only [ho,ite_false]
    change (affineCoefficient p*(affineScalarOffset r q+K q)+
      (affineScalarOffset r p+K p))%11=
      (uniformHalf r t.val+(affineCoefficient p*K q+K p))%11
    have hcases := phaseCoefficient_cases p
    rw [phaseCoefficient_affine] at hcases
    rcases hcases with hC | hC | hC <;> rw [hC] at hP ⊢ <;> omega

private theorem leftPhaseResidue_half (r : Nat) (t : Fin 228) :
    leftPhaseResidue 13 r t=
      (uniformHalf r t+affineBorderResidue (fun i => (affineData i).2.2.1) t)%11 := by
  rw [leftPhaseResidue_affine]
  exact affineGeneralResidue_half (fun i => (affineData i).2.2.1) r t

private theorem rightPhaseResidue_half (r : Nat) (t : Fin 228) :
    rightPhaseResidue 13 r t=
      (uniformHalf r t+affineBorderResidue (fun i => (affineData i).2.2.2) t)%11 := by
  rw [rightPhaseResidue_affine]
  exact affineGeneralResidue_half (fun i => (affineData i).2.2.2) r t

/-- Changing the bulk rotation changes the forced charge only by the
known half-cell difference.  The physical-border contribution cancels. -/
theorem leftPhaseResidue_rotation_shift (r s : Nat) (t : Fin 228) :
    leftPhaseResidue 13 r t=
      (leftPhaseResidue 13 s t+uniformHalf r t-uniformHalf s t)%11 := by
  rw [leftPhaseResidue_half r t,leftPhaseResidue_half s t]
  omega

theorem rightPhaseResidue_rotation_shift (r s : Nat) (t : Fin 228) :
    rightPhaseResidue 13 r t=
      (rightPhaseResidue 13 s t+uniformHalf r t-uniformHalf s t)%11 := by
  rw [rightPhaseResidue_half r t,rightPhaseResidue_half s t]
  omega

/-- A single certified base-rotation table supplies every rotation and every
odd cap width; the base table is reused without a second numerical decision. -/
theorem returning_left_from_base (r s : Nat) (base : Nat → Int)
    (hbase : ∀ t : Fin 228, leftPhaseResidue 13 s t=base t)
    (Q : Nat → List Nat) (hW : ConstantCapWidth Q) (h : ReturningLeftCap r Q)
    (hodd : (Q 0).length%2=1) (t : Fin 228) :
    alternatingSum (Q t)%11=(base t+uniformHalf r t-uniformHalf s t)%11 := by
  have hs := leftPhaseResidue_rotation_shift r s t
  rw [hbase t] at hs
  exact (returning_left_all_phase_charge r Q hW h t).trans
    ((leftPhaseResidue_same_parity (Q 0).length 13 r t hodd).trans hs)

theorem returning_right_from_base (r s : Nat) (base : Nat → Int)
    (hbase : ∀ t : Fin 228, rightPhaseResidue 13 s t=base t)
    (Q : Nat → List Nat) (hW : ConstantCapWidth Q) (h : ReturningRightCap r Q)
    (hodd : (Q 0).length%2=1) (t : Fin 228) :
    alternatingSum (Q t)%11=(base t+uniformHalf r t-uniformHalf s t)%11 := by
  have hs := rightPhaseResidue_rotation_shift r s t
  rw [hbase t] at hs
  exact (returning_right_all_phase_charge r Q hW h t).trans
    ((rightPhaseResidue_same_parity (Q 0).length 13 r t hodd).trans hs)

theorem checked_left_from_base (r s : Nat) (base : Nat → Int)
    (hbase : ∀ t : Fin 228, leftPhaseResidue 13 s t=base t)
    (rows : List (List Nat)) (hW : ConstantCapWidth (rowFn rows))
    (h : leftRowsB r rows=true) (hodd : (rowFn rows 0).length%2=1) (t : Fin 228) :
    alternatingSum (rowFn rows t)%11=(base t+uniformHalf r t-uniformHalf s t)%11 := by
  exact returning_left_from_base r s base hbase (rowFn rows) hW
    (returning_left_of_checked r rows h) hodd t

theorem checked_right_from_base (r s : Nat) (base : Nat → Int)
    (hbase : ∀ t : Fin 228, rightPhaseResidue 13 s t=base t)
    (rows : List (List Nat)) (hW : ConstantCapWidth (rowFn rows))
    (h : rightRowsB r rows=true) (hodd : (rowFn rows 0).length%2=1) (t : Fin 228) :
    alternatingSum (rowFn rows t)%11=(base t+uniformHalf r t-uniformHalf s t)%11 := by
  exact returning_right_from_base r s base hbase (rowFn rows) hW
    (returning_right_of_checked r rows h) hodd t

#print axioms uniformHalf_step
#print axioms leftPhaseResidue_rotation_shift
#print axioms rightPhaseResidue_rotation_shift
#print axioms returning_left_from_base
#print axioms returning_right_from_base
#print axioms checked_left_from_base
#print axioms checked_right_from_base
end N76UniformCapAccounting
