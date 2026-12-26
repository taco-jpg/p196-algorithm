import P196.Boundaries.UniformCaps.UniformCapAccounting.LeftForced

namespace N76UniformCapAccounting
open Agent2Exterior N76UniformCapGluing N76LiteralBridge
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

/-- Shared collar-digit coefficient at odd cap width. -/
def affineDigitCoefficient (f : CapFrame) : Int :=
  paritySign f.targetLeft.length *
    ((f.highLeft0.length:Int)-2*(f.targetLeft.length:Int))

def affineLeftConstant (f : CapFrame) : Int :=
  paritySign f.targetLeft.length *
    ((f.lowIn:Int)+leftBoundaryCharge f-alternatingSum f.targetLeft)

def affineRightConstant (f : CapFrame) : Int :=
  alternatingSum f.targetRight-paritySign f.targetLeft.length *
    ((f.lowHead0.headD 0:Int)+paritySign f.highLeft0.length *
      (alternatingSum f.highRight0-(f.highIn:Int)))

theorem leftChargeOffset_affine (f : CapFrame) (c d : Nat) (hf : Shape f) :
    leftChargeOffset f c d (d+d) (-1) =
      chargeCoefficient f*(c:Int)+affineDigitCoefficient f*(d:Int)+
        affineLeftConstant f := by
  have hhs := hf.highSum
  have hts := hf.targetSum
  have hH : f.highLeft0.length=0 ∨ f.highLeft0.length=1 := by omega
  have hM : f.targetLeft.length=0 ∨ f.targetLeft.length=1 := by omega
  have hR : f.highRight0.length=1-f.highLeft0.length := by omega
  have hT : f.targetRight.length=1-f.targetLeft.length := by omega
  rcases hH with hH | hH <;> rcases hM with hM | hM <;>
    simp [leftChargeOffset,affineLeftConstant,affineDigitCoefficient,chargeCoefficient,
      hH,hM,hR,hT,paritySign,alternatingSum] <;> omega

theorem rightChargeOffset_affine (f : CapFrame) (c d : Nat) (hf : Shape f) :
    chargeOffset f c d (d+d) (-1) =
      chargeCoefficient f*(c:Int)+affineDigitCoefficient f*(d:Int)+
        affineRightConstant f := by
  have hhs := hf.highSum
  have hts := hf.targetSum
  have hH : f.highLeft0.length=0 ∨ f.highLeft0.length=1 := by omega
  have hM : f.targetLeft.length=0 ∨ f.targetLeft.length=1 := by omega
  have hR : f.highRight0.length=1-f.highLeft0.length := by omega
  have hT : f.targetRight.length=1-f.targetLeft.length := by omega
  rcases hH with hH | hH <;> rcases hM with hM | hM <;>
    simp [chargeOffset,affineRightConstant,affineDigitCoefficient,chargeCoefficient,
      hH,hM,hR,hT,paritySign,alternatingSum] <;> omega

/-- Charge/carry coefficient, digit coefficient, left constant, right constant. -/
def affineFrameFields (f : CapFrame) : Int × Int × Int × Int :=
  (chargeCoefficient f,affineDigitCoefficient f,affineLeftConstant f,affineRightConstant f)

def affineFrameRows : List (Int × Int × Int × Int) :=
  [(0,1,4,4),(2,0,2,0),(0,1,4,1),(2,0,2,0),(0,1,1,1),(2,0,1,0),(0,1,1,4),(-2,2,17,10),(0,1,8,1),(2,0,2,0),(0,1,6,4),(2,0,2,0),(0,1,2,1),(2,0,0,0),(0,1,7,1),(-2,2,2,10),(0,1,3,1),(2,0,1,0),(0,1,3,1),(2,0,2,0),(0,1,0,4),(2,0,0,0),(0,1,6,1),(2,0,1,0),(0,1,1,4),(2,0,0,0),(0,1,-1,1),(2,0,1,0),(0,1,7,1),(2,0,1,0),(0,1,0,1),(2,0,0,0),(0,1,4,1),(2,0,1,0),(0,1,2,4),(2,0,0,0),(0,1,3,1),(-2,2,16,4),(0,1,8,4),(2,0,1,0),(0,1,8,1),(2,0,2,0),(0,1,5,1),(2,0,0,0),(0,1,5,4),(-2,2,16,10),(0,1,7,1),(2,0,2,0),(0,1,2,4),(2,0,1,0),(0,1,1,1),(2,0,0,0),(0,1,3,1),(-2,2,18,10),(0,1,9,1),(2,0,2,0),(0,1,5,1),(2,0,0,0),(0,1,6,4),(2,0,1,0),(0,1,-1,1),(2,0,1,0),(0,1,2,4),(2,0,1,0),(0,1,3,1),(2,0,1,0),(0,1,8,1),(2,0,2,0),(0,1,7,1),(2,0,2,0),(0,1,6,1),(2,0,1,0),(0,1,9,4),(2,0,2,0),(0,1,5,1),(-2,2,12,4)]

private theorem affineFrameRows_checked :
    (List.range 76).all (fun t => decide
      (affineFrameFields (tableFrame t)=affineFrameRows.getD t (0,0,0,0)))=true := by
  decide +kernel

/-- One compact certificate checks both physical border constants and
both shared coefficients against the 76 original frames. -/
theorem affineFrameData_sound (t : Nat) (ht : t<76) :
    affineFrameFields (tableFrame t)=affineFrameRows.getD t (0,0,0,0) := by
  exact of_decide_eq_true ((List.all_eq_true.mp affineFrameRows_checked)
    t (List.mem_range.mpr ht))

def affineData (t : Nat) : Int × Int × Int × Int :=
  affineFrameRows.getD (t%76) (0,0,0,0)

def affineCoefficient (t : Nat) : Int := (affineData t).1

private theorem uniform_next_value (t r : Nat) :
    uniformValue (t+1) r=uniformDigit t r+uniformDigit t r := by
  simpa only [value_eq,digit_eq,sixValue_mod228] using six_next228 r t

theorem phaseCoefficient_affine (t : Nat) :
    phaseCoefficient t=affineCoefficient t := by
  exact congrArg Prod.fst (affineFrameData_sound (t%76) (Nat.mod_lt _ (by decide)))

def affineLeftOffset (r t : Nat) : Int :=
  (affineData t).1*(uniformCarry t r:Int)+
    (affineData t).2.1*(uniformDigit t r:Int)+(affineData t).2.2.1

theorem leftPhaseChargeOffset_affine (r t : Nat) :
    leftPhaseChargeOffset r 13 t=affineLeftOffset r t := by
  have hdata := affineFrameData_sound (t%76) (Nat.mod_lt _ (by decide))
  have hA : chargeCoefficient (tableFrame (t%76))=(affineData t).1 :=
    congrArg Prod.fst hdata
  have hB : affineDigitCoefficient (tableFrame (t%76))=(affineData t).2.1 :=
    congrArg (fun x : Int × Int × Int × Int => x.2.1) hdata
  have hK : affineLeftConstant (tableFrame (t%76))=(affineData t).2.2.1 :=
    congrArg (fun x : Int × Int × Int × Int => x.2.2.1) hdata
  change leftChargeOffset (tableFrame (t%76)) (uniformCarry t r)
    (uniformDigit t r) (uniformValue (t+1) r) (-1)=affineLeftOffset r t
  rw [uniform_next_value, leftChargeOffset_affine _ _ _
    (table_shape (t%76) (Nat.mod_lt _ (by decide))),hA,hB,hK]
  rfl

def affineLeftResidue (r t : Nat) : Int :=
  if t%2=1 then affineLeftOffset r ((t+227)%228)%11
  else (affineCoefficient ((t+227)%228)*affineLeftOffset r ((t+226)%228)+
    affineLeftOffset r ((t+227)%228))%11

theorem leftPhaseResidue_affine (r t : Nat) :
    leftPhaseResidue 13 r t=affineLeftResidue r t := by
  simp only [leftPhaseResidue,affineLeftResidue,
    leftPhaseChargeOffset_affine,phaseCoefficient_affine]

def affineRightOffset (r t : Nat) : Int :=
  (affineData t).1*(uniformCarry t r:Int)+
    (affineData t).2.1*(uniformDigit t r:Int)+(affineData t).2.2.2

theorem rightPhaseChargeOffset_affine (r t : Nat) :
    phaseChargeOffset r 13 t=affineRightOffset r t := by
  have hdata := affineFrameData_sound (t%76) (Nat.mod_lt _ (by decide))
  have hA : chargeCoefficient (tableFrame (t%76))=(affineData t).1 :=
    congrArg Prod.fst hdata
  have hB : affineDigitCoefficient (tableFrame (t%76))=(affineData t).2.1 :=
    congrArg (fun x : Int × Int × Int × Int => x.2.1) hdata
  have hK : affineRightConstant (tableFrame (t%76))=(affineData t).2.2.2 :=
    congrArg (fun x : Int × Int × Int × Int => x.2.2.2) hdata
  change chargeOffset (tableFrame (t%76)) (uniformCarry t r)
    (uniformDigit t r) (uniformValue (t+1) r) (-1)=affineRightOffset r t
  rw [uniform_next_value, rightChargeOffset_affine _ _ _
    (table_shape (t%76) (Nat.mod_lt _ (by decide))),hA,hB,hK]
  rfl

def affineRightResidue (r t : Nat) : Int :=
  if t%2=1 then affineRightOffset r ((t+227)%228)%11
  else (affineCoefficient ((t+227)%228)*affineRightOffset r ((t+226)%228)+
    affineRightOffset r ((t+227)%228))%11

theorem rightPhaseResidue_affine (r t : Nat) :
    rightPhaseResidue 13 r t=affineRightResidue r t := by
  simp only [rightPhaseResidue,affineRightResidue,
    rightPhaseChargeOffset_affine,phaseCoefficient_affine]

#print axioms leftChargeOffset_affine
#print axioms rightChargeOffset_affine
#print axioms affineFrameData_sound
#print axioms phaseCoefficient_affine
#print axioms leftPhaseChargeOffset_affine
#print axioms rightPhaseChargeOffset_affine
#print axioms leftPhaseResidue_affine
#print axioms rightPhaseResidue_affine
end N76UniformCapAccounting
