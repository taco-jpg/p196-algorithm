import P196.UniformSixRelaxationProbe.Query22SixthDepthRigidity

/-! Universal seventh/eighth-depth necessary conditions on the SAME24 arrays.
The actual bit L(6,7) remains free. No low8 or depth9 law, periodic seam,
selected hidden model, or physical realization is assumed. -/
namespace UniformSixRelaxationProbe.Query22SeventhEighthProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
open Query22TwoLapTwentyFourRules Query22FifthDepthProfile Query22SixthDepthRigidity

private theorem right_seventh_anchor
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (a8 : a 8 6=1) (l8 : l 8 6=1) (a9 : a 9 6=11) :
    a 8 7=9 ∧ l 8 7=1 := by
  have b5 := (r.bounds 8 (by decide) 5).2.2
  have b7 := r.bounds 8 (by decide) 7
  have hh : h 8 6=(a 8 6+h 8 5)/10 := r.high 8 (by decide) 6 (by decide) (by decide)
  have q : l 8 6=(a 8 7+l 8 7)/10 := r.low 8 (by decide) 6 (by decide) (by decide)
  have t : a 9 6=(a 8 6+l 8 6)%10+(a 8 7+h 8 6)%10 := r.even 8 (by decide) (by decide) 6 (by decide) (by decide)
  constructor <;> omega

private theorem seventh_bridge
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (a7 : a 7 6=10) (l7 : l 7 6=0) (a8 : a 8 7=9) :
    (a 7 7=4 ∨ a 7 7=9) ∧ l 7 7=0 := by
  have b5 := (r.bounds 7 (by decide) 5).2.2
  have b7 := r.bounds 7 (by decide) 7
  have hh : h 7 6=(a 7 6+h 7 5)/10 := r.high 7 (by decide) 6 (by decide) (by decide)
  have q : l 7 6=(a 7 7+l 7 7)/10 := r.low 7 (by decide) 6 (by decide) (by decide)
  have t : a 8 7=(a 7 7+l 7 7)%10+(a 7 7+h 7 6)%10 := r.odd 7 (by decide) (by decide) 7 (by decide) (by decide)
  constructor <;> omega

private theorem middle_seventh
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (a5 : a 5 6=7) (l5 : l 5 6=1)
    (a6 : a 6 6=15) (a7 : a 7 6=10) :
    a 6 7=4+9*l 6 6 ∧ a 5 7=12+4*l 6 6 ∧ l 5 7=l 6 6 := by
  have b55 := (r.bounds 5 (by decide) 5).2.2
  have b57 := r.bounds 5 (by decide) 7
  have b65 := (r.bounds 6 (by decide) 5).2.2
  have b66 := (r.bounds 6 (by decide) 6).2.1
  have b67 := r.bounds 6 (by decide) 7
  have h5 : h 5 6=(a 5 6+h 5 5)/10 := r.high 5 (by decide) 6 (by decide) (by decide)
  have h6 : h 6 6=(a 6 6+h 6 5)/10 := r.high 6 (by decide) 6 (by decide) (by decide)
  have q5 : l 5 6=(a 5 7+l 5 7)/10 := r.low 5 (by decide) 6 (by decide) (by decide)
  have q6 : l 6 6=(a 6 7+l 6 7)/10 := r.low 6 (by decide) 6 (by decide) (by decide)
  have t6 : a 7 6=(a 6 6+l 6 6)%10+(a 6 7+h 6 6)%10 := r.even 6 (by decide) (by decide) 6 (by decide) (by decide)
  have t5 : a 6 7=(a 5 7+l 5 7)%10+(a 5 7+h 5 6)%10 := r.odd 5 (by decide) (by decide) 7 (by decide) (by decide)
  have bit : l 6 6=0 ∨ l 6 6=1 := by omega
  rcases bit with bit | bit
  all_goals
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem left_sixth
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (a4 : a 4 5=2+9*l 4 4) (a5 : a 5 5=7) :
    a 4 6=5+9*l 4 5 ∧ h 4 6=l 4 5 := by
  have b4 := r.bounds 4 (by decide) 4
  have b5 := r.bounds 4 (by decide) 5
  have b6 := r.bounds 4 (by decide) 6
  have h5 : h 4 5=(a 4 5+h 4 4)/10 := r.high 4 (by decide) 5 (by decide) (by decide)
  have h6 : h 4 6=(a 4 6+h 4 5)/10 := r.high 4 (by decide) 6 (by decide) (by decide)
  have q5 : l 4 5=(a 4 6+l 4 6)/10 := r.low 4 (by decide) 5 (by decide) (by decide)
  have t5 : a 5 5=(a 4 5+l 4 5)%10+(a 4 6+h 4 5)%10 := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
  have bit : l 4 4=0 ∨ l 4 4=1 := by omega
  rcases bit with bit | bit
  all_goals
    constructor <;> omega

private theorem left_seventh
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (a4 : a 4 6=5+9*l 4 5) (h4 : h 4 6=l 4 5)
    (a5 : a 5 6=7) :
    a 4 7=2+9*l 4 6 := by
  have b5 := (r.bounds 4 (by decide) 5).2.1
  have b6 := (r.bounds 4 (by decide) 6).2.1
  have b7 := r.bounds 4 (by decide) 7
  have q6 : l 4 6=(a 4 7+l 4 7)/10 := r.low 4 (by decide) 6 (by decide) (by decide)
  have t6 : a 5 6=(a 4 6+l 4 6)%10+(a 4 7+h 4 6)%10 := r.even 4 (by decide) (by decide) 6 (by decide) (by decide)
  have bit : l 4 5=0 ∨ l 4 5=1 := by omega
  rcases bit with bit | bit <;> omega

private theorem left_eighth_anchor
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (a4 : a 4 7=2+9*l 4 6) (a5 : a 5 7=12+4*l 6 6) :
    l 4 6=0 ∧ l 6 6=0 ∧ l 4 7=1 ∧
    a 4 8=9 ∧ l 4 8=1 ∧ h 4 8=0 := by
  have b46 := r.bounds 4 (by decide) 6
  have b47 := r.bounds 4 (by decide) 7
  have b48 := r.bounds 4 (by decide) 8
  have b66 := (r.bounds 6 (by decide) 6).2.1
  have h7 : h 4 7=(a 4 7+h 4 6)/10 := r.high 4 (by decide) 7 (by decide) (by decide)
  have h8 : h 4 8=(a 4 8+h 4 7)/10 := r.high 4 (by decide) 8 (by decide) (by decide)
  have q7 : l 4 7=(a 4 8+l 4 8)/10 := r.low 4 (by decide) 7 (by decide) (by decide)
  have t7 : a 5 7=(a 4 7+l 4 7)%10+(a 4 8+h 4 7)%10 := r.even 4 (by decide) (by decide) 7 (by decide) (by decide)
  have bit : l 4 6=0 ∨ l 4 6=1 := by omega
  rcases bit with bit | bit
  · refine ⟨bit,?_,?_,?_,?_,?_⟩ <;> omega
  · exfalso
    omega

private theorem middle_eighth
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (a5 : a 5 7=12) (l5 : l 5 7=0)
    (a6 : a 6 7=4) (a7 : a 7 7=4 ∨ a 7 7=9) :
    a 7 7=9 ∧
    a 5 8=2+4*l 6 7 ∧ l 5 8=l 6 7 ∧ h 5 8=0 ∧
    a 6 8=5+9*l 6 7 ∧ h 6 8=l 6 7 := by
  have b56 := (r.bounds 5 (by decide) 6).2.2
  have b58 := r.bounds 5 (by decide) 8
  have b66 := (r.bounds 6 (by decide) 6).2.2
  have b67 := (r.bounds 6 (by decide) 7).2.1
  have b68 := r.bounds 6 (by decide) 8
  have h57 : h 5 7=(a 5 7+h 5 6)/10 := r.high 5 (by decide) 7 (by decide) (by decide)
  have h58 : h 5 8=(a 5 8+h 5 7)/10 := r.high 5 (by decide) 8 (by decide) (by decide)
  have h67 : h 6 7=(a 6 7+h 6 6)/10 := r.high 6 (by decide) 7 (by decide) (by decide)
  have h68 : h 6 8=(a 6 8+h 6 7)/10 := r.high 6 (by decide) 8 (by decide) (by decide)
  have q57 : l 5 7=(a 5 8+l 5 8)/10 := r.low 5 (by decide) 7 (by decide) (by decide)
  have q67 : l 6 7=(a 6 8+l 6 8)/10 := r.low 6 (by decide) 7 (by decide) (by decide)
  have t67 : a 7 7=(a 6 7+l 6 7)%10+(a 6 8+h 6 7)%10 := r.even 6 (by decide) (by decide) 7 (by decide) (by decide)
  have t58 : a 6 8=(a 5 8+l 5 8)%10+(a 5 8+h 5 7)%10 := r.odd 5 (by decide) (by decide) 8 (by decide) (by decide)
  rcases a7 with a7 | a7
  · exfalso
    omega
  · have bit : l 6 7=0 ∨ l 6 7=1 := by omega
    rcases bit with bit | bit
    all_goals
      refine ⟨a7,?_,?_,?_,?_,?_⟩ <;> omega

def SeventhCoefficients (a : Nat → Nat → Nat) : Prop :=
  a 4 7=2 ∧ a 5 7=12 ∧ a 6 7=4 ∧ a 7 7=9 ∧ a 8 7=9

def SeventhInlets (l : Nat → Nat → Nat) : Prop :=
  l 4 6=0 ∧ l 6 6=0 ∧ l 4 7=1 ∧ l 5 7=0 ∧ l 7 7=0 ∧ l 8 7=1

def EighthProfile (a l h : Nat → Nat → Nat) : Prop :=
  a 4 8=9 ∧ l 4 8=1 ∧ h 4 8=0 ∧
  a 5 8=2+4*l 6 7 ∧ l 5 8=l 6 7 ∧ h 5 8=0 ∧
  a 6 8=5+9*l 6 7 ∧ h 6 8=l 6 7

theorem seventh_eighth_profile (a l h : Nat → Nat → Nat)
    (r : Rules a l h)
    (hv : Query22TwoLapFiniteModel.Values a)
    (hl : Query22TwoLapFiniteModel.Inlets l) :
    SeventhCoefficients a ∧ SeventhInlets l ∧ EighthProfile a l h := by
  obtain ⟨ev,od⟩ := fifth_depth_profile a l h r hv hl
  rcases ev with ⟨_,_,e4,_⟩
  rcases od with ⟨_,_,o5,_⟩
  obtain ⟨bits,cs,ls,_⟩ := sixth_depth_rigidity a l h r hv hl
  rcases bits with ⟨bit6,_⟩
  rcases cs with ⟨a56,a66,a76,a86,a96,_⟩
  rcases ls with ⟨l56,l76,l86,_⟩
  have a55 : a 5 5=7 := by have := o5.1; omega
  obtain ⟨a87,l87⟩ := right_seventh_anchor a l h r a86 l86 a96
  obtain ⟨a77alt,l77⟩ := seventh_bridge a l h r a76 l76 a87
  obtain ⟨a67p,a57p,l57p⟩ := middle_seventh a l h r a56 l56 a66 a76
  obtain ⟨a46,h46⟩ := left_sixth a l h r e4 a55
  have a47p := left_seventh a l h r a46 h46 a56
  obtain ⟨l46,l66,l47,a48,l48,h48⟩ := left_eighth_anchor a l h r a47p a57p
  have a47 : a 4 7=2 := by omega
  have a57 : a 5 7=12 := by omega
  have l57 : l 5 7=0 := by omega
  have a67 : a 6 7=4 := by omega
  obtain ⟨a77,a58,l58,h58,a68,h68⟩ :=
    middle_eighth a l h r a57 l57 a67 a77alt
  exact ⟨⟨a47,a57,a67,a77,a87⟩,
    ⟨l46,l66,l47,l57,l77,l87⟩,
    ⟨a48,l48,h48,a58,l58,h58,a68,h68⟩⟩

#print axioms UniformSixRelaxationProbe.Query22SeventhEighthProfile.seventh_eighth_profile
end UniformSixRelaxationProbe.Query22SeventhEighthProfile
