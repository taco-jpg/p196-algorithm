import P196.NeutralNineCap.EightBulkLateTerminalBoundary

/-! Exact integer carry flux on the original moving E8 columns.
The crop is retained in the moving anchor. This is an exact recurrence,
not a sign assertion or an existence theorem. SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkFourStepCarryFlux
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkLateTerminalBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

def linearCell (k : Nat) (R : Nat → List Nat) (t : Nat)
    (s : Nat → Nat) (i d : Nat) : Int :=
  if (t+i)%2=0 then
    (column k R t s i d:Int)+(column k R t s i (d+1):Int)
  else 2*(column k R t s i d:Int)

/-- Signed carry terms, all from the same actual source row. -/
def carryFlux (k : Nat) (R : Nat → List Nat) (t : Nat)
    (s : Nat → Nat) (i d : Nat) : Int :=
  if (t+i)%2=0 then
    (lowColumn k R t s i d:Int)+(highColumn k R t s i d:Int)-
      10*((lowColumn k R t s i (d-1):Int)+(highColumn k R t s i (d+1):Int))
  else
    (lowColumn k R t s i d:Int)+(highColumn k R t s i (d-1):Int)-
      10*((lowColumn k R t s i (d-1):Int)+(highColumn k R t s i d:Int))

private theorem residue_balance (a b l h lo hi y : Nat)
    (low : lo=(a+l)/10) (high : hi=(b+h)/10)
    (step : y=(a+l)%10+(b+h)%10) :
    (y:Int)=(a:Int)+(b:Int)+(l:Int)+(h:Int)-10*((lo:Int)+(hi:Int)) := by
  omega

/-- Original cropped edge, valid even when the anchor equals row length.
Every displayed column is still strictly inside its source or target. -/
theorem returning_column_flux_step
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (t : Nat) (s : Nat → Nat) (i d : Nat)
    (hd : 1≤d) (hdsource : d<s i) (hdtarget : d≤s (i+1))
    (source : s i≤(fullRow k R (t+i)).length)
    (target : s (i+1)≤(fullRow k R (t+(i+1))).length)
    (crop : s (i+1)+(rightFrameAt (t+i)).targetLeft.length=s i) :
    (column k R t s (i+1) d:Int)=linearCell k R t s i d+carryFlux k R t s i d := by
  let Q := fullRow k R (t+i)
  let Z := fullRow k R (t+(i+1))
  have edge : Accept (rightFrameAt (t+i)) Q Z := by
    simpa only [Q,Z,Nat.add_assoc] using existingPhaseElevenEdge k R hk h (t+i)
  have positive : 0<s i-d := by omega
  have inside : s i-d<Q.length := by dsimp only [Q]; omega
  have previous : s i-d-1=s i-(d+1) := by omega
  have next : s i-d+1=s i-(d-1) := by omega
  have cropped : s i-d-(rightFrameAt (t+i)).targetLeft.length=s (i+1)-d := by omega
  have step := right_cap_interior_step (t+i) (s i-d) Q Z edge positive inside
    (by omega) (by rw [cropped]; dsimp only [Z]; omega)
  have equation :
      column k R t s (i+1) d=
      if (t+i)%2=0 then
        (column k R t s i d+lowColumn k R t s i d)%10+
        (column k R t s i (d+1)+highColumn k R t s i d)%10
      else
        (column k R t s i d+lowColumn k R t s i d)%10+
        (column k R t s i d+highColumn k R t s i (d-1))%10 := by
    simpa only [column,lowColumn,highColumn,cell,Q,Z,cropped,previous,next] using step
  have low :
      lowColumn k R t s i (d-1)=
        (column k R t s i d+lowColumn k R t s i d)/10 := by
    have scan := existingPhaseElevenLowSucc Q (rightFrameAt (t+i)).lowIn (s i-d) inside
    simpa only [column,lowColumn,Q,next] using scan
  by_cases parity : (t+i)%2=0
  · have insidePrevious : s i-(d+1)<Q.length := by omega
    have previousNext : s i-(d+1)+1=s i-d := by omega
    have high :
        highColumn k R t s i (d+1)=
          (column k R t s i (d+1)+highColumn k R t s i d)/10 := by
      have scan := existingPhaseElevenHighSucc
        Q (rightFrameAt (t+i)).highIn (s i-(d+1)) insidePrevious
      simpa only [column,highColumn,Q,previousNext] using scan
    have actual := residue_balance
      (column k R t s i d) (column k R t s i (d+1))
      (lowColumn k R t s i d) (highColumn k R t s i d)
      (lowColumn k R t s i (d-1)) (highColumn k R t s i (d+1))
      (column k R t s (i+1) d) low high
      (by simpa only [parity,ite_true] using equation)
    simp only [linearCell,carryFlux,parity,ite_true]
    omega
  · have high :
        highColumn k R t s i d=
          (column k R t s i d+highColumn k R t s i (d-1))/10 := by
      have scan := existingPhaseElevenHighSucc Q (rightFrameAt (t+i)).highIn (s i-d) inside
      simpa only [column,highColumn,Q,next] using scan
    have actual := residue_balance
      (column k R t s i d) (column k R t s i d)
      (lowColumn k R t s i d) (highColumn k R t s i (d-1))
      (lowColumn k R t s i (d-1)) (highColumn k R t s i d)
      (column k R t s (i+1) d) low high
      (by simpa only [parity,ite_false] using equation)
    simp only [linearCell,carryFlux,parity,ite_false]
    omega

/-- Signed cost of one even/odd/even/odd block. -/
def blockFlux (k : Nat) (R : Nat → List Nat) (t : Nat)
    (s : Nat → Nat) (d : Nat) : Int :=
  4*carryFlux k R t s 0 d+4*carryFlux k R t s 0 (d+1)+
  2*carryFlux k R t s 1 d+2*carryFlux k R t s 1 (d+1)+
  2*carryFlux k R t s 2 d+carryFlux k R t s 3 d

/-- Reusable four-step original recurrence with explicit signed carry cost. -/
theorem returning_four_step_flux
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (t : Nat) (even : t%2=0) (s : Nat → Nat) (d : Nat) (hd : 1≤d)
    (margin : ∀ i, i≤4 →
      d+3≤s i ∧ s i≤(fullRow k R (t+i)).length)
    (crop : ∀ i, i≤3 →
      s (i+1)+(rightFrameAt (t+i)).targetLeft.length=s i) :
    (column k R t s 4 d:Int)=
      4*(column k R t s 0 d:Int)+8*(column k R t s 0 (d+1):Int)+
      4*(column k R t s 0 (d+2):Int)+blockFlux k R t s d := by
  have law (i q : Nat) (hi : i≤3) (hq : d≤q) (hq1 : q≤d+1) :
      (column k R t s (i+1) q:Int)=linearCell k R t s i q+carryFlux k R t s i q := by
    have source := margin i (by omega)
    have target := margin (i+1) (by omega)
    exact returning_column_flux_step k R hk h t s i q
      (by omega) (by omega) (by omega) source.2 target.2 (crop i hi)
  have e0 := law 0 d (by decide) (Nat.le_refl d) (by omega)
  have e01 := law 0 (d+1) (by decide) (by omega) (Nat.le_refl _)
  have o1 := law 1 d (by decide) (Nat.le_refl d) (by omega)
  have o11 := law 1 (d+1) (by decide) (by omega) (Nat.le_refl _)
  have e2 := law 2 d (by decide) (Nat.le_refl d) (by omega)
  have o3 := law 3 d (by decide) (Nat.le_refl d) (by omega)
  have odd1 : (t+1)%2≠0 := by omega
  have even2 : (t+2)%2=0 := by omega
  have odd3 : (t+3)%2≠0 := by omega
  simp only [linearCell,Nat.add_zero,even,ite_true,
    Nat.add_assoc,Nat.reduceAdd] at e0 e01
  simp only [linearCell,odd1,ite_false,Nat.reduceAdd,
    Nat.add_assoc] at o1 o11
  simp only [linearCell,even2,ite_true,Nat.reduceAdd] at e2
  simp only [linearCell,odd3,ite_false,Nat.reduceAdd] at o3
  unfold blockFlux
  omega

#print axioms returning_column_flux_step
#print axioms returning_four_step_flux
end NeutralNineCap.EightBulkFourStepCarryFlux
