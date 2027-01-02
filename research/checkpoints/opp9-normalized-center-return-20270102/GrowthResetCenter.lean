import Std

/-! Local integer arithmetic for a separated opposite-port nine center.
Physical placement, exact carry grammar, and trim interpretation are in
growth-reset-center.md. This does not claim a rooted recurrence. -/
namespace Opp9GrowthResetCenter
set_option autoImplicit false

theorem gfAffine (Q Z R D S : Int)
    (hD : 11*D=Z+10*R+Q+1)
    (hS : S=10*Q-2-Z-10*R) :
    S=11*(Q-D)-1 := by omega

theorem inverseAffine (Q D S : Int)
    (h : S=11*(Q-D)-1) :
    S%11=10 ∧ D=(11*Q-1-S)/11 := by omega

theorem evenGrowthOdd (Q X RX Y : Int)
    (hR : (X+RX)%11=0)
    (hG : Y=11*Q-1-X-RX) :
    Y%11=10 := by omega

theorem oddGrowthEven (Q X RX Y : Int)
    (hX : X%11=10)
    (hR : RX%11=X%11)
    (hG : Y=11*Q-1-X-RX) :
    Y%11=1 := by omega

theorem oddFlat (Q X RX Z : Int)
    (hQ : Q%11=10) (hX : X%11=10)
    (hR : RX%11=X%11) (hF : Z=X+RX-Q) :
    Z%11=10 := by omega

/-- Odd physical word: endpoints sum nine, and their places have
the same sign modulo eleven. -/
theorem oddTrim (S T L H : Int)
    (hS : S%11=10) (hP : L+H=9)
    (hTrim : (S-(L+H)+T)%11=0) :
    T%11=10 := by omega

theorem oddComplement (Q X Y : Int)
    (hQ : Q%11=10) (hX : X%11=10)
    (hC : Y=Q-1-X) :
    Y%11=10 := by omega

/-- Repeated physical trims; each retains odd width. -/
theorem oddTrims (a : Nat → Int) (r : Nat)
    (h0 : a 0%11=10)
    (hs : ∀ i, i<r → (a i-9+a (i+1))%11=0) :
    ∀ i, i≤r → a i%11=10 := by
  intro i
  induction i with
  | zero =>
    intro _
    exact h0
  | succ i ih =>
    intro hi
    have hp := ih (by omega)
    have hstep := hs i (by omega)
    omega

#print axioms gfAffine
#print axioms inverseAffine
#print axioms evenGrowthOdd
#print axioms oddGrowthEven
#print axioms oddFlat
#print axioms oddTrim
#print axioms oddComplement
#print axioms oddTrims
end Opp9GrowthResetCenter
