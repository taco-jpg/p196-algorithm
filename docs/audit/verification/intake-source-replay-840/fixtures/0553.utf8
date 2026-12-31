import P196.W20ScalarT240.Terminal2ElevenNineLowEightFifteenHighClosedAlgebra

namespace W20ScalarT240.Terminal2ElevenNineLowEightFifteenLow13Sixth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def seventh10 (v e : Nat) : Nat := (v+1)%10+(v+e)%10
def seventh11 (r b : Nat) : Nat := r%10+(6+(r+b)/10)%10
def seventh12 (s c : Nat) : Nat := (s+1)%10+(s+c)%10
def sixth13 (t m : Nat) : Nat := (t+1)%10+(12+m)%10

theorem image9_seventh (v e : Nat) :
    (step 9 [5,12,9,10,18,12,v] e).getD 6 0=seventh10 v e := by
  rfl

theorem image10_seventh (r b : Nat) :
    (step 10 [11,5,0,2,18,6,r] b).getD 6 0=seventh11 r b := by
  rfl

theorem image11_seventh (s c : Nat) :
    (step 11 [1,7,5,2,11,15,s] c).getD 6 0=seventh12 s c := by
  rfl

theorem image12_sixth (t f : Nat) :
    (step 12 [3,14,10,5,3,12,t] f).getD 5 0=
      sixth13 t ((t+f)/10) := by
  rfl

theorem forward_values (d e b c r s t j : Nat)
    (db : d≤1) (eb : e≤1) (bb : b≤1) (cb : c≤1)
    (rimage : r=seventh10 (12+d) e)
    (simage : s=seventh11 r b)
    (timage : t=seventh12 s c)
    (old10 : j=(r+b)/10) :
    r=5+2*d+e ∧ j=0 ∧ s=11+2*d+e ∧ t=3+4*d+2*e+c := by
  have rv : r=5+2*d+e := by
    unfold seventh10 at rimage
    have first : (12+d+1)%10=3+d := by omega
    have second : (12+d+e)%10=2+d+e := by omega
    rw [first,second] at rimage
    omega
  have rb : r≤8 := by omega
  have quotient : (r+b)/10=0 := by omega
  have jzero : j=0 := old10.trans quotient
  have sv : s=11+2*d+e := by
    unfold seventh11 at simage
    rw [quotient,Nat.mod_eq_of_lt (by omega : r<10)] at simage
    change s=r+6 at simage
    omega
  have sl : 11≤s := by omega
  have sb : s≤14 := by omega
  have first : (s+1)%10=s-9 := by omega
  have second : (s+c)%10=s+c-10 := by omega
  have tv : t=3+4*d+2*e+c := by
    unfold seventh12 at timage
    rw [first,second] at timage
    omega
  exact ⟨rv,jzero,sv,tv⟩

theorem sixth13_small (t m : Nat) (tb : t≤8) (mb : m≤1) :
    sixth13 t m=t+3+m := by
  have first : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
  have second : (12+m)%10=2+m := by omega
  unfold sixth13
  rw [first,second]
  omega

theorem sixth13_nine (m : Nat) (mb : m≤1) :
    sixth13 9 m=2+m := by
  have second : (12+m)%10=2+m := by omega
  unfold sixth13
  rw [second]
  change 0+(2+m)=2+m
  exact Nat.zero_add _

/-- b and f stay free. The first branch fixes the separate target cut g;
the second branch retains g without identifying it with any old cut. -/
def Port (d e c m r s t y j g : Nat) : Prop :=
  m=0 ∧ j=0 ∧
  ((d=0 ∧ e=1 ∧ c=1 ∧ r=6 ∧ s=12 ∧ t=6 ∧ y=9 ∧ g=1) ∨
   (d=1 ∧ e=0 ∧ r=7 ∧ s=13 ∧ t=7+c ∧ y=10+c))

theorem selected (d e b c f g m r s t y j : Nat)
    (db : d≤1) (eb : e≤1) (bb : b≤1) (cb : c≤1)
    (fb : f≤1) (gb : g≤1)
    (rimage : r=seventh10 (12+d) e)
    (simage : s=seventh11 r b)
    (timage : t=seventh12 s c)
    (old10 : j=(r+b)/10)
    (old12 : m=(t+f)/10)
    (yimage : y=sixth13 t m)
    (old13 : (y+g)/10=1) :
    Port d e c m r s t y j g := by
  obtain ⟨rv,jzero,sv,tv⟩ :=
    forward_values d e b c r s t j db eb bb cb rimage simage timage old10
  have dcase : d=0 ∨ d=1 := by omega
  have ecase : e=0 ∨ e=1 := by omega
  unfold Port
  rcases dcase with dzero | done
  · rcases ecase with ezero | eone
    · have tb : t≤4 := by omega
      have mz : m=0 := by omega
      have yv : y=t+3 := by
        rw [sixth13_small t m (by omega) (by omega),mz] at yimage
        simpa only [Nat.add_zero] using yimage
      omega
    · have tb : t≤6 := by omega
      have mz : m=0 := by omega
      have yv : y=t+3 := by
        rw [sixth13_small t m (by omega) (by omega),mz] at yimage
        simpa only [Nat.add_zero] using yimage
      omega
  · rcases ecase with ezero | eone
    · have tb : t≤8 := by omega
      have mz : m=0 := by omega
      have yv : y=t+3 := by
        rw [sixth13_small t m tb (by omega),mz] at yimage
        simpa only [Nat.add_zero] using yimage
      omega
    · have ccase : c=0 ∨ c=1 := by omega
      rcases ccase with czero | cone
      · have tnine : t=9 := by omega
        have mb : m≤1 := by omega
        have yv : y=2+m := by
          rw [tnine,sixth13_nine m mb] at yimage
          exact yimage
        omega
      · have tten : t=10 := by omega
        have mone : m=1 := by omega
        have yv : y=4 := by
          rw [tten,mone] at yimage
          exact yimage
        omega

theorem sixth_values (d e c m r s t y j g : Nat) (cb : c≤1)
    (ports : Port d e c m r s t y j g) :
    m=0 ∧ j=0 ∧ (y=9 ∨ y=10 ∨ y=11) := by
  unfold Port at ports
  omega

#print axioms image9_seventh
#print axioms image10_seventh
#print axioms image11_seventh
#print axioms image12_sixth
#print axioms forward_values
#print axioms sixth13_small
#print axioms sixth13_nine
#print axioms selected
#print axioms sixth_values
end W20ScalarT240.Terminal2ElevenNineLowEightFifteenLow13Sixth
