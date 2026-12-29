import P196.W20ScalarT240.Terminal56SixSixteenTwelveSixteenIncomingAlgebra

namespace W20ScalarT240.Terminal56SixSixteenTwelveFourteenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem coordinate58 (r b : Nat) :
    ((step 58 [16,18,14,17,1,1,r] b).take 7).getD 6 0=
      r%10+(1+(r+b)/10)%10 := by rfl

theorem coordinate59 (u c : Nat) :
    ((step 59 [15,16,14,13,9,2,u] c).take 7).getD 6 0=
      u%10+(u+c)%10 := by rfl

theorem coordinate60 (v d : Nat) :
    ((step 60 [11,14,10,7,9,5,v] d).take 6).getD 5 0=
      v%10+(5+(v+d)/10)%10 := by rfl

private def incoming58 (y : Fin 10) (a : Fin 2) : Nat :=
  (y.val+1)%10+(y.val+a.val)%10
private def incoming59 (y : Fin 10) (a b : Fin 2) : Nat :=
  (incoming58 y a)%10+(1+(incoming58 y a+b.val)/10)%10
private def incoming60 (y : Fin 10) (a b c : Fin 2) : Nat :=
  (incoming59 y a b)%10+(incoming59 y a b+c.val)%10
private def incoming61 (y : Fin 10) (a b c d : Fin 2) : Nat :=
  (incoming60 y a b c)%10+(5+(incoming60 y a b c+d.val)/10)%10
private def IncomingGate (y : Fin 10) (a b c d : Fin 2) : Prop :=
  (y.val+a.val)/10=0 ∧
  (incoming59 y a b+c.val)/10=0 ∧
  (incoming61 y a b c d=5 ∨ incoming61 y a b c d=6)

private theorem incoming_cell0 : ∀ a b c d : Fin 2,
    IncomingGate (0 : Fin 10) a b c d →
    (0=1 ∧ a.val=1) ∨ (0=6 ∧ a.val=0) := by
  unfold IncomingGate incoming61 incoming60 incoming59 incoming58
  decide +kernel

private theorem incoming_cell1 : ∀ a b c d : Fin 2,
    IncomingGate (1 : Fin 10) a b c d →
    (1=1 ∧ a.val=1) ∨ (1=6 ∧ a.val=0) := by
  unfold IncomingGate incoming61 incoming60 incoming59 incoming58
  decide +kernel

private theorem incoming_cell2 : ∀ a b c d : Fin 2,
    IncomingGate (2 : Fin 10) a b c d →
    (2=1 ∧ a.val=1) ∨ (2=6 ∧ a.val=0) := by
  unfold IncomingGate incoming61 incoming60 incoming59 incoming58
  decide +kernel

private theorem incoming_cell3 : ∀ a b c d : Fin 2,
    IncomingGate (3 : Fin 10) a b c d →
    (3=1 ∧ a.val=1) ∨ (3=6 ∧ a.val=0) := by
  unfold IncomingGate incoming61 incoming60 incoming59 incoming58
  decide +kernel

private theorem incoming_cell4 : ∀ a b c d : Fin 2,
    IncomingGate (4 : Fin 10) a b c d →
    (4=1 ∧ a.val=1) ∨ (4=6 ∧ a.val=0) := by
  unfold IncomingGate incoming61 incoming60 incoming59 incoming58
  decide +kernel

private theorem incoming_cell5 : ∀ a b c d : Fin 2,
    IncomingGate (5 : Fin 10) a b c d →
    (5=1 ∧ a.val=1) ∨ (5=6 ∧ a.val=0) := by
  unfold IncomingGate incoming61 incoming60 incoming59 incoming58
  decide +kernel

private theorem incoming_cell6 : ∀ a b c d : Fin 2,
    IncomingGate (6 : Fin 10) a b c d →
    (6=1 ∧ a.val=1) ∨ (6=6 ∧ a.val=0) := by
  unfold IncomingGate incoming61 incoming60 incoming59 incoming58
  decide +kernel

private theorem incoming_cell7 : ∀ a b c d : Fin 2,
    IncomingGate (7 : Fin 10) a b c d →
    (7=1 ∧ a.val=1) ∨ (7=6 ∧ a.val=0) := by
  unfold IncomingGate incoming61 incoming60 incoming59 incoming58
  decide +kernel

private theorem incoming_cell8 : ∀ a b c d : Fin 2,
    IncomingGate (8 : Fin 10) a b c d →
    (8=1 ∧ a.val=1) ∨ (8=6 ∧ a.val=0) := by
  unfold IncomingGate incoming61 incoming60 incoming59 incoming58
  decide +kernel

private theorem incoming_cell9 : ∀ a b c d : Fin 2,
    IncomingGate (9 : Fin 10) a b c d →
    (9=1 ∧ a.val=1) ∨ (9=6 ∧ a.val=0) := by
  unfold IncomingGate incoming61 incoming60 incoming59 incoming58
  decide +kernel

private theorem incoming_certificate (y : Fin 10) (a b c d : Fin 2)
    (gate : IncomingGate y a b c d) :
    (y.val=1 ∧ a.val=1) ∨ (y.val=6 ∧ a.val=0) := by
  have bound := y.isLt
  have casesY : y.val=0 ∨ y.val=1 ∨ y.val=2 ∨ y.val=3 ∨ y.val=4 ∨ y.val=5 ∨ y.val=6 ∨ y.val=7 ∨ y.val=8 ∨ y.val=9 := by omega
  rcases casesY with h | h | h | h | h | h | h | h | h | h
  · have equal : y=(0 : Fin 10) := Fin.ext h
    subst y
    exact incoming_cell0 a b c d gate
  · have equal : y=(1 : Fin 10) := Fin.ext h
    subst y
    exact incoming_cell1 a b c d gate
  · have equal : y=(2 : Fin 10) := Fin.ext h
    subst y
    exact incoming_cell2 a b c d gate
  · have equal : y=(3 : Fin 10) := Fin.ext h
    subst y
    exact incoming_cell3 a b c d gate
  · have equal : y=(4 : Fin 10) := Fin.ext h
    subst y
    exact incoming_cell4 a b c d gate
  · have equal : y=(5 : Fin 10) := Fin.ext h
    subst y
    exact incoming_cell5 a b c d gate
  · have equal : y=(6 : Fin 10) := Fin.ext h
    subst y
    exact incoming_cell6 a b c d gate
  · have equal : y=(7 : Fin 10) := Fin.ext h
    subst y
    exact incoming_cell7 a b c d gate
  · have equal : y=(8 : Fin 10) := Fin.ext h
    subst y
    exact incoming_cell8 a b c d gate
  · have equal : y=(9 : Fin 10) := Fin.ext h
    subst y
    exact incoming_cell9 a b c d gate

private theorem source_bound (y a : Nat) (gate : (y+a)/10=0) : y<10 := by
  omega

theorem incoming_joint (y r u v : Fin 19) (a b c d : Fin 2) (w : Nat)
    (gate57 : (y.val+a.val)/10=0)
    (gate59 : (u.val+c.val)/10=0)
    (image58 : r.val=(y.val+1)%10+(y.val+a.val)%10)
    (image59 : u.val=r.val%10+(1+(r.val+b.val)/10)%10)
    (image60 : v.val=u.val%10+(u.val+c.val)%10)
    (image61 : w=v.val%10+(5+(v.val+d.val)/10)%10)
    (cover61 : w=5 ∨ w=6) :
    (y.val=1 ∧ a.val=1) ∨ (y.val=6 ∧ a.val=0) := by
  let z : Fin 10 := ⟨y.val,source_bound y.val a.val gate57⟩
  have ir : r.val=incoming58 z a := image58
  have iu : u.val=incoming59 z a b := by
    simpa only [ir,incoming59] using image59
  have iv : v.val=incoming60 z a b c := by
    simpa only [iu,incoming60] using image60
  have iw : w=incoming61 z a b c d := by
    simpa only [iv,incoming61] using image61
  have gate : IncomingGate z a b c d := by
    refine ⟨gate57,?_,?_⟩
    · simpa only [iu] using gate59
    · simpa only [iw] using cover61
  exact incoming_certificate z a b c d gate

theorem row56_three_one :
    Terminal56SixSixteenTwelveHigh61.row56 3 1=[14,12,6,10,16,12,7] := by rfl

theorem row56_eight_zero :
    Terminal56SixSixteenTwelveHigh61.row56 8 0=[14,12,6,10,16,12,16] := by rfl

theorem coordinate56 (s r b : Nat) :
    ((step 56 [14,12,6,10,16,12,s,r] b).take 7).getD 6 0=
      (r+(s+1)/10)%10+(s+(r+b)/10)%10 := by rfl

theorem source56_ports (s r b y A : Nat) (hr : r≤18) (hb : b≤1)
    (source : s=7 ∨ s=16)
    (target : (y=1 ∧ A=1) ∨ (y=6 ∧ A=0))
    (image : y=(r+(s+1)/10)%10+(s+(r+b)/10)%10) :
    s=16 ∧ r=9 ∧ b=0 ∧ A=0 := by
  have quotient : (r+b)/10≤1 := by omega
  rcases source with seven | sixteen
  · rw [seven] at image
    change y=r%10+(7+(r+b)/10)%10 at image
    have remSeven : (7+(r+b)/10)%10=7+(r+b)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rw [remSeven] at image
    rcases target with one | six <;> omega
  · rw [sixteen] at image
    change y=(r+1)%10+(16+(r+b)/10)%10 at image
    have remSixteen : (16+(r+b)/10)%10=6+(r+b)/10 := by omega
    rw [remSixteen] at image
    rcases target with one | six
    · omega
    · have portZero : (r+b)/10=0 := by omega
      have rNine : r=9 := by omega
      exact ⟨sixteen,rNine,by omega,six.2⟩

theorem low56_literal :
    (norm [14,12,6,10,16,12,16,9] (leftLow 56 (cut 56))).2=1 := by rfl

#print axioms coordinate58
#print axioms coordinate59
#print axioms coordinate60
#print axioms incoming_joint
#print axioms row56_three_one
#print axioms row56_eight_zero
#print axioms coordinate56
#print axioms source56_ports
#print axioms low56_literal
end W20ScalarT240.Terminal56SixSixteenTwelveFourteenClosed
