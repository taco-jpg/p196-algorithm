import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightIncomingAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoEightTenth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def tenth54 (z a : Nat) : Nat := z%10+(z+a)%10
def tenth55 (u b : Nat) : Nat := (u+1)%10+(17+(u+b)/10)%10
def tenth56 (v c : Nat) : Nat := v%10+(v+c)%10
def ninth57 (w d : Nat) : Nat := (w+1)%10+(17+(w+d)/10)%10
def ninth58 (r e : Nat) : Nat := r%10+(r+e)%10
def ninth59 (s f : Nat) : Nat := (s+1)%10+(17+(s+f)/10)%10

theorem tenth54_image (z a : Nat) :
    ((step 53 [12,10,5,6,7,6,4,10,8,z] a).take 10).getD 9 0=
      tenth54 z a := by rfl

theorem tenth55_image (u b : Nat) :
    ((step 54 [5,1,11,12,14,12,9,0,17,u] b).take 10).getD 9 0=
      tenth55 u b := by rfl

theorem tenth56_image (v c : Nat) :
    ((step 55 [7,6,3,5,8,8,2,10,8,v] c).take 10).getD 9 0=
      tenth56 v c := by rfl

theorem ninth57_image (w d : Nat) :
    ((step 56 [14,12,6,10,16,16,5,0,17,w] d).take 9).getD 8 0=
      ninth57 w d := by rfl

theorem ninth58_image (r e : Nat) :
    ((step 57 [8,9,7,8,14,12,5,8,r] e).take 9).getD 8 0=
      ninth58 r e := by rfl

theorem ninth59_image (s f : Nat) :
    ((step 58 [16,18,14,17,9,5,11,17,s] f).take 9).getD 8 0=
      ninth59 s f := by rfl

def EarlyPort (z a b c u v w r : Nat) : Prop :=
  (z=0 ∧ a=0 ∧ u=0 ∧ v=8 ∧ w=16+c ∧ r=15+c) ∨
  (z=0 ∧ a=1 ∧ c=0 ∧ u=1 ∧ v=9 ∧ w=18 ∧ r=17) ∨
  (z=4 ∧ a=1 ∧ u=9 ∧ v=7+b ∧ w=14+2*b+c ∧ r=13+2*b+c) ∨
  (z=5 ∧ a=0 ∧ c=0 ∧ u=10 ∧ v=9 ∧ w=18 ∧ r=17)

theorem early_ports (z : Fin 19) (a b c d : Fin 2)
    (first : (z.val+a.val)/10=0)
    (third : (tenth55 (tenth54 z.val a.val) b.val+c.val)/10=0) :
    EarlyPort z.val a.val b.val c.val
      (tenth54 z.val a.val)
      (tenth55 (tenth54 z.val a.val) b.val)
      (tenth56 (tenth55 (tenth54 z.val a.val) b.val) c.val)
      (ninth57 (tenth56 (tenth55 (tenth54 z.val a.val) b.val) c.val) d.val) ∧
    13≤ninth57 (tenth56 (tenth55 (tenth54 z.val a.val) b.val) c.val) d.val ∧
    ninth57 (tenth56 (tenth55 (tenth54 z.val a.val) b.val) c.val) d.val≤17 := by
  have checked : ∀ (z : Fin 19) (a b c d : Fin 2),
      (z.val+a.val)/10=0 →
      (tenth55 (tenth54 z.val a.val) b.val+c.val)/10=0 →
      EarlyPort z.val a.val b.val c.val
        (tenth54 z.val a.val)
        (tenth55 (tenth54 z.val a.val) b.val)
        (tenth56 (tenth55 (tenth54 z.val a.val) b.val) c.val)
        (ninth57 (tenth56 (tenth55 (tenth54 z.val a.val) b.val) c.val) d.val) ∧
      13≤ninth57 (tenth56 (tenth55 (tenth54 z.val a.val) b.val) c.val) d.val ∧
      ninth57 (tenth56 (tenth55 (tenth54 z.val a.val) b.val) c.val) d.val≤17 := by
    unfold EarlyPort
    decide +kernel
  exact checked z a b c d first third

def LatePort (r e f g s t : Nat) : Prop :=
  (r=14 ∧ e=1 ∧ s=9 ∧ t=7+f) ∨
  (r=15 ∧ e=0 ∧ g=0 ∧ s=10 ∧ t=9)

theorem late_ports (r : Fin 19) (e f g : Fin 2)
    (lower : 13≤r.val) (upper : r.val≤17)
    (third : (ninth59 (ninth58 r.val e.val) f.val+g.val)/10=0) :
    LatePort r.val e.val f.val g.val
      (ninth58 r.val e.val) (ninth59 (ninth58 r.val e.val) f.val) := by
  have checked : ∀ (r : Fin 19) (e f g : Fin 2),
      13≤r.val → r.val≤17 →
      (ninth59 (ninth58 r.val e.val) f.val+g.val)/10=0 →
      LatePort r.val e.val f.val g.val
        (ninth58 r.val e.val) (ninth59 (ninth58 r.val e.val) f.val) := by
    unfold LatePort
    decide +kernel
  exact checked r e f g lower upper third

def SourcePort (z a b c u v w r e f g s t : Nat) : Prop :=
  (z=0 ∧ a=0 ∧ c=0 ∧ u=0 ∧ v=8 ∧ w=16 ∧
    r=15 ∧ e=0 ∧ g=0 ∧ s=10 ∧ t=9) ∨
  (z=4 ∧ a=1 ∧ b=0 ∧ c=1 ∧ u=9 ∧ v=7 ∧ w=15 ∧
    r=14 ∧ e=1 ∧ s=9 ∧ t=7+f) ∨
  (z=4 ∧ a=1 ∧ b=1 ∧ c=0 ∧ u=9 ∧ v=8 ∧ w=16 ∧
    r=15 ∧ e=0 ∧ g=0 ∧ s=10 ∧ t=9)

theorem joined_ports (z a b c u v w r e f g s t : Nat)
    (hb : b≤1) (hc : c≤1)
    (early : EarlyPort z a b c u v w r)
    (late : LatePort r e f g s t) :
    SourcePort z a b c u v w r e f g s t := by
  simp only [EarlyPort] at early
  simp only [LatePort] at late
  simp only [SourcePort]
  rcases early with first | second | third | fourth <;>
    rcases late with low | high <;> omega

theorem source_values (z a b c u v w r e f g s t : Nat)
    (source : SourcePort z a b c u v w r e f g s t) :
    (z=0 ∧ a=0) ∨ (z=4 ∧ a=1 ∧ b+c=1) := by
  rcases source with left | middle | right <;> omega

theorem incoming_ninth (l : Fin 2) (s : Fin 19) (e : Fin 2)
    (image : (s.val+l.val)%10+(8+9*l.val+(s.val+e.val)/10)%10=8) :
    s.val=0 ∨ (l.val=1 ∧ s.val=9 ∧ e.val=1) := by
  have checked : ∀ (l : Fin 2) (s : Fin 19) (e : Fin 2),
      (s.val+l.val)%10+(8+9*l.val+(s.val+e.val)/10)%10=8 →
      s.val=0 ∨ (l.val=1 ∧ s.val=9 ∧ e.val=1) := by
    decide +kernel
  exact checked l s e image

def IncomingPort (x l s e t f : Nat) : Prop :=
  (x=0 ∧ s=0 ∧ e=0 ∧ t=0) ∨
  (x=0 ∧ l=1 ∧ s=9 ∧ e=1 ∧ t=9 ∧ f=1) ∨
  (x=4 ∧ s=0 ∧ ((e=0 ∧ t=4) ∨ (e=1 ∧ t=13))) ∨
  (x=4 ∧ l=1 ∧ s=9 ∧ e=1 ∧ t=13)

theorem incoming_tenth (l : Fin 2) (s : Fin 19) (e : Fin 2)
    (t : Fin 19) (f : Fin 2) (x : Nat)
    (image9 : (s.val+l.val)%10+(8+9*l.val+(s.val+e.val)/10)%10=8)
    (link : (t.val+f.val)/10=e.val)
    (image10 : (t.val+(s.val+l.val)/10)%10+(s.val+e.val)%10=x)
    (hx : x=0 ∨ x=4) :
    IncomingPort x l.val s.val e.val t.val f.val := by
  have selected := incoming_ninth l s e image9
  have lb := l.isLt
  have eb := e.isLt
  have tb := t.isLt
  have fb := f.isLt
  rcases selected with zero | ⟨lOne,sNine,eOne⟩
  · have low : (s.val+l.val)/10=0 := by omega
    have emod : e.val%10=e.val := Nat.mod_eq_of_lt (by omega)
    rw [low,zero,Nat.zero_add,emod] at image10
    simp only [Nat.add_zero] at image10
    simp only [IncomingPort]
    by_cases tLow : t.val<10
    · rw [Nat.mod_eq_of_lt tLow] at image10
      have small : t.val≤4 := by
        rcases hx with xZero | xFour <;> omega
      have quotient : (t.val+f.val)/10=0 :=
        Nat.div_eq_of_lt (by omega)
      rw [quotient] at link
      rcases hx with xZero | xFour <;> omega
    · have tQuotient : t.val/10=1 := by omega
      have remainder : t.val%10=t.val-10 := by omega
      have quotient : (t.val+f.val)/10=1 := by omega
      rw [remainder] at image10
      rw [quotient] at link
      rcases hx with xZero | xFour <;> omega
  · rw [lOne,sNine,eOne] at image10
    change (t.val+1)%10=x at image10
    rw [eOne] at link
    simp only [IncomingPort]
    rcases hx with xZero | xFour <;> omega

#print axioms tenth54_image
#print axioms tenth55_image
#print axioms tenth56_image
#print axioms ninth57_image
#print axioms ninth58_image
#print axioms ninth59_image
#print axioms early_ports
#print axioms late_ports
#print axioms joined_ports
#print axioms source_values
#print axioms incoming_ninth
#print axioms incoming_tenth
end W20ScalarT240.Terminal56SixSixteenSixteenTwoEightTenth
