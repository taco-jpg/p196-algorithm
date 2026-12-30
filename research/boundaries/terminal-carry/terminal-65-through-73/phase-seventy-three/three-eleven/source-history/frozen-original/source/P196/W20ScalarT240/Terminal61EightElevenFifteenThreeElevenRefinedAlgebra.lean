import P196.W20ScalarT240.Terminal61EightElevenFifteenThreeThirteenClosedAlgebra

namespace W20ScalarT240.Terminal61EightElevenFifteenThreeElevenRefined
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem shifted62_one_upper (u k : Nat) (hu : u≤18) (hk : k≤1) :
    ((step 62 [15,17,3,12,1,u] k).take 6).getD 5 0≤11 := by
  change u%10+(1+(u+k)/10)%10≤11
  have quotient : (u+k)/10≤1 := by omega
  have small : 1+(u+k)/10<10 := by omega
  rw [Nat.mod_eq_of_lt small]
  omega

theorem incoming_fifth_upper (t k u p : Nat) (ht : t≤11) (hk : k≤1)
    (cut : (t+k)/10=1) (image64 : u=t%10+(t+k)%10)
    (image65 : p=(u+1)%10+9) : p≤13 := by
  have lower : 9≤t := by omega
  by_cases nine : t=9
  · subst t
    have one : k=1 := by omega
    subst k
    change u=9 at image64
    rw [image64] at image65
    change p=9 at image65
    omega
  · have quotient : t/10=1 := by omega
    have upper : u≤3 := by omega
    have small : u+1<10 := by omega
    rw [Nat.mod_eq_of_lt small] at image65
    omega

def row66five (p : Fin 5) (a : Fin 2) : List Nat :=
  (step 65 [5,13,7,3,9+p.val] a.val).take 5
def row67five (p : Fin 5) (a b : Fin 2) : List Nat :=
  (step 66 (row66five p a) b.val).take 5
def row68five (p : Fin 5) (a b c : Fin 2) : List Nat :=
  (step 67 (row67five p a b) c.val).take 5
def row69four (p : Fin 5) (a b c d : Fin 2) : List Nat :=
  (step 68 (row68five p a b c) d.val).take 4

def FifthGate (p : Fin 5) (a b c d : Fin 2) : Prop :=
  (9+p.val+a.val)/10=1 ∧
  ((row67five p a b).getD 4 0+c.val)/10=1 ∧
  (row69four p a b c d=[12,14,13,8] ∨ row69four p a b c d=[12,14,13,9])

def LowPort (p : Fin 5) (a b c d : Fin 2) : Prop :=
  a.val=0 ∧ c.val=1 ∧
  row66five p a=[11,6,15,7,2] ∧
  row67five p a b=[11,8,12,13,9] ∧
  row68five p a b c=[3,18,5,8,0] ∧
  row69four p a b c d=[12,14,13,8]

def HighPort (p : Fin 5) (a b c d : Fin 2) : Prop :=
  a.val=1 ∧ c.val=0 ∧
  row66five p a=[11,6,15,7,3] ∧
  row67five p a b=[11,8,12,13,10] ∧
  row68five p a b c=[3,18,5,8,1] ∧
  row69four p a b c d=[12,14,13,9]

def FifthPort (p : Fin 5) (a b c d : Fin 2) : Prop :=
  (9+p.val=11 ∧ (LowPort p a b c d ∨ HighPort p a b c d)) ∨
  9+p.val=13

private noncomputable instance (p : Fin 5) (a b c d : Fin 2) :
    Decidable (FifthGate p a b c d → FifthPort p a b c d) := by
  unfold FifthGate FifthPort LowPort HighPort
  infer_instance

private theorem fifth_cells : ∀ p : Fin 5, ∀ a b c d : Fin 2,
    FifthGate p a b c d → FifthPort p a b c d := by
  decide +kernel

theorem fifth_certificate (p : Fin 5) (a b c d : Fin 2)
    (gate : FifthGate p a b c d) : FifthPort p a b c d :=
  fifth_cells p a b c d gate

theorem low67_upper (r f : Nat) (hr : r≤18) (hf : f≤1) :
    ((step 66 [11,6,15,7,2,r] f).take 6).getD 5 0≤12 := by
  change r%10+(2+(r+f)/10)%10≤12
  have quotient : (r+f)/10≤1 := by omega
  have small : 2+(r+f)/10<10 := by omega
  rw [Nat.mod_eq_of_lt small]
  omega

theorem low68_upper (s g : Nat) (hs : s≤12) (hg : g≤1)
    (gate : (s+g)/10=1) :
    ((step 67 [11,8,12,13,9,s] g).take 6).getD 5 0≤6 := by
  change (s+1)%10+(s+g)%10≤6
  have lower : 9≤s := by omega
  by_cases nine : s=9
  · subst s
    have one : g=1 := by omega
    subst g
    decide
  · have quotient : (s+1)/10=1 := by omega
    omega

theorem low69_upper (w h : Nat) (hw : w≤6) (hh : h≤1) :
    ((step 68 [3,18,5,8,0,w] h).take 5).getD 4 0≤6 := by
  change w%10+(0+(w+h)/10)%10≤6
  have quotient : (w+h)/10=0 := by omega
  have residue : (0+(w+h)/10)%10=0 := by rw [quotient]
  rw [residue]
  omega

theorem moving64_one_upper (s k : Nat) (hs : s≤18) (hk : k≤1) :
    ((step 64 [15,9,3,13,9,1,s] k).take 6).getD 5 0≤11 := by
  change s%10+(1+(s+k)/10)%10≤11
  have quotient : (s+k)/10≤1 := by omega
  have small : 1+(s+k)/10<10 := by omega
  rw [Nat.mod_eq_of_lt small]
  omega

def row66six (y : Fin 3) (e : Fin 2) : List Nat :=
  (step 65 [5,13,7,3,11,9+y.val] e.val).take 6
def row67six (y : Fin 3) (e f : Fin 2) : List Nat :=
  (step 66 (row66six y e) f.val).take 6
def row68six (y : Fin 3) (e f g : Fin 2) : List Nat :=
  (step 67 (row67six y e f) g.val).take 6
def row69five (y : Fin 3) (e f g h : Fin 2) : List Nat :=
  (step 68 (row68six y e f g) h.val).take 5

def NextGate (y : Fin 3) (e f g h : Fin 2) : Prop :=
  (9+y.val+e.val)/10=1 ∧
  ((row67six y e f).getD 5 0+g.val)/10=0 ∧
  (row69five y e f g h).getD 4 0≤3

def NextPort (y : Fin 3) (e f g h : Fin 2) : Prop :=
  y.val=1 ∧ e.val+g.val=1 ∧
  row66six y e=[11,6,15,7,3,1+e.val] ∧
  row67six y e f=[11,8,12,13,10,4+e.val] ∧
  row68six y e f g=[3,18,5,8,1,10+e.val] ∧
  row69five y e f g h=[12,14,13,9,2+e.val]

private noncomputable instance (y : Fin 3) (e f g h : Fin 2) :
    Decidable (NextGate y e f g h → NextPort y e f g h) := by
  unfold NextGate NextPort
  infer_instance

private theorem next_cells : ∀ y : Fin 3, ∀ e f g h : Fin 2,
    NextGate y e f g h → NextPort y e f g h := by
  decide +kernel

theorem next_certificate (y : Fin 3) (e f g h : Fin 2)
    (gate : NextGate y e f g h) : NextPort y e f g h :=
  next_cells y e f g h gate

#print axioms shifted62_one_upper
#print axioms incoming_fifth_upper
#print axioms fifth_certificate
#print axioms low67_upper
#print axioms low68_upper
#print axioms low69_upper
#print axioms moving64_one_upper
#print axioms next_certificate
end W20ScalarT240.Terminal61EightElevenFifteenThreeElevenRefined
