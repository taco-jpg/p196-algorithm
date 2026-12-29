import P196.W20ScalarT240.Terminal33SevenTwelveEightFiveRefinedAlgebra
import P196.W20ScalarT240.Terminal13SevenTenThirteenFiveZeroReturnAlgebra

namespace W20ScalarT240.Terminal33SevenTwelveEightSixthRefined
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem old_bridge32 (b : Fin 2) :
    Terminal13SevenTenThirteenFiveZeroReturn.bridge32 1 b.val 0=[18,1,6,6,2,1] := by
  have h : ∀ b : Fin 2,
      Terminal13SevenTenThirteenFiveZeroReturn.bridge32 1 b.val 0=[18,1,6,6,2,1] := by
    decide +kernel
  exact h b

def incoming33 (r e : Nat) : List Nat :=
  (step 32 [18,1,6,6,2,1,r] e).take 6

theorem incoming33_sixth : ∀ r : Fin 19, ∀ e : Fin 2,
    (incoming33 r.val e.val).getD 5 0=r.val%10+1+(r.val+e.val)/10 := by
  decide +kernel

theorem incoming33_upper (r e : Nat) (rb : r≤18) (eb : e≤1) :
    r%10+1+(r+e)/10≤11 := by
  have m : r%10<10 := Nat.mod_lt _ (by decide)
  have q : (r+e)/10≤1 := by omega
  omega

def six34 (z a : Nat) : List Nat :=
  (step 33 [10,7,12,8,3,z] a).take 6
def six35 (z a b : Nat) : List Nat :=
  (step 34 (six34 z a) b).take 6
def six36 (z a b c : Nat) : List Nat :=
  (step 35 (six35 z a b) c).take 6
def six37 (z a b c d : Nat) : List Nat :=
  (step 36 (six36 z a b c) d).take 5

def SmallFifth (y : Nat) : Prop := y=1 ∨ y=2 ∨ y=8 ∨ y=9

private noncomputable instance (y : Nat) : Decidable (SmallFifth y) := by
  unfold SmallFifth
  infer_instance

def SixGate (z : Nat) (a b c d e : Fin 2) : Prop :=
  (z+a.val)/10=1 →
  ((six35 z a.val b.val).getD 5 0+c.val)/10=0 →
  ((six37 z a.val b.val c.val d.val).getD 4 0+e.val)/10=0 →
  a.val=0 ∧ (z=10 ∨ z=11) ∧
    SmallFifth ((six37 z a.val b.val c.val d.val).getD 4 0)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (z : Nat) (a b c d e : Fin 2) :
    Decidable (SixGate z a b c d e) := by
  unfold SixGate
  infer_instance

private theorem six9 : ∀ a b c d e : Fin 2, SixGate 9 a b c d e := by
  decide +kernel
private theorem six10 : ∀ a b c d e : Fin 2, SixGate 10 a b c d e := by
  decide +kernel
private theorem six11 : ∀ a b c d e : Fin 2, SixGate 11 a b c d e := by
  decide +kernel

theorem small_sixth_image (z : Fin 12) (a b c d e : Fin 2) :
    SixGate z.val a b c d e := by
  intro source middle target
  have zb:=z.isLt
  have ab:=a.isLt
  have choices : z.val=9 ∨ z.val=10 ∨ z.val=11 := by omega
  rcases choices with hz | hz | hz
  · have checked:=six9 a b c d e (by simpa only [hz] using source)
      (by simpa only [hz] using middle) (by simpa only [hz] using target)
    simpa only [hz] using checked
  · have checked:=six10 a b c d e (by simpa only [hz] using source)
      (by simpa only [hz] using middle) (by simpa only [hz] using target)
    simpa only [hz] using checked
  · have checked:=six11 a b c d e (by simpa only [hz] using source)
      (by simpa only [hz] using middle) (by simpa only [hz] using target)
    simpa only [hz] using checked

def five38 (y a : Nat) : List Nat :=
  (step 37 [12,11,9,8,y] a).take 5
def five39 (y a b : Nat) : List Nat :=
  (step 38 (five38 y a) b).take 5
def five40 (y a b c : Nat) : List Nat :=
  (step 39 (five39 y a b) c).take 5
def five41 (y a b c d : Nat) : List Nat :=
  (step 40 (five40 y a b c) d).take 4

def FiveGate (y : Nat) (a b c d : Fin 2) : Prop :=
  (y+a.val)/10=0 →
  ((five39 y a.val b.val).getD 4 0+c.val)/10=1 →
  (five41 y a.val b.val c.val d.val).getD 3 0≤14

set_option synthInstance.maxSize 4096 in
private noncomputable instance (y : Nat) (a b c d : Fin 2) :
    Decidable (FiveGate y a b c d) := by
  unfold FiveGate
  infer_instance

private theorem five1 : ∀ a b c d : Fin 2, FiveGate 1 a b c d := by
  decide +kernel
private theorem five2 : ∀ a b c d : Fin 2, FiveGate 2 a b c d := by
  decide +kernel
private theorem five8 : ∀ a b c d : Fin 2, FiveGate 8 a b c d := by
  decide +kernel
private theorem five9 : ∀ a b c d : Fin 2, FiveGate 9 a b c d := by
  decide +kernel

theorem small_fifth_image (y : Fin 19) (a b c d : Fin 2)
    (small : SmallFifth y.val) : FiveGate y.val a b c d := by
  rcases small with hy | hy | hy | hy
  · simpa only [hy] using five1 a b c d
  · simpa only [hy] using five2 a b c d
  · simpa only [hy] using five8 a b c d
  · simpa only [hy] using five9 a b c d

theorem fourteen_ports (a b c h : Nat) (q43 q44 q45 : List Nat)
    (p : Terminal41TripleFuture.TailProfile 1 0 14 a b c h q43 q44 q45) :
    a=1 ∧ b=1 ∧ c=0 ∧ h=0 := by
  rcases p with low | high | other
  · rcases low.2.2.2.1 with first | second
    · omega
    · exact ⟨second.2.2.1,second.2.1,low.2.1,low.2.2.1⟩
  · have choices:=high.2.2.2.1
    omega
  · have impossible:=other.1
    omega

def first4 (x a : Nat) : Nat := (x+1)%10+(x+a)%10
def next4 (v c : Nat) : Nat := v%10+(v+c)%10
def last3 (w d : Nat) : Nat := (w+1)%10+3+(w+d)/10

theorem fourteen42 : ∀ x : Fin 19, ∀ a : Fin 2,
    (x.val+a.val)/10=1 →
    (step 41 [2,7,14,x.val] a.val).take 4=[4,15,9,first4 x.val a.val] := by
  decide +kernel
theorem fourteen43 : ∀ u : Fin 19, ∀ b : Fin 2,
    (u.val+b.val)/10=1 →
    (step 42 [4,15,9,u.val] b.val).take 4=[11,10,6,(u.val+1)%10] := by
  decide +kernel
theorem fourteen44 : ∀ v : Fin 19, ∀ c : Fin 2,
    (v.val+c.val)/10=0 →
    (step 43 [11,10,6,v.val] c.val).take 4=[3,1,13,next4 v.val c.val] := by
  decide +kernel
theorem fourteen45 : ∀ w : Fin 19, ∀ d : Fin 2,
    (step 44 [3,1,13,w.val] d.val).take 3=[4,5,last3 w.val d.val] := by
  decide +kernel

theorem first4_bound (x a : Nat) : first4 x a≤18 := by
  have h1 : (x+1)%10<10 := Nat.mod_lt _ (by decide)
  have h2 : (x+a)%10<10 := Nat.mod_lt _ (by decide)
  unfold first4
  omega

theorem next4_bound (v c : Nat) : next4 v c≤18 := by
  have h1 : v%10<10 := Nat.mod_lt _ (by decide)
  have h2 : (v+c)%10<10 := Nat.mod_lt _ (by decide)
  unfold next4
  omega

theorem short_fourth_image (x a b c d : Nat)
    (xb : x≤14) (ab : a≤1) (bb : b≤1) (cb : c≤1) (db : d≤1)
    (source : (x+a)/10=1) (middle : (first4 x a+b)/10=1) :
    last3 (next4 ((first4 x a+1)%10) c) d≤7 := by
  have low_x : 9≤x := by omega
  have u_upper : first4 x a≤10 := by
    unfold first4
    omega
  have u_lower : 9≤first4 x a := by omega
  have v_upper : (first4 x a+1)%10≤1 := by omega
  have vm : ((first4 x a+1)%10)%10=(first4 x a+1)%10 :=
    Nat.mod_eq_of_lt (by omega)
  have vcm : ((first4 x a+1)%10+c)%10=(first4 x a+1)%10+c :=
    Nat.mod_eq_of_lt (by omega)
  have w_upper : next4 ((first4 x a+1)%10) c≤3 := by
    unfold next4
    rw [vm,vcm]
    omega
  have wm : (next4 ((first4 x a+1)%10) c+1)%10=
      next4 ((first4 x a+1)%10) c+1 := Nat.mod_eq_of_lt (by omega)
  have wq : (next4 ((first4 x a+1)%10) c+d)/10=0 := by omega
  unfold last3
  rw [wm,wq]
  omega

#print axioms old_bridge32
#print axioms incoming33_sixth
#print axioms incoming33_upper
#print axioms small_sixth_image
#print axioms small_fifth_image
#print axioms fourteen_ports
#print axioms fourteen42
#print axioms fourteen43
#print axioms fourteen44
#print axioms fourteen45
#print axioms first4_bound
#print axioms next4_bound
#print axioms short_fourth_image
end W20ScalarT240.Terminal33SevenTwelveEightSixthRefined
