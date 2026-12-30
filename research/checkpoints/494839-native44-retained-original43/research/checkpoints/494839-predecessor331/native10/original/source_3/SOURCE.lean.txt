import P196.W20ScalarT240.Terminal61SixFourFourthAlgebra

namespace W20ScalarT240.Terminal61SixFourSixFifth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row62 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 61 [7,6,4,6,x.val] a.val).take 5
def row63 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 62 (row62 x a) b.val).take 5
def row64 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 63 (row63 x a b) c.val).take 5
def row65 (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 64 (row64 x a b c) d.val).take 4

def SevenPorts (w e : Nat) : Prop :=
  (w=3 ∧ e=0) ∨ (w=7 ∧ e=1) ∨ (w=3 ∧ e=1) ∨ (w=8 ∧ e=0)
private instance (w e : Nat) : Decidable (SevenPorts w e) := by
  unfold SevenPorts
  infer_instance

def EightPorts (w e : Nat) : Prop :=
  ((w=9 ∨ w=14) ∧ e=1) ∨ (w=10 ∧ e=0)
private instance (w e : Nat) : Decidable (EightPorts w e) := by
  unfold EightPorts
  infer_instance

def Targets (q65 : List Nat) (e : Nat) : Prop :=
  q65.take 3∈[[5,13,6],[5,13,7],[5,13,8]] ∧
  (q65.getD 2 0=6 → q65.getD 3 0≠9) ∧
  (q65.getD 2 0=7 → SevenPorts (q65.getD 3 0) e) ∧
  (q65.getD 2 0=8 → EightPorts (q65.getD 3 0) e)
private noncomputable instance (q65 : List Nat) (e : Nat) :
    Decidable (Targets q65 e) := by
  unfold Targets
  infer_instance

def Arm0 (x a b c d e : Nat) (q62 q63 q64 q65 : List Nat) : Prop :=
  x=4 ∧ a=1 ∧ b=0 ∧ c=0 ∧
  q62=[15,12,8,12,9] ∧ q63=[7,9,11,11,2] ∧
  q64=[15,9,3,3,5] ∧ q65=[5,13,6,8]
def Arm1 (x a b c d e : Nat) (q62 q63 q64 q65 : List Nat) : Prop :=
  ((x=0 ∧ a=1) ∨ (x=5 ∧ a=0)) ∧ c=1 ∧
  q62=[15,12,8,12,10-9*a] ∧ q63=[7,9,11,11,4] ∧
  q64=[15,9,3,3,10] ∧ q65=[5,13,6,4]
def Arm2 (x a b c d e : Nat) (q62 q63 q64 q65 : List Nat) : Prop :=
  ((x=1 ∧ a=0) ∨ (x=5 ∧ a=1)) ∧
  q62=[15,12,8,12,2+9*a] ∧ q63=[7,9,11,11,5] ∧
  q64=[15,9,3,3,11+c] ∧ q65=[5,13,6,5+c]
def Arm3 (x a b c d e : Nat) (q62 q63 q64 q65 : List Nat) : Prop :=
  ((x=1 ∧ a=1) ∨ (x=6 ∧ a=0)) ∧
  q62=[15,12,8,12,12-9*a] ∧ q63=[7,9,11,11,6] ∧
  q64=[15,9,3,3,13+c] ∧ q65=[5,13,6,7+c]
def Arm4 (x a b c d e : Nat) (q62 q63 q64 q65 : List Nat) : Prop :=
  ((x=4 ∧ a=0) ∨ (x=8 ∧ a=1)) ∧ e=1-c ∧
  q62=[15,12,8,12,8+9*a] ∧ q63=[7,9,11,11,11] ∧
  q64=[15,9,3,4,3+c] ∧ q65=[5,13,7,7+c]
def Arm5 (x a b c d e : Nat) (q62 q63 q64 q65 : List Nat) : Prop :=
  ((x=11 ∧ a=0) ∨ (x=15 ∧ a=1)) ∧ e=1-c ∧
  q62=[15,12,8,13,2+9*a] ∧ q63=[7,9,11,12,6] ∧
  q64=[15,9,3,5,13+c] ∧ q65=[5,13,8,9+c]

private instance (x a b c d e : Nat) (q62 q63 q64 q65 : List Nat) :
    Decidable (Arm0 x a b c d e q62 q63 q64 q65) := by
  unfold Arm0
  infer_instance
private instance (x a b c d e : Nat) (q62 q63 q64 q65 : List Nat) :
    Decidable (Arm1 x a b c d e q62 q63 q64 q65) := by
  unfold Arm1
  infer_instance
private instance (x a b c d e : Nat) (q62 q63 q64 q65 : List Nat) :
    Decidable (Arm2 x a b c d e q62 q63 q64 q65) := by
  unfold Arm2
  infer_instance
private instance (x a b c d e : Nat) (q62 q63 q64 q65 : List Nat) :
    Decidable (Arm3 x a b c d e q62 q63 q64 q65) := by
  unfold Arm3
  infer_instance
private instance (x a b c d e : Nat) (q62 q63 q64 q65 : List Nat) :
    Decidable (Arm4 x a b c d e q62 q63 q64 q65) := by
  unfold Arm4
  infer_instance
private instance (x a b c d e : Nat) (q62 q63 q64 q65 : List Nat) :
    Decidable (Arm5 x a b c d e q62 q63 q64 q65) := by
  unfold Arm5
  infer_instance

def Arm6 (x a b c d e : Nat) (q62 q63 q64 q65 : List Nat) : Prop :=
  ((x=9 ∧ a=1 ∧ b=1) ∨ (x=14 ∧ a=1 ∧ b=1) ∨ (x=10 ∧ a=0)) ∧
  c=0 ∧ d=0 ∧ e=1 ∧
  q62=[15,12,8,13,9*a] ∧ q63=[7,9,11,12,4] ∧
  q64=[15,9,3,5,9] ∧ q65=[5,13,8,14]
def Arm7 (x a b c d e : Nat) (q62 q63 q64 q65 : List Nat) : Prop :=
  ((x=12 ∧ a=0) ∨ (x=16 ∧ a=1)) ∧ c=1 ∧ e=1 ∧
  q62=[15,12,8,13,4+9*a] ∧ q63=[7,9,11,12,8] ∧
  q64=[15,9,3,5,18] ∧ q65=[5,13,8,14]
def Arm8 (x a b c d e : Nat) (q62 q63 q64 q65 : List Nat) : Prop :=
  ((x=12 ∧ a=1) ∨ (x=17 ∧ a=0)) ∧ c=0 ∧ d=0 ∧ e=1 ∧
  q62=[15,12,8,13,14-9*a] ∧ q63=[7,9,11,12,9] ∧
  q64=[15,9,3,5,9] ∧ q65=[5,13,8,14]

private noncomputable instance (x a b c d e : Nat) (q62 q63 q64 q65 : List Nat) :
    Decidable (Arm6 x a b c d e q62 q63 q64 q65) := by
  unfold Arm6
  infer_instance
private noncomputable instance (x a b c d e : Nat) (q62 q63 q64 q65 : List Nat) :
    Decidable (Arm7 x a b c d e q62 q63 q64 q65) := by
  unfold Arm7
  infer_instance
private noncomputable instance (x a b c d e : Nat) (q62 q63 q64 q65 : List Nat) :
    Decidable (Arm8 x a b c d e q62 q63 q64 q65) := by
  unfold Arm8
  infer_instance

def Profile (x a b c d e : Nat) (q62 q63 q64 q65 : List Nat) : Prop :=
  Arm0 x a b c d e q62 q63 q64 q65 ∨ Arm1 x a b c d e q62 q63 q64 q65 ∨
  Arm2 x a b c d e q62 q63 q64 q65 ∨ Arm3 x a b c d e q62 q63 q64 q65 ∨
  Arm4 x a b c d e q62 q63 q64 q65 ∨ Arm5 x a b c d e q62 q63 q64 q65 ∨
  Arm6 x a b c d e q62 q63 q64 q65 ∨ Arm7 x a b c d e q62 q63 q64 q65 ∨
  Arm8 x a b c d e q62 q63 q64 q65
private noncomputable instance (x a b c d e : Nat) (q62 q63 q64 q65 : List Nat) :
    Decidable (Profile x a b c d e q62 q63 q64 q65) := by
  unfold Profile
  infer_instance

private def Gate (x : Fin 19) (a b c d e : Fin 2) : Prop :=
  ((row65 x a b c d).getD 3 0+e.val)/10=(x.val+a.val)/10 →
  Targets (row65 x a b c d) e.val →
  Profile x.val a.val b.val c.val d.val e.val
    (row62 x a) (row63 x a b) (row64 x a b c) (row65 x a b c d)
private noncomputable instance (x : Fin 19) (a b c d e : Fin 2) :
    Decidable (Gate x a b c d e) := by
  unfold Gate
  infer_instance

private theorem checked_0 : ∀ a b c d e : Fin 2, Gate 0 a b c d e := by
  decide +kernel
private theorem checked_1 : ∀ a b c d e : Fin 2, Gate 1 a b c d e := by
  decide +kernel
private theorem checked_2 : ∀ a b c d e : Fin 2, Gate 2 a b c d e := by
  decide +kernel
private theorem checked_3 : ∀ a b c d e : Fin 2, Gate 3 a b c d e := by
  decide +kernel
private theorem checked_4 : ∀ a b c d e : Fin 2, Gate 4 a b c d e := by
  decide +kernel
private theorem checked_5 : ∀ a b c d e : Fin 2, Gate 5 a b c d e := by
  decide +kernel
private theorem checked_6 : ∀ a b c d e : Fin 2, Gate 6 a b c d e := by
  decide +kernel
private theorem checked_7 : ∀ a b c d e : Fin 2, Gate 7 a b c d e := by
  decide +kernel
private theorem checked_8 : ∀ a b c d e : Fin 2, Gate 8 a b c d e := by
  decide +kernel
private theorem checked_9 : ∀ a b c d e : Fin 2, Gate 9 a b c d e := by
  decide +kernel
private theorem checked_10 : ∀ a b c d e : Fin 2, Gate 10 a b c d e := by
  decide +kernel
private theorem checked_11 : ∀ a b c d e : Fin 2, Gate 11 a b c d e := by
  decide +kernel
private theorem checked_12 : ∀ a b c d e : Fin 2, Gate 12 a b c d e := by
  decide +kernel
private theorem checked_13 : ∀ a b c d e : Fin 2, Gate 13 a b c d e := by
  decide +kernel
private theorem checked_14 : ∀ a b c d e : Fin 2, Gate 14 a b c d e := by
  decide +kernel
private theorem checked_15 : ∀ a b c d e : Fin 2, Gate 15 a b c d e := by
  decide +kernel
private theorem checked_16 : ∀ a b c d e : Fin 2, Gate 16 a b c d e := by
  decide +kernel
private theorem checked_17 : ∀ a b c d e : Fin 2, Gate 17 a b c d e := by
  decide +kernel
private theorem checked_18 : ∀ a b c d e : Fin 2, Gate 18 a b c d e := by
  decide +kernel

/-- The new608 local cells use the supplied conditional65 ports.
The per-source blocks keep elaboration separate from the actual caller. -/
theorem certificate (x : Fin 19) (a b c d e : Fin 2)
    (link : ((row65 x a b c d).getD 3 0+e.val)/10=(x.val+a.val)/10)
    (future : Targets (row65 x a b c d) e.val) :
    Profile x.val a.val b.val c.val d.val e.val
      (row62 x a) (row63 x a b) (row64 x a b c) (row65 x a b c d) := by
  have hx : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 := by omega
  rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx
  · have he : x=(0 : Fin 19) := Fin.ext hx
    subst x
    exact checked_0 a b c d e link future
  · have he : x=(1 : Fin 19) := Fin.ext hx
    subst x
    exact checked_1 a b c d e link future
  · have he : x=(2 : Fin 19) := Fin.ext hx
    subst x
    exact checked_2 a b c d e link future
  · have he : x=(3 : Fin 19) := Fin.ext hx
    subst x
    exact checked_3 a b c d e link future
  · have he : x=(4 : Fin 19) := Fin.ext hx
    subst x
    exact checked_4 a b c d e link future
  · have he : x=(5 : Fin 19) := Fin.ext hx
    subst x
    exact checked_5 a b c d e link future
  · have he : x=(6 : Fin 19) := Fin.ext hx
    subst x
    exact checked_6 a b c d e link future
  · have he : x=(7 : Fin 19) := Fin.ext hx
    subst x
    exact checked_7 a b c d e link future
  · have he : x=(8 : Fin 19) := Fin.ext hx
    subst x
    exact checked_8 a b c d e link future
  · have he : x=(9 : Fin 19) := Fin.ext hx
    subst x
    exact checked_9 a b c d e link future
  · have he : x=(10 : Fin 19) := Fin.ext hx
    subst x
    exact checked_10 a b c d e link future
  · have he : x=(11 : Fin 19) := Fin.ext hx
    subst x
    exact checked_11 a b c d e link future
  · have he : x=(12 : Fin 19) := Fin.ext hx
    subst x
    exact checked_12 a b c d e link future
  · have he : x=(13 : Fin 19) := Fin.ext hx
    subst x
    exact checked_13 a b c d e link future
  · have he : x=(14 : Fin 19) := Fin.ext hx
    subst x
    exact checked_14 a b c d e link future
  · have he : x=(15 : Fin 19) := Fin.ext hx
    subst x
    exact checked_15 a b c d e link future
  · have he : x=(16 : Fin 19) := Fin.ext hx
    subst x
    exact checked_16 a b c d e link future
  · have he : x=(17 : Fin 19) := Fin.ext hx
    subst x
    exact checked_17 a b c d e link future
  · have he : x=(18 : Fin 19) := Fin.ext hx
    subst x
    exact checked_18 a b c d e link future

theorem profile_values (x a b c d e : Nat) (q62 q63 q64 q65 : List Nat)
    (p : Profile x a b c d e q62 q63 q64 q65) :
    x∈[0,1,4,5,6,8,9,10,11,12,14,15,16,17] := by
  rcases p with p | p | p | p | p | p | p | p | p
  · rw [p.1]
    decide
  · rcases p.1 with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  · rcases p.1 with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  · rcases p.1 with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  · rcases p.1 with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  · rcases p.1 with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  · rcases p.1 with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_⟩ <;> decide
  · rcases p.1 with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  · rcases p.1 with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide

private theorem bit_cases (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

/-- Structural projection of the accepted61 fourth profile only.
No old classifier is evaluated again. -/
theorem six_prior (A C H : Nat) (q62 q63 q64 q65 : List Nat)
    (p : Terminal61SixFourFourth.Profile 6 A C H q62 q63 q64 q65) :
    (A=0 ∧ q65=[5,13,6]) ∨ (A=0 ∧ q65=[5,13,7]) ∨
      (A=1 ∧ q65=[5,13,8]) := by
  rcases p with p | p | p | p | p | p
  · rcases p.1 with ⟨bad,_⟩ | ⟨bad,_⟩ <;> cases bad
  · rcases p.1 with ⟨bad,_⟩ | ⟨_,ha⟩
    · cases bad
    · rcases bit_cases C p.2.1 with hC | hC
      · exact Or.inl ⟨ha,by simpa only [hC,Nat.add_zero] using p.2.2.2.2.2.2⟩
      · exact Or.inr (Or.inl ⟨ha,by simpa only [hC] using p.2.2.2.2.2.2⟩)
  · rcases p.1 with ⟨bad,_⟩ | ⟨_,ha⟩
    · cases bad
    · exact Or.inr (Or.inr ⟨ha,p.2.2.2.2.2.2⟩)
  · rcases p.1 with ⟨bad,_⟩ | ⟨bad,_⟩ <;> cases bad
  · rcases p.1 with ⟨bad,_⟩ | ⟨bad,_⟩ <;> cases bad
  · rcases p.1 with ⟨bad,_⟩ | ⟨bad,_⟩ <;> cases bad

#print axioms certificate
#print axioms profile_values
#print axioms six_prior
end W20ScalarT240.Terminal61SixFourSixFifth
