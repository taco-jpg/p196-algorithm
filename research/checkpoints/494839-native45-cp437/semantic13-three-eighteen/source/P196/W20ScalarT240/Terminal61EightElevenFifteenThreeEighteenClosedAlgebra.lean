import P196.W20ScalarT240.Terminal61EightElevenFifteenRefinedAlgebra

namespace W20ScalarT240.Terminal61EightElevenFifteenThreeEighteenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem row63_ten : ∀ b : Fin 2,
    Terminal61EightElevenFifteen.row63 10 ⟨0,by decide⟩ b=[7,14,11,6,4] := by
  decide +kernel
private theorem row63_fourteen : ∀ b : Fin 2,
    Terminal61EightElevenFifteen.row63 14 ⟨1,by decide⟩ b=[7,14,11,6,4] := by
  decide +kernel

theorem source63_port (x : Nat) (a b c d e : Fin 2)
    (h : Terminal61EightElevenFifteen.Result x a b c d e)
    (q : Terminal61EightElevenFifteen.row65 x a b c d=[5,13,7,3]) :
    c.val=1 ∧ Terminal61EightElevenFifteen.row63 x a b=[7,14,11,6,4] := by
  have cut := (Terminal61EightElevenFifteenRefined.seven_three_conditions
    x a b c d e h q).1
  have sourceCases : (x=10 ∧ a.val=0) ∨ (x=14 ∧ a.val=1) := by
    unfold Terminal61EightElevenFifteen.Result at h
    rcases h with h | h | h | h | h | h
    · rcases h with ⟨_,_,_,_,p | p⟩
      · simp_all
      · simp_all
    · simp_all
    · simp_all
    · exact h.1
    · rcases h with ⟨_,p | p⟩ <;> simp_all
    · simp_all
  refine ⟨cut,?_⟩
  rcases sourceCases with ⟨rfl,ha⟩ | ⟨rfl,ha⟩
  · have av : a=(⟨0,by decide⟩ : Fin 2) := Fin.ext ha
    subst a
    exact row63_ten b
  · have av : a=(⟨1,by decide⟩ : Fin 2) := Fin.ext ha
    subst a
    exact row63_fourteen b

def row66five (a : Fin 2) : List Nat :=
  (step 65 [5,13,7,3,18] a.val).take 5
def row67five (a b : Fin 2) : List Nat :=
  (step 66 (row66five a) b.val).take 5
def row68five (a b c : Fin 2) : List Nat :=
  (step 67 (row67five a b) c.val).take 5
def row69four (a b c d : Fin 2) : List Nat :=
  (step 68 (row68five a b c) d.val).take 4

def OldPort (a b c d : Fin 2) : Prop :=
  a.val=0 ∧ c.val=1 ∧
  row66five a=[11,6,15,7,16] ∧
  row67five a b=[11,8,12,13,14] ∧
  row68five a b c=[3,18,5,8,10] ∧
  row69four a b c d=[12,14,13,9]

private theorem old_cells : ∀ a b c d : Fin 2,
    (row69four a b c d=[12,14,13,8] ∨ row69four a b c d=[12,14,13,9]) →
    OldPort a b c d := by
  decide +kernel

theorem old_certificate (a b c d : Fin 2)
    (h : row69four a b c d=[12,14,13,8] ∨ row69four a b c d=[12,14,13,9]) :
    OldPort a b c d :=
  old_cells a b c d h

theorem moving64_lower (s k : Nat) (hs : s≤18) (hk : k≤1) :
    8≤((step 64 [15,9,3,13,9,8,s] k).take 6).getD 5 0 := by
  change 8≤s%10+(8+(s+k)/10)%10
  have quotient : (s+k)/10≤1 := by omega
  have small : 8+(s+k)/10<10 := by omega
  rw [Nat.mod_eq_of_lt small]
  omega

theorem moving64_zero_preimage (s k : Nat) (hs : s≤18) (hk : k≤1)
    (image : ((step 64 [15,9,3,13,9,8,s] k).take 6).getD 5 0=8) : s=0 := by
  change s%10+(8+(s+k)/10)%10=8 at image
  have quotient : (s+k)/10≤1 := by omega
  have small : 8+(s+k)/10<10 := by omega
  rw [Nat.mod_eq_of_lt small] at image
  have zero : (s+k)/10=0 := by omega
  have smallS : s<10 := by omega
  rw [Nat.mod_eq_of_lt smallS] at image
  omega

theorem source63_sixth (t k : Nat) (ht : t≤18) (hk : k≤1)
    (cut : (t+k)/10=1)
    (image : ((step 63 [7,14,11,6,4,t] k).take 6).getD 5 0=8) :
    t=14 ∧ k=0 := by
  change t%10+(t+k)%10=8 at image
  by_cases small : t<10
  · rw [Nat.mod_eq_of_lt small] at image
    omega
  · have quotient : t/10=1 := by omega
    omega

theorem source63_seventh_positive (r k : Nat)
    (cut : (r+k)/10=0) :
    1≤((step 63 [7,14,11,6,4,14,r] k).take 7).getD 6 0 := by
  change 1≤(r+1)%10+(r+k)%10
  have small : r+k<10 := by omega
  rw [Nat.mod_eq_of_lt small]
  by_cases last : r=9
  · subst r
    omega
  · have lowSmall : r+1<10 := by omega
    rw [Nat.mod_eq_of_lt lowSmall]
    omega

def row66six (u : Fin 2) (a : Fin 2) : List Nat :=
  (step 65 [5,13,7,3,18,8+u.val] a.val).take 6
def row67six (u : Fin 2) (a b : Fin 2) : List Nat :=
  (step 66 (row66six u a) b.val).take 6
def row68six (u : Fin 2) (a b c : Fin 2) : List Nat :=
  (step 67 (row67six u a b) c.val).take 6
def row69five (u : Fin 2) (a b c d : Fin 2) : List Nat :=
  (step 68 (row68six u a b c) d.val).take 5

def NextGate (u a b c d : Fin 2) : Prop :=
  (8+u.val+a.val)/10=0 ∧
  ((row67six u a b).getD 5 0+c.val)/10=1 ∧
  (row69five u a b c d).getD 4 0≤3

def NextPort (u a b c d : Fin 2) : Prop :=
  u.val=0 ∧ a.val=0 ∧ c.val=0 ∧
  row66six u a=[11,6,15,7,16,17] ∧
  row67six u a b=[11,8,12,13,14,15] ∧
  row68six u a b c=[3,18,5,8,10,11] ∧
  row69five u a b c d=[12,14,13,9,3]

private noncomputable instance (u a b c d : Fin 2) :
    Decidable (NextGate u a b c d → NextPort u a b c d) := by
  unfold NextGate NextPort
  infer_instance

private theorem next_cells : ∀ u a b c d : Fin 2,
    NextGate u a b c d → NextPort u a b c d := by
  decide +kernel

theorem next_certificate (u a b c d : Fin 2)
    (gate : NextGate u a b c d) : NextPort u a b c d :=
  next_cells u a b c d gate

#print axioms source63_port
#print axioms old_certificate
#print axioms moving64_lower
#print axioms moving64_zero_preimage
#print axioms source63_sixth
#print axioms source63_seventh_positive
#print axioms next_certificate
end W20ScalarT240.Terminal61EightElevenFifteenThreeEighteenClosed
