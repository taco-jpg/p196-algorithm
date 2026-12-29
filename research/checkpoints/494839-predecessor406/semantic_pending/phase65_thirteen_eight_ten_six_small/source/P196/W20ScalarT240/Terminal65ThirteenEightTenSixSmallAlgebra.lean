import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal65ThirteenEightTenSixSmall
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def sixth66 (z a : Nat) : Nat := z%10+(z+a)%10
def sixth67 (u b : Nat) : Nat := (u+1)%10+(14+(u+b)/10)%10
def sixth68 (v c : Nat) : Nat := v%10+(v+c)%10
def fifth69 (w d : Nat) : Nat := (w+1)%10+(11+(w+d)/10)%10

def row66 (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 65 [5,13,8,10,6,z.val] a.val).take 6
def row67 (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 66 (row66 z a) b.val).take 6
def row68 (z : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 67 (row67 z a b) c.val).take 6
def row69 (z : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 68 (row68 z a b c) d.val).take 5

def Result (z : Fin 19) (a b c d : Fin 2) : Prop :=
  let u := sixth66 z.val a.val
  let v := sixth67 u b.val
  let w := sixth68 v c.val
  let y := fifth69 w d.val
  row66 z a=[11,6,18,0,14,u] ∧
  row67 z a b=[11,8,15,9,5,v] ∧
  row68 z a b c=[3,18,10,9,11,w] ∧
  row69 z a b c d=[12,10,1,2,y] ∧
  u∈[0,1,2,3,9] ∧ 4≤v ∧ v≤8 ∧ 8≤w ∧ w≤17 ∧ 1≤y ∧ y≤10

private theorem cell9 : ∀ a b c d : Fin 2,
    (9+a.val)/10=1 → Result (9 : Fin 19) a b c d := by
  unfold Result
  decide +kernel

private theorem cell10 : ∀ a b c d : Fin 2,
    (10+a.val)/10=1 → Result (10 : Fin 19) a b c d := by
  unfold Result
  decide +kernel

private theorem cell11 : ∀ a b c d : Fin 2,
    (11+a.val)/10=1 → Result (11 : Fin 19) a b c d := by
  unfold Result
  decide +kernel

theorem certificate (z : Fin 19) (a b c d : Fin 2)
    (upper : z.val≤11) (gate : (z.val+a.val)/10=1) : Result z a b c d := by
  have ha : a.val≤1 := Nat.le_of_lt_succ a.isLt
  have source : z.val=9 ∨ z.val=10 ∨ z.val=11 := by omega
  rcases source with h9 | h10 | h11
  · have eq : z=(9 : Fin 19) := Fin.ext h9
    subst z
    exact cell9 a b c d gate
  · have eq : z=(10 : Fin 19) := Fin.ext h10
    subst z
    exact cell10 a b c d gate
  · have eq : z=(11 : Fin 19) := Fin.ext h11
    subst z
    exact cell11 a b c d gate

theorem selected_fifth_bounds (z : Fin 19) (a b c d : Fin 2)
    (selected : Result z a b c d) :
    1≤(row69 z a b c d).getD 4 0 ∧ (row69 z a b c d).getD 4 0≤10 := by
  rcases selected with ⟨_,_,_,q69,_,_,_,_,_,lower,upper⟩
  rw [q69]
  exact ⟨lower,upper⟩

theorem moving68_fifth_image (w d : Nat) :
    ((step 68 [3,18,10,9,11,w] d).take 5).getD 4 0=fifth69 w d := by
  rfl

theorem fourth_fifth_negative_control :
    ((step 68 [3,18,10,9,11,8] 0).take 5).getD 3 0=2 ∧
    ((step 68 [3,18,10,9,11,8] 0).take 5).getD 4 0=10 ∧
    ((step 68 [3,18,10,9,11,8] 0).take 5).getD 4 0≠2 := by
  decide +kernel

#print axioms certificate
#print axioms selected_fifth_bounds
#print axioms moving68_fifth_image
#print axioms fourth_fifth_negative_control
end W20ScalarT240.Terminal65ThirteenEightTenSixSmall
