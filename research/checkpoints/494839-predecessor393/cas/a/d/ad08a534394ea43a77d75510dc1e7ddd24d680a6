import P196.W20ScalarT240.Terminal57SixtyFiveRefined

namespace W20ScalarT240.Terminal56SixProfile
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The actual56 fourth coefficient is recovered from the moving image. -/
theorem fourth_inverse : ∀ w : Fin 19, ∀ d : Fin 2,
    (step 56 [14,12,6,w.val] d.val).take 3=[8,9,7] →
    w.val=1 ∨ w.val=10 := by
  decide +kernel

/-- The moving56 incoming third is at least six before using any57 domain. -/
theorem third_lower : ∀ w : Fin 19, ∀ d : Fin 2,
    6≤((step 56 [14,12,6,w.val] d.val).take 3).getD 2 0 := by
  decide +kernel

def row57 (w : Nat) (x : Fin 19) (e : Fin 2) : List Nat :=
  (step 56 [14,12,6,w,x.val] e.val).take 4

def Port (y a : Nat) : Prop :=
  (y,a)∈[(3,0),(4,0),(7,1),(8,1),(13,1),(18,0)]

/-- This is a projection of the accepted full future, not a new classifier. -/
theorem port_of_selection (k y a s t c v h : Nat)
    (hs : Terminal57SixtyFive.Selection57 k y a s t c v h) (hk : k=9) :
    Port y a := by
  simp only [Terminal57SixtyFive.Selection57,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hs
  rcases hs with
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals simp_all [Port]

/-- The actual56 fifth, its cut4, actual57 cut4 and the whole57 four-prefix
stay paired. The actual56 cut5 is retained separately by the row definition. -/
def FifthProfile (w x d a : Nat) (q57 : List Nat) : Prop :=
  (w=1 ∨ w=10) ∧
  (x,d,a,q57)∈[
    (2,0,0,[8,9,7,3]),(3,0,0,[8,9,7,4]),
    (6,0,1,[8,9,7,7]),(7,0,1,[8,9,7,8]),
    (11,1,0,[8,9,7,3]),(12,1,0,[8,9,7,4]),
    (15,1,1,[8,9,7,7]),(16,1,1,[8,9,7,8])]

private def Gate (w : Nat) (x : Fin 19) (e a : Fin 2) : Prop :=
  Port ((row57 w x e).getD 3 0) a.val →
    FifthProfile w x.val ((x.val+e.val)/10) a.val (row57 w x e)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (w : Nat) (x : Fin 19) (e a : Fin 2) :
    Decidable (Gate w x e a) := by
  unfold Gate Port FifthProfile
  infer_instance

private theorem one_case : ∀ x : Fin 19, ∀ e a : Fin 2,
    Gate 1 x e a := by decide +kernel
private theorem ten_case : ∀ x : Fin 19, ∀ e a : Fin 2,
    Gate 10 x e a := by decide +kernel

theorem certificate (w : Nat) (x : Fin 19) (e a : Fin 2)
    (hw : w=1 ∨ w=10) (hp : Port ((row57 w x e).getD 3 0) a.val) :
    FifthProfile w x.val ((x.val+e.val)/10) a.val (row57 w x e) := by
  rcases hw with rfl | rfl
  · exact one_case x e a hp
  · exact ten_case x e a hp

theorem selected_values (w x d a : Nat) (q57 : List Nat)
    (h : FifthProfile w x d a q57) :
    x∈[2,3,6,7,11,12,15,16] ∧
    d=(if x<10 then 0 else 1) ∧
    q57.getD 3 0∈[3,4,7,8] ∧ q57.getD 3 0<10 := by
  have hs := h.2
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hs
  rcases hs with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  all_goals decide

/-- fourth57, cut57four, second61, third61, cut61three, second65, cut65two. -/
def FuturePort (y a s t c v h : Nat) : Prop :=
  (y,a,s,t,c,v,h)∈[
    (3,0,6,4,0,13,0),
    (4,0,6,8,1,13,0),(4,0,6,9,0,15,1),
    (7,1,6,4,0,13,0),
    (8,1,6,8,1,13,0),(8,1,6,9,0,15,1)]

theorem future_of_selection (k y a s t c v h : Nat)
    (hs : Terminal57SixtyFive.Selection57 k y a s t c v h)
    (hk : k=9) (hy : y<10) : FuturePort y a s t c v h := by
  simp only [Terminal57SixtyFive.Selection57,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hs
  rcases hs with
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals simp_all [FuturePort]

theorem future_values (y a s t c v h : Nat)
    (hs : FuturePort y a s t c v h) :
    (y+a)/10=0 ∧ s=6 ∧ t∈[4,8,9] := by
  simp only [FuturePort,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hs
  rcases hs with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals decide

#print axioms fourth_inverse
#print axioms third_lower
#print axioms certificate
#print axioms selected_values
#print axioms future_of_selection
#print axioms future_values
end W20ScalarT240.Terminal56SixProfile
