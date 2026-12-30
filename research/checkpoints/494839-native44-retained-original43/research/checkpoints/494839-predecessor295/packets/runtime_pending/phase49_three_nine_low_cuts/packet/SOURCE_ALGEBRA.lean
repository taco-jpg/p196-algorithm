import P196.W20ScalarT240.Terminal49ThreeNineAlgebra

namespace W20ScalarT240.Terminal50NineLowCuts
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row51 (x : Fin 19) (b : Fin 2) : List Nat :=
  (step 50 [0,8,9,9,x.val] b.val).take 5
def row52 (x : Fin 19) (b c : Fin 2) : List Nat :=
  (step 51 (row51 x b) c.val).take 5
def row53 (x : Fin 19) (b c d : Fin 2) : List Nat :=
  (step 52 (row52 x b c) d.val).take 4

def Profile (x : Fin 19) (b c d : Fin 2) : Prop :=
  x.val=0 ∧ c.val=0 ∧
  row51 x b=[6,8,17,18,9] ∧
  row52 x b c=[13,17,15,17,9] ∧
  row53 x b c d=[12,14,14,7+d.val]

private def Gate (x : Fin 19) (b c d : Fin 2) : Prop :=
  (x.val+b.val)/10=0 →
  ((row51 x b).getD 4 0+c.val)/10=0 →
  Profile x b c d

private noncomputable instance (x : Fin 19) (b c d : Fin 2) :
    Decidable (Gate x b c d) := by
  unfold Gate Profile
  infer_instance

private theorem checked : ∀ x : Fin 19, ∀ b c d : Fin 2, Gate x b c d := by
  decide +kernel

theorem certificate (x : Fin 19) (b c d : Fin 2)
    (h50 : (x.val+b.val)/10=0)
    (h51 : ((row51 x b).getD 4 0+c.val)/10=0) : Profile x b c d :=
  checked x b c d h50 h51

theorem source_row50 (y : Fin 19) (a : Fin 2)
    (hy : y.val=9 ∨ y.val=14) (ha : a.val=1) :
    Terminal49ThreeNine.q50 y a=[0,8,9,9] := by
  have ea : a=(1 : Fin 2) := Fin.ext ha
  subst a
  rcases hy with hy | hy
  · have ey : y=(9 : Fin 19) := Fin.ext hy
    subst y
    rfl
  · have ey : y=(14 : Fin 19) := Fin.ext hy
    subst y
    rfl

theorem selection_projection (y a b c z e : Nat)
    (h : Terminal49ThreeNine.Selection y a b c z e)
    (hy : y=9 ∨ y=14) (ha : a=1) :
    b=0 ∧ z=14+c ∧ e=1 := by
  rcases h with ⟨hy0,ha0,hb,hz,he⟩ | ⟨hy0,ha0,hc,hz,he⟩ |
    ⟨hy0,ha0,hz,he⟩ | ⟨hy0,ha0,hc,hz,he⟩ |
    ⟨hy0,ha0,hz,he⟩ | ⟨hy0,ha0,hc,hz,he⟩ | ⟨hy0,ha0,hb,hz,he⟩
  · exact ⟨hb,hz,he⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨hb,hz,he⟩

theorem source_nine_cut (y a : Nat) (h : Terminal49ThreeNine.SourcePairs y a)
    (hy : y=9) : a=1 := by
  simp only [Terminal49ThreeNine.SourcePairs,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨hy0,ha0⟩ | ⟨hy0,ha0⟩ | ⟨hy0,ha0⟩ | ⟨hy0,ha0⟩ |
    ⟨hy0,ha0⟩ | ⟨hy0,ha0⟩ | ⟨hy0,ha0⟩ <;> omega

#print axioms certificate
#print axioms source_row50
#print axioms selection_projection
#print axioms source_nine_cut
end W20ScalarT240.Terminal50NineLowCuts
