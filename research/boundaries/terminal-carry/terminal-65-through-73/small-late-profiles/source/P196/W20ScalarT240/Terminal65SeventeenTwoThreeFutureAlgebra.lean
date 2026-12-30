import P196.W20ScalarT240.Terminal65SeventeenClean
import P196.W20ScalarT240.Terminal69ThirdAlgebra
import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal65SeventeenTwoThreeFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def SourcePort (m x : Nat) : Prop :=
  (m=0 ∧ x∈[6,7,8,9]) ∨ (m=1 ∧ x∈[8,9])

theorem clean_row68_two (b : Fin 2) :
    Terminal65SeventeenFourth.row68 17 (2 : Fin 19) (1 : Fin 2) b (1 : Fin 2)=
      [3,18,5,6] := by
  have fixed : ∀ e : Fin 2,
      Terminal65SeventeenFourth.row68 17 (2 : Fin 19) (1 : Fin 2) e (1 : Fin 2)=
        [3,18,5,6] := by
    decide +kernel
  exact fixed b

theorem clean_row68_three (b : Fin 2) :
    Terminal65SeventeenFourth.row68 17 (3 : Fin 19) (0 : Fin 2) b (1 : Fin 2)=
      [3,18,5,8] := by
  have fixed : ∀ e : Fin 2,
      Terminal65SeventeenFourth.row68 17 (3 : Fin 19) (0 : Fin 2) e (1 : Fin 2)=
        [3,18,5,8] := by
    decide +kernel
  exact fixed b

theorem moving68_lower (m : Fin 2) (w e : Nat) (hw : w≤18) (he : e≤1) :
    6+2*m.val≤((step 68 [3,18,5,6+2*m.val,w] e).take 4).getD 3 0 := by
  have hm : m.val=0 ∨ m.val=1 := by have bound := m.isLt; omega
  have hq : (w+e)/10≤1 := by omega
  rcases hm with h0 | h1
  · have fixed : m=(0 : Fin 2) := Fin.ext h0
    subst m
    change 6≤w%10+(6+(w+e)/10)%10
    have reduced : (6+(w+e)/10)%10=6+(w+e)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rw [reduced]
    omega
  · have fixed : m=(1 : Fin 2) := Fin.ext h1
    subst m
    change 8≤w%10+(8+(w+e)/10)%10
    have reduced : (8+(w+e)/10)%10=8+(w+e)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rw [reduced]
    omega

theorem source_ports (m : Fin 2) (x : Nat)
    (lower : 6+2*m.val≤x) (upper : x≤9) : SourcePort m.val x := by
  have hm : m.val=0 ∨ m.val=1 := by have bound := m.isLt; omega
  simp only [SourcePort,List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem clean_ports (m : Fin 2) (w a c z : Nat)
    (hw : w=2+m.val) (selected : Terminal65SeventeenClean.GoodSource w a c z) :
    a=1-m.val ∧ c=1 ∧ z=11+2*m.val := by
  have hm := m.isLt
  simp only [Terminal65SeventeenClean.GoodSource,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq] at selected
  omega

def row70 (m x : Nat) (a : Fin 2) : List Nat :=
  (step 69 [12,14,11+2*m,x] a.val).take 4
def row71 (m x : Nat) (a b : Fin 2) : List Nat :=
  (step 70 (row70 m x a) b.val).take 4
def row72 (m x : Nat) (a b c : Fin 2) : List Nat :=
  (step 71 (row71 m x a b) c.val).take 4
def row73 (m x : Nat) (a b c d : Fin 2) : List Nat :=
  (step 72 (row72 m x a b c) d.val).take 3

def FinalPort (m x a z : Nat) : Prop :=
  (m=0 ∧ x=6 ∧ z∈[13,14,15,16]) ∨
  (m=1 ∧ ((x=8 ∧ a=1) ∨ (x=9 ∧ a=0)) ∧ z∈[11,12,13,14])

private instance (m x a z : Nat) : Decidable (FinalPort m x a z) := by
  unfold FinalPort
  infer_instance

def Gate69 (m x : Nat) (a b c d : Fin 2) : Prop :=
  (x+a.val)/10=0 →
  ((row71 m x a b).getD 3 0+c.val)/10=m →
  11≤(row73 m x a b c d).getD 2 0 →
  (row73 m x a b c d).getD 2 0≠17 →
  FinalPort m x a.val ((row73 m x a b c d).getD 2 0)

private noncomputable instance (m x : Nat) (a b c d : Fin 2) :
    Decidable (Gate69 m x a b c d) := by
  unfold Gate69
  infer_instance

-- Only the4 and2 newly obtained fourth69 values are extended:64+32 cases.
private theorem eleven_checked : ∀ x : Fin 4, ∀ a b c d : Fin 2,
    Gate69 0 (6+x.val) a b c d := by
  decide +kernel

private theorem thirteen_checked : ∀ x : Fin 2, ∀ a b c d : Fin 2,
    Gate69 1 (8+x.val) a b c d := by
  decide +kernel

theorem certificate69 (m : Fin 2) (x : Nat) (a b c d : Fin 2)
    (source : SourcePort m.val x) : Gate69 m.val x a b c d := by
  rcases source with ⟨h0,values⟩ | ⟨h1,values⟩
  · have bounds : 6≤x ∧ x≤9 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at values
      omega
    have small : x-6<4 := by omega
    have offset : 6+(x-6)=x := by omega
    have result := eleven_checked ⟨x-6,small⟩ a b c d
    change Gate69 0 (6+(x-6)) a b c d at result
    simpa only [h0,offset] using result
  · have bounds : 8≤x ∧ x≤9 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at values
      omega
    have small : x-8<2 := by omega
    have offset : 8+(x-8)=x := by omega
    have result := thirteen_checked ⟨x-8,small⟩ a b c d
    change Gate69 1 (8+(x-8)) a b c d at result
    simpa only [h1,offset] using result

theorem third_ports (m : Fin 2) (u z a c : Nat)
    (hu : u=1) (hz : z=11+2*m.val) (ha : a=0)
    (formula : z=1+10*u+4*a+2*c) : c=m.val := by
  omega

#print axioms clean_row68_two
#print axioms clean_row68_three
#print axioms moving68_lower
#print axioms source_ports
#print axioms clean_ports
#print axioms certificate69
#print axioms third_ports
end W20ScalarT240.Terminal65SeventeenTwoThreeFuture
