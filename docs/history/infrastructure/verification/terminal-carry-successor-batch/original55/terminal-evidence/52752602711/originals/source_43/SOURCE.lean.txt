import P196.W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenAlgebra
import P196.W20ScalarT240.Terminal65SeventeenFourthAlgebra

namespace W20ScalarT240.Terminal61EightTwelveFourteenFifth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row62 (x : Fin 16) (a : Fin 2) : List Nat :=
  (step 61 [7,8,12,14,x.val] a.val).take 5
def row63 (x : Fin 16) (a b : Fin 2) : List Nat :=
  (step 62 (row62 x a) b.val).take 5
def row64 (x : Fin 16) (a b c : Fin 2) : List Nat :=
  (step 63 (row63 x a b) c.val).take 5
def row65 (x : Fin 16) (a b c d : Fin 2) : List Nat :=
  (step 64 (row64 x a b c) d.val).take 4

def Selected (x a c r : Nat) : Prop :=
  (x,a,c,r)∈[(11,0,0,12),(13,0,1,12),(13,1,0,13),(15,1,0,12)]

private def Gate (x : Fin 16) (a b c d : Fin 2) : Prop :=
  (x.val+a.val)/10=1 →
  9≤(row65 x a b c d).getD 3 0 →
  ((row65 x a b c d).getD 2 0=11 →
    (row65 x a b c d).getD 3 0∈[12,13,16,17,18]) →
  Selected x.val a.val c.val ((row65 x a b c d).getD 3 0) ∧
    (row65 x a b c d).getD 2 0=11

set_option synthInstance.maxSize 4096 in
private noncomputable instance (x : Fin 16) (a b c d : Fin 2) :
    Decidable (Gate x a b c d) := by
  unfold Gate Selected
  infer_instance

private theorem cell9 : ∀ a b c d : Fin 2, Gate ⟨9,by decide⟩ a b c d := by
  decide +kernel
private theorem cell10 : ∀ a b c d : Fin 2, Gate ⟨10,by decide⟩ a b c d := by
  decide +kernel
private theorem cell11 : ∀ a b c d : Fin 2, Gate ⟨11,by decide⟩ a b c d := by
  decide +kernel
private theorem cell12 : ∀ a b c d : Fin 2, Gate ⟨12,by decide⟩ a b c d := by
  decide +kernel
private theorem cell13 : ∀ a b c d : Fin 2, Gate ⟨13,by decide⟩ a b c d := by
  decide +kernel
private theorem cell14 : ∀ a b c d : Fin 2, Gate ⟨14,by decide⟩ a b c d := by
  decide +kernel
private theorem cell15 : ∀ a b c d : Fin 2, Gate ⟨15,by decide⟩ a b c d := by
  decide +kernel

private theorem source_range (x a : Nat) (hx : x≤15) (ha : a≤1)
    (first : (x+a)/10=1) :
    x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 := by
  omega

theorem certificate (x : Fin 16) (a b c d : Fin 2)
    (first : (x.val+a.val)/10=1)
    (lower : 9≤(row65 x a b c d).getD 3 0)
    (eleven : (row65 x a b c d).getD 2 0=11 →
      (row65 x a b c d).getD 3 0∈[12,13,16,17,18]) :
    Selected x.val a.val c.val ((row65 x a b c d).getD 3 0) ∧
      (row65 x a b c d).getD 2 0=11 := by
  have choices := source_range x.val a.val
    (Nat.le_of_lt_succ x.isLt) (Nat.le_of_lt_succ a.isLt) first
  rcases choices with x9 | x10 | x11 | x12 | x13 | x14 | x15
  · have hx : x=⟨9,by decide⟩ := Fin.ext x9
    subst x
    exact cell9 a b c d first lower eleven
  · have hx : x=⟨10,by decide⟩ := Fin.ext x10
    subst x
    exact cell10 a b c d first lower eleven
  · have hx : x=⟨11,by decide⟩ := Fin.ext x11
    subst x
    exact cell11 a b c d first lower eleven
  · have hx : x=⟨12,by decide⟩ := Fin.ext x12
    subst x
    exact cell12 a b c d first lower eleven
  · have hx : x=⟨13,by decide⟩ := Fin.ext x13
    subst x
    exact cell13 a b c d first lower eleven
  · have hx : x=⟨14,by decide⟩ := Fin.ext x14
    subst x
    exact cell14 a b c d first lower eleven
  · have hx : x=⟨15,by decide⟩ := Fin.ext x15
    subst x
    exact cell15 a b c d first lower eleven

theorem selected_values (x a c r : Nat) (selected : Selected x a c r) :
    x∈[11,13,15] ∧ (r=12 ∨ r=13) := by
  simp only [Selected,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem source65_one (z a b c v : Nat)
    (selected : Terminal65Third.Selection 17 z a b c v)
    (hz : z=11 ∨ z=12) : a=1 := by
  rcases hz with rfl | rfl
  · have exactPort : a=1 ∧ c=1 ∧ v=10 := by
      simpa [Terminal65Third.Selection] using selected
    exact exactPort.1
  · have exactPort : a=1 ∧ c=1 ∧ v=14 := by
      simpa [Terminal65Third.Selection] using selected
    exact exactPort.1

theorem cut65_lower (w a : Nat) (ha : a≤1)
    (gate : (w+a)/10=1) : 9≤w := by
  omega

theorem row60_twelve_one (v : Fin 19) (c : Fin 2)
    (hv : v.val=12) (hc : c.val=1) :
    Terminal57FiveHighMiddle.row60 v c=[11,14,3,18,5] := by
  have vv : v=⟨12,by decide⟩ := Fin.ext hv
  have cc : c=⟨1,by decide⟩ := Fin.ext hc
  subst v
  subst c
  rfl

theorem incoming60_image (w a : Nat) :
    ((step 60 [11,14,3,18,5,w] a).take 5).getD 4 0=
      w%10+(5+(w+a)/10)%10 := by
  rfl

theorem incoming60_upper (w a : Nat) (hw : w≤18) (ha : a≤1) :
    w%10+(5+(w+a)/10)%10≤15 := by
  have quotient : (w+a)/10≤1 := by omega
  have small : 5+(w+a)/10<10 := by omega
  rw [Nat.mod_eq_of_lt small]
  have rem := Nat.mod_lt w (by decide : 0<10)
  omega

theorem eleven_twelve_thirteen (w a c z : Nat)
    (selected : Terminal65SeventeenFourth.ElevenSource w a c z)
    (hw : w=12 ∨ w=13) :
    c=1 ∧ (w,a,z)∈[(12,0,1),(12,1,3),(13,0,5),(13,1,7)] := by
  rcases selected with ⟨c1,ports⟩
  refine ⟨c1,?_⟩
  simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at ports ⊢
  omega

#print axioms certificate
#print axioms selected_values
#print axioms source65_one
#print axioms cut65_lower
#print axioms row60_twelve_one
#print axioms incoming60_image
#print axioms incoming60_upper
#print axioms eleven_twelve_thirteen
end W20ScalarT240.Terminal61EightTwelveFourteenFifth
