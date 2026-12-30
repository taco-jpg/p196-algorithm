import P196.W20ScalarT240.Terminal61EightFourthAlgebra
import P196.W20ScalarT240.Terminal57FiveHighMiddleAlgebra
import P196.W20ScalarT240.ColumnNormalization

namespace W20ScalarT240.Terminal61EightTwelveElevenSmall
open Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row62 (x : Nat) (a : Fin 2) : List Nat :=
  (step 61 [7,8,12,11,x] a.val).take 5
def row63 (x : Nat) (a b : Fin 2) : List Nat :=
  (step 62 (row62 x a) b.val).take 5
def row64 (x : Nat) (a b c : Fin 2) : List Nat :=
  (step 63 (row63 x a b) c.val).take 5
def row65 (x : Nat) (a b c d : Fin 2) : List Nat :=
  (step 64 (row64 x a b c) d.val).take 4

def Later (q : List Nat) : Prop :=
  (q.getD 2 0=16 ∧ q.getD 3 0∈[2,3,6,7,8]) ∨
  (q.getD 2 0=17 ∧ q.getD 3 0∈[2,3,7])

def Result (x : Nat) (a b c d : Fin 2) : Prop :=
  ((((x=2 ∧ a.val=1) ∨ (x=7 ∧ a.val=0)) ∧
      c.val=1 ∧ d.val=0 ∧ row64 x a b c=[15,9,7,18,9] ∧
      row65 x a b c d=[5,17,16,8]) ∨
    (x=10 ∧
      ((a.val=0 ∧ c.val=1 ∧ row64 x a b c=[15,9,7,9,12] ∧
        row65 x a b c d=[5,17,17,2]) ∨
       (a.val=1 ∧ c.val=0 ∧ row64 x a b c=[15,9,7,9,13] ∧
        row65 x a b c d=[5,17,17,3]))))

private def Gate (x : Nat) (a b c d : Fin 2) : Prop :=
  Later (row65 x a b c d) → Result x a b c d

set_option synthInstance.maxSize 4096 in
private noncomputable instance (x : Nat) (a b c d : Fin 2) :
    Decidable (Gate x a b c d) := by
  unfold Gate Later Result
  infer_instance

-- The separate fifth11 certificate is reused by the caller, not enumerated here.
private theorem checked_small : ∀ x : Fin 11, ∀ a b c d : Fin 2,
    Gate x.val a b c d := by
  decide +kernel

private theorem checked_twelve : ∀ a b c d : Fin 2,
    Gate 12 a b c d := by
  decide +kernel

theorem certificate (x : Nat) (hx : x≤12) (hne : x≠11) (a b c d : Fin 2)
    (later : Later (row65 x a b c d)) : Result x a b c d := by
  by_cases small : x<11
  · exact checked_small ⟨x,small⟩ a b c d later
  · have fixed : x=12 := by omega
    subst x
    exact checked_twelve a b c d later

theorem eleven_third (a c d r : Nat) (hd : d≤1)
    (h : Terminal61EightFourth.Selection 12 11 a c d r) : r=16 ∨ r=17 := by
  simp only [Terminal61EightFourth.Selection,Terminal61EightFourth.Eleven,
    Terminal61EightFourth.TwelveLow,Terminal61EightFourth.TwelveHigh] at h
  omega

theorem eleven_second (a v : Nat) (ha : a≤1)
    (h : Terminal61EightFourth.SourceEntry 12 ((11+a)/10) v) : v=17 := by
  have split := Terminal61EightFourth.entry_twelve _ _ h
  omega

theorem low_five (l : Nat) (hl : l≤1) : (norm [15,9,7,18,9] l).2=1 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> decide

theorem middle_eleven_ports (v c z : Nat) (lower : 7≤v)
    (h : Terminal57FiveHighMiddle.Selection v c z 11) :
    z=12 ∧ ((v=11 ∧ c=0) ∨ (v=15 ∧ c=1)) := by
  simp only [Terminal57FiveHighMiddle.Selection,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq] at h
  omega

theorem middle_eleven_zero :
    Terminal57FiveHighMiddle.row60 (11 : Fin 19) (0 : Fin 2)=[11,14,3,18,2] := by
  decide +kernel

theorem middle_fifteen_one :
    Terminal57FiveHighMiddle.row60 (15 : Fin 19) (1 : Fin 2)=[11,14,3,18,11] := by
  decide +kernel

theorem middle_eleven_zero_return (d : Fin 2) :
    Terminal57FiveHighMiddle.row61 (11 : Fin 19) (0 : Fin 2) d=[7,8,12,11] := by
  have fixed : ∀ e : Fin 2,
      Terminal57FiveHighMiddle.row61 (11 : Fin 19) (0 : Fin 2) e=[7,8,12,11] := by
    decide +kernel
  exact fixed d

theorem middle_fifteen_one_return (d : Fin 2) :
    Terminal57FiveHighMiddle.row61 (15 : Fin 19) (1 : Fin 2) d=[7,8,12,11] := by
  have fixed : ∀ e : Fin 2,
      Terminal57FiveHighMiddle.row61 (15 : Fin 19) (1 : Fin 2) e=[7,8,12,11] := by
    decide +kernel
  exact fixed d

private theorem checked_incoming : ∀ u : Fin 19, ∀ a : Fin 2,
    ((step 60 [11,14,3,18,2,u.val] a.val).take 5).getD 4 0≤12 ∧
    ((step 60 [11,14,3,18,11,u.val] a.val).take 5).getD 4 0≤12 := by
  decide +kernel

theorem incoming_upper (v : Nat) (hv : v=2 ∨ v=11)
    (u : Fin 19) (a : Fin 2) :
    ((step 60 [11,14,3,18,v,u.val] a.val).take 5).getD 4 0≤12 := by
  rcases hv with rfl | rfl
  · exact (checked_incoming u a).1
  · exact (checked_incoming u a).2

#print axioms certificate
#print axioms eleven_third
#print axioms eleven_second
#print axioms low_five
#print axioms middle_eleven_ports
#print axioms middle_eleven_zero
#print axioms middle_fifteen_one
#print axioms incoming_upper
#print axioms middle_eleven_zero_return
#print axioms middle_fifteen_one_return
end W20ScalarT240.Terminal61EightTwelveElevenSmall
