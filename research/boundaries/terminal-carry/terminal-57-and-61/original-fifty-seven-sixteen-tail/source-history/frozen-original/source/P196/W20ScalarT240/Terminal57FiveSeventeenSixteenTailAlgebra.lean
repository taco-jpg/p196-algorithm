import P196.W20ScalarT240.Terminal57FiveSeventeenSixteenHighAlgebra

namespace W20ScalarT240.Terminal57FiveSeventeenSixteenTail
open Terminal76Boundary Terminal57FiveSeventeenSixteenLow
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem eleven_one_ports (b c d : Fin 2)
    (selected : Terminal57FiveSeventeenSixteenHigh.FutureCases 11 1 b c d) :
    c.val=0 ∧ d.val=0 := by
  unfold Terminal57FiveSeventeenSixteenHigh.FutureCases at selected
  omega

theorem eleven_one_rows : ∀ b : Fin 2,
    row58 11 1=[16,18,11,15,14,4] ∧
    row59 11 1 b=[15,16,11,8,11,9] ∧
    row60 11 1 b 0=[11,14,3,18,2,9] ∧
    row61 11 1 b 0 0=[7,8,12,11,11] := by
  decide +kernel

def next59 (r a : Nat) : Nat :=
  r%10+(4+(r+a)/10)%10
def next60 (s b : Nat) : Nat :=
  (s+1)%10+(s+b)%10

theorem tail58_image (r a : Nat) :
    ((step 58 [16,18,11,15,14,4,r] a).take 7).getD 6 0=next59 r a := by
  rfl

theorem tail59_image (s b : Nat) :
    ((step 59 [15,16,11,8,11,9,s] b).take 7).getD 6 0=next60 s b := by
  rfl

theorem tail_forced (r a s b t d : Nat)
    (rb : r≤18) (ab : a≤1)
    (first : s=next59 r a)
    (middle : (s+b)/10=0)
    (second : t=next60 s b)
    (target : (t+d)/10=0) : t=9 ∧ d=0 := by
  have quotient : (r+a)/10=0 ∨ (r+a)/10=1 := by omega
  have lower : 4≤s := by
    unfold next59 at first
    rcases quotient with q0 | q1
    · rw [q0] at first
      change s=r%10+4 at first
      omega
    · rw [q1] at first
      change s=r%10+5 at first
      omega
  have upper : s≤9 := by omega
  have sbSmall : s+b<10 := by omega
  by_cases sNine : s=9
  · have bZero : b=0 := by omega
    have tNine : t=9 := by
      simpa only [next60,sNine,bZero] using second
    exact ⟨tNine,by omega⟩
  · have nextSmall : s+1<10 := by omega
    unfold next60 at second
    rw [Nat.mod_eq_of_lt nextSmall,Nat.mod_eq_of_lt sbSmall] at second
    omega

theorem tail60_row :
    (step 60 [11,14,3,18,2,9,9] 0).take 6=[7,8,12,11,11,18] := by
  decide +kernel

def Chosen (r alpha k gamma : Nat) : Prop :=
  (r=11 ∧ alpha=0 ∧ k=11 ∧ gamma=0) ∨
  (r=13 ∧ alpha=0 ∧ k=15 ∧ gamma=1)

theorem choose_source (r alpha k : Nat) (gamma c d : Fin 2)
    (selected : Terminal57FiveSeventeenSixteenHigh.Selected r alpha k gamma c d)
    (excluded : ¬(k=11 ∧ gamma.val=1)) :
    Chosen r alpha k gamma.val := by
  unfold Terminal57FiveSeventeenSixteenHigh.Selected at selected
  unfold Chosen
  omega

theorem remaining_rows : ∀ b c d : Fin 2,
    (row58 11 0=[16,18,11,15,14,3] ∧
     row59 11 0 b=[15,16,11,8,11,8] ∧
     row60 11 0 b c=[11,14,3,18,2,17+c.val] ∧
     row61 11 0 b c d=[7,8,12,11,10+c.val]) ∧
    (row58 15 1=[16,18,11,15,14,12] ∧
     row59 15 1 b=[15,16,11,8,11,8] ∧
     row60 15 1 b c=[11,14,3,18,2,17+c.val] ∧
     row61 15 1 b c d=[7,8,12,11,10+c.val]) := by
  decide +kernel

theorem chosen_values (r alpha k gamma : Nat) (h : Chosen r alpha k gamma) :
    (r=11 ∨ r=13) ∧ alpha=0 ∧
      ((k=11 ∧ gamma=0) ∨ (k=15 ∧ gamma=1)) := by
  unfold Chosen at h
  omega

#print axioms eleven_one_ports
#print axioms eleven_one_rows
#print axioms tail58_image
#print axioms tail59_image
#print axioms tail_forced
#print axioms tail60_row
#print axioms choose_source
#print axioms remaining_rows
#print axioms chosen_values
end W20ScalarT240.Terminal57FiveSeventeenSixteenTail
