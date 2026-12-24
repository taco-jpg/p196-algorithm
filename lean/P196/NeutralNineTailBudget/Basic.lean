import P196.NeutralNineLeftCharge.Main

/-! Helpers for the actual neutral LEFT trailing-run projection.
Pending compilation: no constructor cut is justified by this draft.
The physical erosion argument is credited to e8's neutral LEFT recheck;
the intended new endpoint is its exact independent228-row budget. -/
namespace NeutralNineTailBudget

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.RepairedUniform

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def leadingNines : List Nat → Nat
  | [] => 0
  | x::P => if x=9 then leadingNines P+1 else 0

/-- Number of consecutive9 coefficients at the interface end of a free cap. -/
def tailNines (P : List Nat) : Nat := leadingNines P.reverse

private theorem leading_bound (P : List Nat) : leadingNines P≤P.length := by
  induction P with
  | nil => decide
  | cons x P ih =>
      simp only [leadingNines,List.length_cons]
      split <;> omega

private theorem leading_append (P R : List Nat) :
    leadingNines (P++R)=
      if leadingNines P=P.length then P.length+leadingNines R else leadingNines P := by
  induction P with
  | nil => simp [leadingNines]
  | cons x P ih =>
      by_cases hx : x=9
      · subst x
        simp only [List.cons_append,leadingNines,if_pos rfl,List.length_cons]
        rw [ih]
        by_cases hp : leadingNines P=P.length <;> simp [hp] <;> omega
      · simp [leadingNines,hx]

private theorem leading_replicate (n : Nat) : leadingNines (List.replicate n 9)=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,leadingNines,ih]

theorem tailNines_bound (P : List Nat) : tailNines P≤P.length := by
  simpa only [tailNines,List.length_reverse] using leading_bound P.reverse

theorem tailNines_append (P R : List Nat) :
    tailNines (P++R)=
      if tailNines R=R.length then R.length+tailNines P else tailNines R := by
  simp only [tailNines,List.reverse_append,leading_append,List.length_reverse]

theorem tailNines_replicate (n : Nat) : tailNines (List.replicate n 9)=n := by
  simpa only [tailNines,List.reverse_replicate] using leading_replicate n

theorem tailNines_append_nines (P : List Nat) (n : Nat) :
    tailNines (P++List.replicate n 9)=n+tailNines P := by
  rw [tailNines_append,tailNines_replicate,List.length_replicate,if_pos rfl]

theorem tailNines_last_nonnine (P : List Nat) (x n : Nat) (hx : x≠9) :
    tailNines (P++[x]++List.replicate n 9)=n := by
  rw [tailNines_append_nines]
  simp [tailNines,List.reverse_append,leadingNines,hx]

theorem tailNines_prefix_min (P R : List Nat) :
    min R.length (tailNines (P++R))=tailNines R := by
  have hb := tailNines_bound R
  rw [tailNines_append]
  split <;> omega

private theorem leading_decompose (P : List Nat) :
    P=List.replicate (leadingNines P) 9 ∨
      ∃ x R, x≠9 ∧ P=List.replicate (leadingNines P) 9++x::R := by
  induction P with
  | nil => exact Or.inl rfl
  | cons x P ih =>
      by_cases hx : x=9
      · subst x
        rcases ih with hp | ⟨y,R,hy,hp⟩
        · apply Or.inl
          simpa only [leadingNines,if_pos rfl,List.replicate_succ] using
            congrArg (List.cons 9) hp
        · apply Or.inr
          refine ⟨y,R,hy,?_⟩
          simpa only [leadingNines,if_pos rfl,List.replicate_succ,List.cons_append] using
            congrArg (List.cons 9) hp
      · refine Or.inr ⟨x,P,hx,?_⟩
        simp [leadingNines,hx]

theorem tailNines_decompose (P : List Nat) :
    P=List.replicate (tailNines P) 9 ∨
      ∃ A x, x≠9 ∧ P=A++[x]++List.replicate (tailNines P) 9 := by
  rcases leading_decompose P.reverse with hp | ⟨x,R,hx,hp⟩
  · apply Or.inl
    simpa only [List.reverse_reverse,List.reverse_replicate,tailNines] using
      (congrArg List.reverse hp)
  · refine Or.inr ⟨R.reverse,x,hx,?_⟩
    simpa only [List.reverse_reverse,List.reverse_append,List.reverse_cons,
      List.reverse_replicate,List.append_assoc,tailNines] using congrArg List.reverse hp

theorem tailNines_eq_length (P : List Nat) :
    tailNines P=P.length ↔ P=List.replicate P.length 9 := by
  constructor
  · intro h
    rcases tailNines_decompose P with hp | ⟨A,x,hx,hp⟩
    · simpa only [h] using hp
    · have hl := congrArg List.length hp
      simp only [List.length_append,List.length_cons,List.length_nil,
        List.length_replicate] at hl
      omega
  · intro h
    rw [h,tailNines_replicate,List.length_replicate]

#print axioms tailNines_decompose
#print axioms tailNines_prefix_min
end NeutralNineTailBudget
