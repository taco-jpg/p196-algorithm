import P196.Boundaries.Seam152.CarrySeparation.NeutralRunInverse

/-! Exact switch balance for the original decimal carry scan.
The coefficient list has arbitrary length. The reflected inlet in the
symmetric-word endpoint is the actual exit through the same left half
and center word. No temporal frame, returning cap or orbit bound is assumed.
SOURCE_ONLY_NOT_COMPILED. -/
namespace N152CarrySeparation.CarrySwitchBalance
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def changeBit (a b : Nat) : Nat := if a=b then 0 else 1

def carrySwitches : List Nat → Nat → Nat
  | [], _ => 0
  | x::A, c => changeBit c ((x+c)/10)+carrySwitches A ((x+c)/10)

private theorem changeBit_symm (a b : Nat) :
    changeBit a b=changeBit b a := by
  by_cases h : a=b
  · rw [h]
  · have h' : b≠a := fun e => h e.symm
    simp only [changeBit,if_neg h,if_neg h']

private theorem changeBit_le_one (a b : Nat) : changeBit a b≤1 := by
  unfold changeBit
  split <;> omega

private theorem single_cell_balance (x c h : Nat)
    (hx : x≤18) (hc : c≤1) (hh : h≤1) :
    changeBit c ((x+c)/10)+changeBit h ((x+c)/10)=
      changeBit h ((x+h)/10)+changeBit ((x+h)/10) c := by
  by_cases hLow : x≤8
  · have hxc : (x+c)/10=0 := by omega
    have hxh : (x+h)/10=0 := by omega
    rw [hxc,hxh,changeBit_symm c 0]
    omega
  · by_cases hNine : x=9
    · subst x
      have hxc : (9+c)/10=c := by omega
      have hxh : (9+h)/10=h := by omega
      rw [hxc,hxh]
      simp only [changeBit,if_pos rfl,Nat.zero_add]
    · have hxc : (x+c)/10=1 := by omega
      have hxh : (x+h)/10=1 := by omega
      rw [hxc,hxh,changeBit_symm c 1]
      omega

private theorem carrySwitches_append (A B : List Nat) (c : Nat) :
    carrySwitches (A++B) c=
      carrySwitches A c+carrySwitches B (exitCarry A c) := by
  induction A generalizing c with
  | nil => simp only [List.nil_append,carrySwitches,exitCarry,Nat.zero_add]
  | cons x A ih =>
      simp only [List.cons_append,carrySwitches,exitCarry,ih,Nat.add_assoc]

theorem reverse_switch_balance (A : List Nat) (c h : Nat)
    (hA : ∀ x∈A,x≤18) (hc : c≤1) (hh : h≤1) :
    carrySwitches A c+changeBit (exitCarry A c) h=
      carrySwitches A.reverse h+changeBit (exitCarry A.reverse h) c := by
  induction A generalizing c h with
  | nil =>
      simp only [List.reverse_nil,carrySwitches,exitCarry,Nat.zero_add]
      exact changeBit_symm c h
  | cons x A ih =>
      have hx : x≤18 := hA x (by simp)
      have hTail : ∀ y∈A,y≤18 := fun y hy =>
        hA y (List.mem_cons_of_mem x hy)
      have hcNext : (x+c)/10≤1 := by omega
      have hBack : exitCarry A.reverse h≤1 :=
        exit_bound A.reverse h hh
          (fun y hy => hTail y (List.mem_reverse.mp hy))
      have hInd := ih ((x+c)/10) h hTail hcNext hh
      have hCell := single_cell_balance x c (exitCarry A.reverse h) hx hc hBack
      rw [List.reverse_cons,carrySwitches_append,exit_append]
      simp only [carrySwitches,exitCarry,Nat.add_zero]
      omega

theorem reverse_switch_bound (A : List Nat) (c h : Nat)
    (hA : ∀ x∈A,x≤18) (hc : c≤1) (hh : h≤1) :
    carrySwitches A.reverse h≤carrySwitches A c+1 := by
  have hBalance := reverse_switch_balance A c h hA hc hh
  have hEnd := changeBit_le_one (exitCarry A c) h
  omega

theorem symmetric_word_switch_budget (A center : List Nat) (B : Nat)
    (hA : ∀ x∈A,x≤18) (hCenter : ∀ x∈center,x≤18)
    (hLow : carrySwitches A 0≤B) :
    let h := exitCarry (A++center) 0
    exitCarry (A++center++A.reverse) 0=exitCarry A.reverse h ∧
    carrySwitches A 0+changeBit (exitCarry A 0) h=
      carrySwitches A.reverse h+changeBit (exitCarry A.reverse h) 0 ∧
    carrySwitches A.reverse h≤B+1 ∧
    carrySwitches A 0+carrySwitches A.reverse h≤2*B+1 := by
  have hWhole : ∀ x∈A++center,x≤18 := by
    intro x hx
    rcases List.mem_append.mp hx with hLeft|hMiddle
    · exact hA x hLeft
    · exact hCenter x hMiddle
  have hh : exitCarry (A++center) 0≤1 :=
    exit_bound (A++center) 0 (by decide) hWhole
  have hBalance := reverse_switch_balance A 0 (exitCarry (A++center) 0)
    hA (by decide) hh
  have hBound := reverse_switch_bound A 0 (exitCarry (A++center) 0)
    hA (by decide) hh
  refine ⟨?_,hBalance,?_,?_⟩
  · simp only [exit_append]
  · omega
  · omega

end N152CarrySeparation.CarrySwitchBalance

#print axioms N152CarrySeparation.CarrySwitchBalance.reverse_switch_balance
#print axioms N152CarrySeparation.CarrySwitchBalance.reverse_switch_bound
#print axioms N152CarrySeparation.CarrySwitchBalance.symmetric_word_switch_budget
