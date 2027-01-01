import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPrefix

/-! Exact interior factors for the actual head10 branch. These are
word identities with the genuine neighboring carries retained. They do
not assert a returning cap or exclude any terminal alternative. -/
namespace UniformCapLeftTailDynamics.PhaseThirtyInterior
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyEightPrefix PhaseThirtyTwoPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def phase30Interior (R : List Nat) (u : Nat) : List Nat :=
  List.zipWith (·+·) (digits R 0++[(u+exitCarry R 0)%10])
    (exitCarry R.reverse (u/10)::(digits R.reverse (u/10)).reverse)

def phase32Interior (Y : List Nat) (c : Nat) : List Nat :=
  List.zipWith (·+·) (digits Y 1++[8-c+exitCarry Y 1])
    ((3+exitCarry Y.reverse c)::(digits Y.reverse c).reverse)

/-- The consumed6 is retained. The terminal coefficient determines the
actual reverse inlet u/10 of the entire interior R. -/
theorem phase30_zero_head_terminal_factor
    (R : List Nat) (u : Nat) (hR : bounded R) (hu : u≤18) :
    phase30Prefix (0::(R++[u]))=
      6::(phase30Interior R u++
        [2+(u+exitCarry R 0)/10+u%10]) := by
  have hN : bounded (R++[u]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hR x hx
    · have he : x=u := List.mem_singleton.mp hx
      simpa only [he] using hu
  have hNr : bounded (R++[u]).reverse := by
    intro x hx
    exact hN x (List.mem_reverse.mp hx)
  have hq : exitCarry (R++[u]).reverse 0≤1 :=
    exit_bound (R++[u]).reverse 0 (by decide) hNr
  have hqm : exitCarry (R++[u]).reverse 0%10=
      exitCarry (R++[u]).reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hqd : exitCarry (R++[u]).reverse 0/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have hlo : digits (0::(R++[u])) 1=1::digits (R++[u]) 0 := rfl
  have helo : exitCarry (0::(R++[u])) 1=exitCarry (R++[u]) 0 := rfl
  have hhi : (digits (0::(R++[u])).reverse 0).reverse=
      exitCarry (R++[u]).reverse 0::(digits (R++[u]).reverse 0).reverse := by
    have hqm' : exitCarry (u::R.reverse) 0%10=
        exitCarry (u::R.reverse) 0 := by
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.singleton_append] using hqm
    simp only [List.reverse_cons,digits_append,digits,Nat.zero_add,
      List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,hqm']
  have hehi : exitCarry (0::(R++[u])).reverse 0=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,Nat.zero_add] using hqd
  have hstrip : phase30Prefix (0::(R++[u]))=
      6::List.zipWith (·+·)
        (digits (R++[u]) 0++[2+exitCarry (R++[u]) 0])
        (exitCarry (R++[u]).reverse 0::(digits (R++[u]).reverse 0).reverse) := by
    simp only [phase30Prefix,hlo,helo,hhi,hehi,Nat.add_zero,
      List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd]
  have hlow : digits (R++[u]) 0=
      digits R 0++[(u+exitCarry R 0)%10] := by
    simp only [digits_append,digits]
  have hcarry : exitCarry (R++[u]) 0=(u+exitCarry R 0)/10 := by
    simp only [exit_append,exitCarry]
  have hhigh : (digits (R++[u]).reverse 0).reverse=
      (digits R.reverse (u/10)).reverse++[u%10] := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,digits,Nat.add_zero,
      List.reverse_cons]
  have hreverse : exitCarry (R++[u]).reverse 0=
      exitCarry R.reverse (u/10) := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry,Nat.add_zero]
  have hlen : (digits R 0++[(u+exitCarry R 0)%10]).length=
      (exitCarry R.reverse (u/10)::(digits R.reverse (u/10)).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [2+(u+exitCarry R 0)/10]) (l₂' := [u%10]) hlen
  rw [hstrip]
  apply congrArg (List.cons 6)
  simpa only [hlow,hcarry,hhigh,hreverse,phase30Interior,
    List.cons_append,List.zipWith_cons_cons,List.zipWith_nil_left] using hj

/-- The same preceding carry c determines both the source terminal
8+9*c and the actual reverse inlet c in the retained interior image. -/
theorem phase32_eight_seventeen_terminal_factor
    (Y : List Nat) (c : Nat) (hY : bounded Y) (hc : c≤1) :
    phase32Prefix (Y++[8+9*c])=phase32Interior Y c++[16] := by
  have he : exitCarry Y 1≤1 := exit_bound Y 1 (by decide) hY
  have hq : (8+9*c+exitCarry Y 1)/10=c := by omega
  have hm : (8+9*c+exitCarry Y 1)%10=8-c+exitCarry Y 1 := by omega
  have hrq : (8+9*c)/10=c := by omega
  have hrm : (8+9*c)%10=8-c := by omega
  have hadd : (8+c)+(8-c)=16 := by omega
  have hlo : digits (Y++[8+9*c]) 1=
      digits Y 1++[8-c+exitCarry Y 1] := by
    simp only [digits_append,digits,hm]
  have helo : exitCarry (Y++[8+9*c]) 1=c := by
    simpa only [exit_append,exitCarry] using hq
  have hhi : (digits (Y++[8+9*c]).reverse 0).reverse=
      (digits Y.reverse c).reverse++[8-c] := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,digits,Nat.add_zero,
      hrq,hrm,List.reverse_cons]
  have hehi : exitCarry (Y++[8+9*c]).reverse 0=exitCarry Y.reverse c := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry,Nat.add_zero,hrq]
  have hlen : (digits Y 1++[8-c+exitCarry Y 1]).length=
      ((3+exitCarry Y.reverse c)::(digits Y.reverse c).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [8+c]) (l₂' := [8-c]) hlen
  unfold phase32Prefix
  rw [hlo,helo,hhi,hehi]
  simpa only [phase32Interior,List.cons_append,
    List.zipWith_cons_cons,List.zipWith_nil_left,hadd] using hj

#print axioms phase30_zero_head_terminal_factor
#print axioms phase32_eight_seventeen_terminal_factor
end UniformCapLeftTailDynamics.PhaseThirtyInterior
