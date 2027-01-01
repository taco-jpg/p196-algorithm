import P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness

/-! SOURCE_ONLY_UNCOMPILED.
Exact raw nongrowing word attachments for the actual14/577 continuation.
Every inverse source identity uses the existing interior_nongrowing_unique.
Finite displayed witnesses are constructor proofs, checked by Lean's kernel.
No actual occurrence or original conjecture resolution is asserted here. -/
namespace P196.Actual196NongrowthAdjacency.FourteenTwoFiveNongrowingRows
open SevenColumn SevenColumnProjection
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def firstFourth (a b c : Nat) : Nat :=
  10*(1-b)+(if c=0 then 2-a else 6)

private theorem witness_fourteen_two_five_four
    (a b c : Nat) (abit : a≤1) (bbit : b≤1) (cbit : c≤1) :
    NoOverflow [14,2+9*a,5+9*b,4+9*c] [7,1+4*a,2+5*b+10*a,firstFourth a b c] 0 0 := by
  rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;>
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;>
    rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
  · refine NoOverflow.cons (a:=7) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=1) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=2) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=12) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _
  · refine NoOverflow.cons (a:=7) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=1) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=2) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=16) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _
  · refine NoOverflow.cons (a:=7) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=1) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=7) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=2) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _
  · refine NoOverflow.cons (a:=7) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=1) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=7) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=6) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _
  · refine NoOverflow.cons (a:=7) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=5) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=12) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=11) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _
  · refine NoOverflow.cons (a:=7) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=5) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=12) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=16) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _
  · refine NoOverflow.cons (a:=7) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=5) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=17) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=1) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _
  · refine NoOverflow.cons (a:=7) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=5) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=17) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=6) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _

theorem fourteen_two_five_four_source
    (a b c : Nat) (abit : a≤1) (bbit : b≤1) (cbit : c≤1)
    (s : List Nat) (history : NoOverflow [14,2+9*a,5+9*b,4+9*c] s 0 0) :
    s=[7,1+4*a,2+5*b+10*a,firstFourth a b c] := by
  exact interior_nongrowing_unique
    [14,2+9*a,5+9*b,4+9*c] s [7,1+4*a,2+5*b+10*a,firstFourth a b c] 0 0
    (by
      intro value member
      rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;>
        rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;>
        rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
      all_goals
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl | rfl | rfl | rfl <;> decide)
    (by decide) (by decide) history
    (witness_fourteen_two_five_four a b c abit bbit cbit)

private theorem witness_seven_one_four
    (a b c : Nat) (abit : a≤1) (bbit : b≤1) (cbit : c≤1) :
    NoOverflow [7,1+4*a,2+5*b+10*a,firstFourth a b c] [3,10+2*a,10+5*a+3*b,15*(1-b)+2*c] 0 0 := by
  rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;>
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;>
    rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
  · refine NoOverflow.cons (a:=3) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=10) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=10) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=15) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _
  · refine NoOverflow.cons (a:=3) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=10) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=10) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=17) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _
  · refine NoOverflow.cons (a:=3) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=10) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=13) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=0) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _
  · refine NoOverflow.cons (a:=3) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=10) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=13) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=2) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _
  · refine NoOverflow.cons (a:=3) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=12) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=15) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=15) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _
  · refine NoOverflow.cons (a:=3) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=12) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=15) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=17) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _
  · refine NoOverflow.cons (a:=3) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=12) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=18) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=0) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _
  · refine NoOverflow.cons (a:=3) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=12) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=18) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=2) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _

theorem seven_one_four_source
    (a b c : Nat) (abit : a≤1) (bbit : b≤1) (cbit : c≤1)
    (s : List Nat) (history : NoOverflow [7,1+4*a,2+5*b+10*a,firstFourth a b c] s 0 0) :
    s=[3,10+2*a,10+5*a+3*b,15*(1-b)+2*c] := by
  exact interior_nongrowing_unique
    [7,1+4*a,2+5*b+10*a,firstFourth a b c] s [3,10+2*a,10+5*a+3*b,15*(1-b)+2*c] 0 0
    (by
      intro value member
      rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;>
        rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;>
        rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
      all_goals
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl | rfl | rfl | rfl <;> decide)
    (by decide) (by decide) history
    (witness_seven_one_four a b c abit bbit cbit)

private theorem witness_fourteen_eleven_five_four_six
    (u v : Nat) (ubit : u≤1) (vbit : v≤1) :
    NoOverflow [14,11,5,4,7+9*u,2+9*v] [7,5,12,11,13+4*u,10*u+5*v] 0 0 := by
  rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;>
    rcases (show v=0 ∨ v=1 by omega) with rfl | rfl
  · refine NoOverflow.cons (a:=7) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=5) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=12) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=11) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=13) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=0) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _
  · refine NoOverflow.cons (a:=7) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=5) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=12) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=11) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=13) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=5) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _
  · refine NoOverflow.cons (a:=7) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=5) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=12) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=11) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=17) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=10) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _
  · refine NoOverflow.cons (a:=7) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=5) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=12) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=11) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=17) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=15) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _

theorem fourteen_eleven_five_four_six_source
    (u v : Nat) (ubit : u≤1) (vbit : v≤1)
    (s : List Nat) (history : NoOverflow [14,11,5,4,7+9*u,2+9*v] s 0 0) :
    s=[7,5,12,11,13+4*u,10*u+5*v] := by
  exact interior_nongrowing_unique
    [14,11,5,4,7+9*u,2+9*v] s [7,5,12,11,13+4*u,10*u+5*v] 0 0
    (by
      intro value member
      rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;>
        rcases (show v=0 ∨ v=1 by omega) with rfl | rfl
      all_goals
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide) (by decide) history
    (witness_fourteen_eleven_five_four_six u v ubit vbit)

private theorem witness_seven_five_twelve_eleven_five
    (u : Nat) (ubit : u≤1) :
    NoOverflow [7,5,12,11,13+4*u] [3,12,15,15,6+2*u] 0 0 := by
  rcases (show u=0 ∨ u=1 by omega) with rfl | rfl
  · refine NoOverflow.cons (a:=3) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=12) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=15) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=15) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=6) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _
  · refine NoOverflow.cons (a:=3) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=12) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=15) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=15) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=8) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _

theorem seven_five_twelve_eleven_five_source
    (u : Nat) (ubit : u≤1)
    (s : List Nat) (history : NoOverflow [7,5,12,11,13+4*u] s 0 0) :
    s=[3,12,15,15,6+2*u] := by
  exact interior_nongrowing_unique
    [7,5,12,11,13+4*u] s [3,12,15,15,6+2*u] 0 0
    (by
      intro value member
      rcases (show u=0 ∨ u=1 by omega) with rfl | rfl
      all_goals
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide) (by decide) history
    (witness_seven_five_twelve_eleven_five u ubit)

private theorem witness_seven_five_twelve_eleven_seventeen_six
    (v : Nat) (vbit : v≤1) :
    NoOverflow [7,5,12,11,17,10+5*v] [3,12,15,15,8,5+2*v] 0 0 := by
  rcases (show v=0 ∨ v=1 by omega) with rfl | rfl
  · refine NoOverflow.cons (a:=3) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=12) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=15) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=15) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=8) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=5) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _
  · refine NoOverflow.cons (a:=3) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=12) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=15) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=15) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=8) (z:=0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (a:=7) (z:=1)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _

theorem seven_five_twelve_eleven_seventeen_six_source
    (v : Nat) (vbit : v≤1)
    (s : List Nat) (history : NoOverflow [7,5,12,11,17,10+5*v] s 0 0) :
    s=[3,12,15,15,8,5+2*v] := by
  exact interior_nongrowing_unique
    [7,5,12,11,17,10+5*v] s [3,12,15,15,8,5+2*v] 0 0
    (by
      intro value member
      rcases (show v=0 ∨ v=1 by omega) with rfl | rfl
      all_goals
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide) (by decide) history
    (witness_seven_five_twelve_eleven_seventeen_six v vbit)

#print axioms fourteen_two_five_four_source
#print axioms seven_one_four_source
#print axioms fourteen_eleven_five_four_six_source
#print axioms seven_five_twelve_eleven_five_source
#print axioms seven_five_twelve_eleven_seventeen_six_source
end P196.Actual196NongrowthAdjacency.FourteenTwoFiveNongrowingRows
