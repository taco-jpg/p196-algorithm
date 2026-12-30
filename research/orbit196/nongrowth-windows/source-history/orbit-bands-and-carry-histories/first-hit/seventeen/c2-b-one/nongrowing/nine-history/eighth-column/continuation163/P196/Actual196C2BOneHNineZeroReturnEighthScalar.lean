import P196.Actual196C2BOneHNineOuterSeventhScalar

/-!
A further exact consequence of the same eighth-column equations.
The three remaining cases are retained with independent next reverse ports.
This file contains scalar statements only.
-/
namespace Actual196C2BOneHNineZeroReturnEighthScalar

open Actual196C2BOneHNineOuterSeventhScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem zero_return_outer_eighth
    (f A E D S va ve vd e z : Nat)
    (hf : f≤9) (hve : ve<2) (hvd : vd<2)
    (hA : A=f%10+9)
    (hbackA : (A+va)/10=0)
    (hE : E=(A+1)%10+(A+va)%10)
    (hbackE : (E+ve)/10=e)
    (hD : D=E%10+(E+ve)%10)
    (hbackD : (D+vd)/10=z)
    (hS : S=D%10+(D+vd)%10) :
    f=0 ∧ A=9 ∧ va=0 ∧ E=9 ∧ ve=e ∧ 1≤e+z ∧
      ((e=0 ∧ z=1 ∧ D=18 ∧ S=16+vd) ∨
       (e=1 ∧ D=9 ∧ vd=z ∧
         ((z=0 ∧ S=18) ∨ (z=1 ∧ S=9)))) := by
  have hA9 : A=9 := by omega
  have hva : va=0 := by omega
  have hf0 : f=0 := by omega
  subst A
  subst va
  subst f
  simp only [Nat.reduceAdd,Nat.reduceMod] at hE
  subst E
  rcases (show ve=0 ∨ ve=1 by omega) with rfl | rfl <;>
  rcases (show vd=0 ∨ vd=1 by omega) with rfl | rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hbackE hD
    subst e
    subst D
    simp only [Nat.reduceAdd,Nat.reduceDiv] at hbackD
    subst z
    subst S
    decide +kernel

theorem zero_return_inner_eighth
    (h u q p f a b c : Nat)
    (hh : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=9)
    (ha : a<2) (hb : b<2) (hc : c<2)
    (hu : u=(h+1)%10+5)
    (hbackU : (u+a)/10=0)
    (hq : q=u%10+(u+a)%10)
    (hbackQ : (q+b)/10=1)
    (hp : p=(q+1)%10+(q+b)%10)
    (hbackP : (p+c)/10=1)
    (hf : f=p%10+(p+c)%10)
    (hf0 : f=0) :
    h=1 ∧ u=7 ∧ a=0 ∧ q=14 ∧ b=1 ∧ p=10 ∧ c=0 := by
  rcases hh with rfl | rfl | rfl | rfl | rfl <;>
  rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;>
  rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;>
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceMod] at hu
    subst u
    simp only [Nat.reduceAdd,Nat.reduceMod] at hq
    subst q
    simp only [Nat.reduceAdd,Nat.reduceMod] at hp
    subst p
    subst f
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at * <;>
      first | decide +kernel | omega

theorem seventh_two_selects_zero_return
    (c d a b g e z v w : Nat)
    (hz : z<2)
    (hcase : HNineOuterSeventhCases c d a b g e z v w)
    (hw : w=2) :
    c=1 ∧ d=0 ∧ a=0 ∧ b=0 ∧ g=0 ∧ e=0 ∧ z=0 ∧ v=7 := by
  unfold HNineOuterSeventhCases at hcase
  rcases hcase with hc | hc | hc
  · rcases hc.2.2.2 with h | h | h <;> omega
  · omega
  · omega

#print axioms zero_return_outer_eighth
#print axioms zero_return_inner_eighth
#print axioms seventh_two_selects_zero_return

end Actual196C2BOneHNineZeroReturnEighthScalar
