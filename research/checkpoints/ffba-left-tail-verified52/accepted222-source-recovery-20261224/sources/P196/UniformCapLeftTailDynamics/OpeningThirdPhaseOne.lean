import P196.UniformCapLeftTailDynamics.OpeningThirdLists
import P196.UniformCapLeftTailDynamics.ThirdTail

/-! The generic phase-one extraction retains the same actual earlier-prefix carry.

Resource split of the reconstructed d84e3850 source after a compiler process
ended with signal 9 and no diagnostic. Mathematical statements and proof
bodies are unchanged; former private helpers use OpeningThirdInternal so
separate modules can reuse them. This split still requires Lean compilation
and official replay. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

open OpeningThirdInternal

theorem returning_phase1_triple (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (hw : 4≤(Q 0).length)
    (R : List Nat) (q : Nat) (hrow : Q 1=R++[q,12,8]) :
    let k := exitCarry R (tableFrame 1).lowIn
    tail2 (Q 2)=(q+k)%10+(q+1)%10 ∧
    tail1 (Q 2)=4+(q+k)/10 ∧ tail0 (Q 2)=17 := by
  dsimp only
  let k := exitCarry R (tableFrame 1).lowIn
  have hwidth := returning_left_constant_width 0 Q h
  have hw1 : 4≤(Q 1).length := by
    rw [hwidth 1 (by decide)]
    exact hw
  have hw2 : 3≤(Q 2).length := by
    rw [hwidth 2 (by decide)]
    omega
  have hRlen : 1≤R.length := by
    have he := congrArg List.length hrow
    simp only [List.length_append,List.length_cons,List.length_nil] at he
    omega
  have hRne : R≠[] := by intro he; simp [he] at hRlen
  have hRsplit := opening_split_last R hRne
  have htarget := opening_split_three (Q 2) hw2
  have hA := h 1 (by decide)
  change Accept (leftFrame (tableFrame 1) 0 4 8)
    (Q 1++[4,4]) (Q 2++[8,8]) at hA
  rw [hrow,hRsplit,htarget] at hA
  have hA' : Accept (leftFrame (tableFrame 1) 0 4 8)
      (R.dropLast++[R.getLastD 0,q,12,8,4,4])
      (prefix3 (Q 2)++[tail2 (Q 2),tail1 (Q 2),tail0 (Q 2),8,8]) := by
    simpa only [List.append_assoc,List.singleton_append,List.cons_append,
      List.nil_append] using hA
  have hf := table_shape 1 (by decide)
  have hr : ∀ a, a≤1 → (4+a)/10=0 := by
    intro a ha
    omega
  have hthird := accepted_left_third_tail
    (tableFrame 1) false false R.dropLast (prefix3 (Q 2))
    4 0 4 (R.getLastD 0) q 12 8
    (tail2 (Q 2)) (tail1 (Q 2)) (tail0 (Q 2))
    hf (by decide) hr (by decide) (by decide +kernel) (by decide +kernel) hA'
  change tail2 (Q 2)=
    (q+(R.getLastD 0+exitCarry R.dropLast (tableFrame 1).lowIn)/10)%10+
      (q+1)%10 at hthird
  have hcarry : k=
      (R.getLastD 0+exitCarry R.dropLast (tableFrame 1).lowIn)/10 := by
    have he := congrArg (fun A : List Nat =>
      exitCarry A (tableFrame 1).lowIn) hRsplit
    simpa only [k,exit_append,exitCarry] using he
  rw [←hcarry] at hthird
  have hp := returning_left_two_tail 0 Q h (by omega) 1 (by decide)
  change TwoTailStep false false 4
    (tail1 (Q 1)) (tail0 (Q 1)) (tail2 (Q 1))
    (exitCarry (prefix3 (Q 1)) (tableFrame 1).lowIn)
    (tail1 (Q 2)) (tail0 (Q 2)) at hp
  have ht := opening_append_tails R q 12 8
  rw [hrow,ht.1,ht.2.1,ht.2.2.1,ht.2.2.2] at hp
  change TwoTailStep false false 4 12 8 q k
    (tail1 (Q 2)) (tail0 (Q 2)) at hp
  dsimp only [TwoTailStep] at hp
  rcases hp with ⟨_,_,_,hq,hk,_,_,_,hx,hz⟩
  have ha : (q+k)/10≤1 := by omega
  have hb : (12+(q+k)/10)/10=1 := by omega
  have hx' := hx rfl
  change tail0 (Q 2)=(8+(12+(q+k)/10)/10)%10+8 at hx'
  change tail1 (Q 2)=(12+(q+k)/10)%10+2 at hz
  have hxval : tail0 (Q 2)=17 := by omega
  have hzval : tail1 (Q 2)=4+(q+k)/10 := by omega
  exact ⟨hthird,hzval,hxval⟩

#print axioms returning_phase1_triple
end UniformCapLeftTailDynamics
