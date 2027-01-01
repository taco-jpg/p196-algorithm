import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.FourthTail
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.OpeningThirdLists
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.Pins

/-! Actual retained fourth/fifth coefficients for the sixth-root analysis.
The generic physical extraction is reused at every original phase,
including227-to0. No independently chosen inward coefficients occur. -/
namespace UniformCapLeftTailDynamics.OpeningSixthInternal
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples UniformCapLeftTailDynamics.OpeningThirdInternal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def tail3 (A : List Nat) : Nat := (prefix3 A).getLastD 0
def prefix4 (A : List Nat) : List Nat := (prefix3 A).dropLast
def tail4 (A : List Nat) : Nat := (prefix4 A).getLastD 0
def prefix5 (A : List Nat) : List Nat := (prefix4 A).dropLast

theorem prefix3_ne_nil (A : List Nat) (h : 4≤A.length) : prefix3 A≠[] := by
  intro he
  have hh := congrArg List.length he
  simp only [prefix3,List.length_dropLast,List.length_nil] at hh
  omega

theorem prefix4_ne_nil (A : List Nat) (h : 5≤A.length) : prefix4 A≠[] := by
  intro he
  have hh := congrArg List.length he
  simp only [prefix4,prefix3,List.length_dropLast,List.length_nil] at hh
  omega

theorem split_four (A : List Nat) (h : 4≤A.length) :
    A=prefix4 A++[tail3 A,tail2 A,tail1 A,tail0 A] := by
  have hs := opening_split_last (prefix3 A) (prefix3_ne_nil A h)
  calc
    A=prefix3 A++[tail2 A,tail1 A,tail0 A] := opening_split_three A (by omega)
    _=((prefix3 A).dropLast++[(prefix3 A).getLastD 0])++
        [tail2 A,tail1 A,tail0 A] :=
      congrArg (fun B : List Nat => B++[tail2 A,tail1 A,tail0 A]) hs
    _=prefix4 A++[tail3 A,tail2 A,tail1 A,tail0 A] := by
      simp only [prefix4,tail3,List.append_assoc,List.cons_append,List.nil_append]

theorem split_five (A : List Nat) (h : 5≤A.length) :
    A=prefix5 A++[tail4 A,tail3 A,tail2 A,tail1 A,tail0 A] := by
  have hs := opening_split_last (prefix4 A) (prefix4_ne_nil A h)
  calc
    A=prefix4 A++[tail3 A,tail2 A,tail1 A,tail0 A] := split_four A (by omega)
    _=((prefix4 A).dropLast++[(prefix4 A).getLastD 0])++
        [tail3 A,tail2 A,tail1 A,tail0 A] :=
      congrArg (fun B : List Nat => B++[tail3 A,tail2 A,tail1 A,tail0 A]) hs
    _=prefix5 A++[tail4 A,tail3 A,tail2 A,tail1 A,tail0 A] := by
      simp only [prefix5,tail4,List.append_assoc,List.cons_append,List.nil_append]

theorem prefix3_exit (A : List Nat) (h : 4≤A.length) (l : Nat) :
    exitCarry (prefix3 A) l=(tail3 A+exitCarry (prefix4 A) l)/10 := by
  have hs := opening_split_last (prefix3 A) (prefix3_ne_nil A h)
  have he := congrArg (fun B : List Nat => exitCarry B l) hs
  simpa only [tail3,prefix4,exit_append,exitCarry] using he

theorem prefix4_exit (A : List Nat) (h : 5≤A.length) (l : Nat) :
    exitCarry (prefix4 A) l=(tail4 A+exitCarry (prefix5 A) l)/10 := by
  have hs := opening_split_last (prefix4 A) (prefix4_ne_nil A h)
  have he := congrArg (fun B : List Nat => exitCarry B l) hs
  simpa only [tail4,prefix5,exit_append,exitCarry] using he

private theorem flag_eq (n : Nat) (hn : n≤1) :
    n=if decide (n=1) then 1 else 0 := by
  by_cases h : n=1
  · simp [h]
  · have hz : n=0 := by omega
    simp [hz]

/-- Every retained cell is read from the actual source or target row,
and every inlet is its actual preceding-prefix normalization exit. -/
theorem returning_four_tail (r : Nat) (Q : Nat → List Nat)
    (h : ReturningLeftCap r Q) (hwidth : 5≤(Q 0).length)
    (t : Nat) (ht : t<228) :
    let f := tableFrame (t%76)
    FourTailStep (decide (f.highLeft0.length=1)) (decide (f.targetLeft.length=1))
      (sixValue r t) (tail4 (Q t)) (tail3 (Q t))
      (tail2 (Q t)) (tail1 (Q t)) (tail0 (Q t))
      (exitCarry (prefix5 (Q t)) f.lowIn)
      (tail3 (Q ((t+1)%228))) (tail2 (Q ((t+1)%228)))
      (tail1 (Q ((t+1)%228))) (tail0 (Q ((t+1)%228))) := by
  let s := (t+1)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hw := returning_left_constant_width r Q h
  have hwt : 5≤(Q t).length := by rw [hw t ht]; exact hwidth
  have hws : 4≤(Q s).length := by rw [hw s hs]; omega
  have hsource := split_five (Q t) hwt
  have htarget := split_four (Q s) hws
  have hc := h t ht
  simp only [leftCapStep,value_eq,carry_eq,digit_eq,Nat.mod_eq_of_lt ht] at hc
  have hn : sixValue r (t+1)=sixDigit r t+sixDigit r t := by
    have he := six_next228 r t
    rw [sixValue_mod228] at he
    exact he
  rw [hn] at hc
  change Accept (leftFrame (tableFrame (t%76)) (sixCarry r t) (sixDigit r t)
    (sixDigit r t+sixDigit r t))
    (Q t++[sixValue r t,sixValue r t])
    (Q s++[sixDigit r t+sixDigit r t,sixDigit r t+sixDigit r t]) at hc
  rw [hsource,htarget] at hc
  have hframe := table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hH : (tableFrame (t%76)).highLeft0.length≤1 := by
    have he := hframe.highSum
    omega
  have hM : (tableFrame (t%76)).targetLeft.length≤1 := by
    have he := hframe.targetSum
    omega
  have hSix : N76UniformCapGluing.LeftTail.Six (sixValue r t) := by
    simpa only [value_eq] using UniformCapLeftTailDynamics.uniform_six t r
  apply accepted_four_tail_relation (tableFrame (t%76)) _ _
    (prefix5 (Q t)) (prefix4 (Q s)) (sixValue r t)
    (tail4 (Q t)) (tail3 (Q t)) (tail2 (Q t)) (tail1 (Q t)) (tail0 (Q t))
    (tail3 (Q s)) (tail2 (Q s)) (tail1 (Q s)) (tail0 (Q s))
    hframe hSix (flag_eq _ hH) (flag_eq _ hM)
  simpa only [sixCarry,sixDigit,List.append_assoc,List.cons_append,List.nil_append] using hc

/-- The retained-three projection uses the actual prefix4 exit of the
same word, rather than a separately chosen fourth-cell inlet. -/
theorem returning_three_tail (r : Nat) (Q : Nat → List Nat)
    (h : ReturningLeftCap r Q) (hwidth : 5≤(Q 0).length)
    (t : Nat) (ht : t<228) :
    let f := tableFrame (t%76)
    ThreeTailStep (decide (f.highLeft0.length=1)) (decide (f.targetLeft.length=1))
      (sixValue r t) (tail3 (Q t)) (tail2 (Q t)) (tail1 (Q t)) (tail0 (Q t))
      (exitCarry (prefix4 (Q t)) f.lowIn)
      (tail2 (Q ((t+1)%228))) (tail1 (Q ((t+1)%228))) (tail0 (Q ((t+1)%228))) := by
  have hf := returning_four_tail r Q h hwidth t ht
  dsimp only at hf ⊢
  have hthree := hf.2.2.2.1
  have hwt : 5≤(Q t).length := by
    rw [returning_left_constant_width r Q h t ht]
    exact hwidth
  rw [←prefix4_exit (Q t) hwt (tableFrame (t%76)).lowIn] at hthree
  exact hthree

#print axioms returning_four_tail
#print axioms returning_three_tail
end UniformCapLeftTailDynamics.OpeningSixthInternal
