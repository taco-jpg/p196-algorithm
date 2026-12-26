import P196.Boundaries.UniformCaps.UniformLeftTemporal.Relation
import P196.Boundaries.UniformCaps.UniformCapAccounting.AutomaticWidth

/-! A physical returned left cap supplies a coherent two-tail stream,
including its actual third cells and actual inward prefix carries. -/
namespace N76UniformLeftTemporal
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTailTemporal
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def tail0 (A : List Nat) : Nat := A.getLastD 0
def tail1 (A : List Nat) : Nat := A.dropLast.getLastD 0
def tail2 (A : List Nat) : Nat := A.dropLast.dropLast.getLastD 0
def prefix3 (A : List Nat) : List Nat := A.dropLast.dropLast.dropLast

private theorem split_last (A : List Nat) (h : A≠[]) :
    A=A.dropLast++[A.getLastD 0] := by
  have he := List.dropLast_concat_getLast h
  simpa only [List.getLastD_eq_getLast?,List.getLast?_eq_getLast h,
    Option.getD_some] using he.symm

private theorem split_two (A : List Nat) (hlen : 2≤A.length) :
    A=A.dropLast.dropLast++[tail1 A,tail0 A] := by
  have h0 : A≠[] := by intro h; simp [h] at hlen
  have h1 : A.dropLast≠[] := by
    intro h
    have he := congrArg List.length h
    simp only [List.length_dropLast,List.length_nil] at he
    omega
  calc
    A=A.dropLast++[A.getLastD 0] := split_last A h0
    _=(A.dropLast.dropLast++[A.dropLast.getLastD 0])++[A.getLastD 0] :=
      congrArg (fun B : List Nat => B++[A.getLastD 0]) (split_last A.dropLast h1)
    _=A.dropLast.dropLast++[tail1 A,tail0 A] := by
      simp only [tail0,tail1,List.append_assoc,List.cons_append,List.nil_append]

private theorem split_three (A : List Nat) (hlen : 3≤A.length) :
    A=prefix3 A++[tail2 A,tail1 A,tail0 A] := by
  have h0 : A.dropLast.dropLast≠[] := by
    intro h
    have he := congrArg List.length h
    simp only [List.length_dropLast,List.length_nil] at he
    omega
  calc
    A=A.dropLast.dropLast++[tail1 A,tail0 A] := split_two A (by omega)
    _=(A.dropLast.dropLast.dropLast++[A.dropLast.dropLast.getLastD 0])++
        [tail1 A,tail0 A] :=
      congrArg (fun B : List Nat => B++[tail1 A,tail0 A])
        (split_last A.dropLast.dropLast h0)
    _=prefix3 A++[tail2 A,tail1 A,tail0 A] := by
      simp only [prefix3,tail2,List.append_assoc,List.cons_append,List.nil_append]

private theorem binary_length_flag (n : Nat) (hn : n≤1) :
    n=if decide (n=1) then 1 else 0 := by
  by_cases h : n=1
  · simp [h]
  · have hz : n=0 := by omega
    simp [hz]

private theorem six_member (r t : Nat) :
    N76UniformCapGluing.LeftTail.Six (sixValue r t) := by
  have h : ∀ i : Fin 6,
      N76UniformCapGluing.LeftTail.Six (sixCycle.getD i.val 0) := by
    unfold N76UniformCapGluing.LeftTail.Six
    decide
  exact h ⟨(t+r)%6,Nat.mod_lt _ (by decide)⟩

/-- Every actual phase, including 227-to-0, satisfies the necessary
two-tail relation with coherent physical rows and actual inward carries. -/
theorem returning_left_two_tail (r : Nat) (Q : Nat → List Nat)
    (h : ReturningLeftCap r Q) (hwidth : 3≤(Q 0).length)
    (t : Nat) (ht : t<228) :
    let f := tableFrame (t%76)
    TwoTailStep (decide (f.highLeft0.length=1)) (decide (f.targetLeft.length=1))
      (sixValue r t) (tail1 (Q t)) (tail0 (Q t)) (tail2 (Q t))
      (exitCarry (prefix3 (Q t)) f.lowIn)
      (tail1 (Q ((t+1)%228))) (tail0 (Q ((t+1)%228))) := by
  let s := (t+1)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hw := returning_left_constant_width r Q h
  have hwt : 3≤(Q t).length := by rw [hw t ht]; exact hwidth
  have hws : 3≤(Q s).length := by rw [hw s hs]; exact hwidth
  have hsource := split_three (Q t) hwt
  have htarget := split_two (Q s) (by omega)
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
  apply accepted_two_tail_relation (tableFrame (t%76)) _ _
    (prefix3 (Q t)) (Q s).dropLast.dropLast (sixValue r t)
    (tail2 (Q t)) (tail1 (Q t)) (tail0 (Q t))
    (tail1 (Q s)) (tail0 (Q s)) hframe (six_member r t)
    (binary_length_flag _ hH) (binary_length_flag _ hM)
  simpa only [sixCarry,sixDigit,List.append_assoc,List.cons_append,List.nil_append] using hc

/-- A successful canonical checker supplies the same physical abstraction. -/
theorem checked_left_two_tail (r : Nat) (rows : List (List Nat))
    (h : leftRowsB r rows=true) (hw : 3≤(rowFn rows 0).length)
    (t : Nat) (ht : t<228) :
    let Q := rowFn rows
    let f := tableFrame (t%76)
    TwoTailStep (decide (f.highLeft0.length=1)) (decide (f.targetLeft.length=1))
      (sixValue r t) (tail1 (Q t)) (tail0 (Q t)) (tail2 (Q t))
      (exitCarry (prefix3 (Q t)) f.lowIn)
      (tail1 (Q ((t+1)%228))) (tail0 (Q ((t+1)%228))) := by
  exact returning_left_two_tail r (rowFn rows) (returning_left_of_checked r rows h) hw t ht

#print axioms returning_left_two_tail
#print axioms checked_left_two_tail
end N76UniformLeftTemporal
