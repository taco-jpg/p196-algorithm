import P196.Foundations.LychrelDigitSums

/-!
Local finite lemmas and literal-root draft for independent switch erasure.
UNCOMPILED: no Lean 4.19.0 toolchain was available in the authoring session.
The arbitrary-list/actual-integer assembly is the analytic proof in README.md;
this file does not formalize that assembly or claim an all-time invariant.
-/

namespace IndependentSwitchErasure

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def bit (p : Bool) : Nat := if p then 1 else 0

def emit : Nat → List Nat → List Nat
  | _, [] => []
  | p, w :: ws => (w+p)%10 :: emit ((w+p)/10) ws

def carryOut : Nat → List Nat → Nat
  | p, [] => p
  | p, w :: ws => carryOut ((w+p)/10) ws

def wu : List Nat := [5,9,13,14,5]
def wv : List Nat := [5,14,13,9,5]
def q : List Nat := [11,9,7,9,11]

def paired (w : List Nat) (p r : Nat) : List Nat :=
  List.zipWith (fun x y => x+y) (emit p w) ((emit r w.reverse).reverse)

def grownInner (w : List Nat) (p r : Nat) : List Nat :=
  List.zipWith (fun x y => x+y) (emit p w).tail ((emit r w.reverse).reverse)

theorem switch_output (p r : Bool) :
    paired wu (bit p) (bit r) = [11+bit p,9,7,9,11+bit r] ∧
    paired wv (bit p) (bit r) = [11+bit p,9,7,9,11+bit r] := by
  cases p <;> cases r <;> decide +kernel

theorem switch_resets (p : Bool) :
    carryOut (bit p) wu = 0 ∧ carryOut (bit p) wv = 0 ∧
    carryOut (bit p) wu.reverse = 0 ∧ carryOut (bit p) wv.reverse = 0 := by
  cases p <;> decide +kernel

theorem flat_witness (p r : Bool) :
    paired q (bit p) (bit r) = [2+bit p,9,16,9,2+bit r] := by
  cases p <;> cases r <;> decide +kernel

theorem growth_witness (p r : Bool) :
    grownInner q (bit p) (bit r) = [1,17,17,1] := by
  cases p <;> cases r <;> decide +kernel

def E (i j : Fin 4) : Nat :=
  if (i.val = 0 ∨ i.val = 2) ∧ (j.val = 0 ∨ j.val = 1) then 1 else 0

theorem E_idempotent :
    ∀ i j : Fin 4,
      E i 0 * E 0 j + E i 1 * E 1 j + E i 2 * E 2 j + E i 3 * E 3 j = E i j := by
  decide +kernel

open Lychrel196

theorem literal_roots :
    orbit 90549504000090005 2 = 556044544446539555 ∧
    orbit 90594504000009005 2 = 556539544446044555 ∧
    orbit 90549504000090005 3 = 1111980188891980210 ∧
    orbit 90594504000009005 3 = 1111980188891980210 ∧
    orbit 90549504000090005 4 = 1232872177702871321 ∧
    orbit 90594504000009005 4 = 1232872177702871321 ∧
    orbit 90549504000090005 9 = 93651467700776404738 ∧
    orbit 90594504000009005 9 = 93651467700776404738 ∧
    noPalindromeFor 10 90549504000090005 = true ∧
    noPalindromeFor 10 90594504000009005 = true := by
  decide +kernel

#print axioms switch_output
#print axioms switch_resets
#print axioms flat_witness
#print axioms growth_witness
#print axioms E_idempotent
#print axioms literal_roots

end IndependentSwitchErasure
