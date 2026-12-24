import P196.Actual196NongrowthAdjacency.Incoming1000CoreTwo
import P196.Actual196NongrowthAdjacency.Incoming1000CoreTwoPhase
import P196.Actual196NongrowthAdjacency.Incoming1000CoreThree
import P196.Actual196NongrowthAdjacency.Incoming1000CoreThreePhase

set_option Elab.async false

namespace P196.Actual196NongrowthAdjacency.Incoming1000CoreTwo

set_option autoImplicit false

open DecimalDigits FoldedDecimal Lychrel196
open IncomingNineParity Incoming1000NineBoundary
open Incoming1000CoreThree (reflectState profileState_reflected)

example : ∀ (p x : Nat) (r : ProductState)
    (hp : OneClass p ∨ EightClass p) (hx : x < 19) (he : x%2 = 0)
    (hr : reflectState r = r)
    (hl : edgeB (coreSymbol p x) 5 r = true)
    (hu : edgeB (coreSymbol p x) r 10 = true),
    CoreAlternative p x r := @P196.Actual196NongrowthAdjacency.Incoming1000CoreTwo.core_two_finite

#print axioms P196.Actual196NongrowthAdjacency.Incoming1000CoreTwo.core_two_finite

example : ∀ (q : Nat → Nat) (k : Nat)
    (ha : Admissible (2*k+3) q) (hg : carry q (2*k+3) = 1)
    (hp : OneClass (q k) ∨ EightClass (q k)),
    q (k+1)%2 = 0 ∧
    nextColumns q (2*k+3) (k+1) = coreValue (q k) (q (k+1)) ∧
    nextColumns q (2*k+3) (k+2) = coreValue (q k) (q (k+1)) := @P196.Actual196NongrowthAdjacency.Incoming1000CoreTwo.source_core_values

#print axioms P196.Actual196NongrowthAdjacency.Incoming1000CoreTwo.source_core_values

example : ∀ (q : Nat → Nat) (k : Nat)
    (ha : Admissible (2*k+3) q) (hg : carry q (2*k+3) = 1)
    (h0 : carry (nextColumns q (2*k+3)) (2*k+4) = 0)
    (h1 : carry (nextColumns (nextColumns q (2*k+3)) (2*k+4)) (2*k+4) = 0)
    (hsmall : ∀ i, i < 2*k+4 → nextColumns
      (nextColumns (nextColumns q (2*k+3)) (2*k+4)) (2*k+4) i ≤ 9)
    (hk : 0 < k) (h9 : ∀ j, j < k → nextColumns q (2*k+3) (j+1) = 9),
    k%2 = 1 ∧
      ((q (k+1) = 8 ∧ CorePair (nextColumns q (2*k+3)) k 16) ∨
        (q (k+1) = 16 ∧ CorePair (nextColumns q (2*k+3)) k 15)) := @P196.Actual196NongrowthAdjacency.Incoming1000CoreTwo.incoming1000_core_two

#print axioms P196.Actual196NongrowthAdjacency.Incoming1000CoreTwo.incoming1000_core_two

example : ∀ (n : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical n d (2*k+3))
    (hg : carry (columnSum d (2*k+3)) (2*k+3) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+3)) (2*k+3)) (2*k+4) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+3)) (2*k+3))
      (2*k+4)) (2*k+4) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+3))
      (2*k+3)) (2*k+4)) (2*k+4)) (2*k+4) = 0)
    (hpal : Palindrome (step (step (step (step n)))))
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+3)) (2*k+3) (j+1) = 9),
    k%2 = 1 ∧
      ((columnSum d (2*k+3) (k+1) = 8 ∧
        CorePair (nextColumns (columnSum d (2*k+3)) (2*k+3)) k 16) ∨
       (columnSum d (2*k+3) (k+1) = 16 ∧
        CorePair (nextColumns (columnSum d (2*k+3)) (2*k+3)) k 15)) := @P196.Actual196NongrowthAdjacency.Incoming1000CoreTwo.canonical1000_core_two

#print axioms P196.Actual196NongrowthAdjacency.Incoming1000CoreTwo.canonical1000_core_two

example : ∀ (t : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical (orbit 196 t) d (2*k+3))
    (hg : carry (columnSum d (2*k+3)) (2*k+3) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+3)) (2*k+3)) (2*k+4) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+3)) (2*k+3))
      (2*k+4)) (2*k+4) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+3))
      (2*k+3)) (2*k+4)) (2*k+4)) (2*k+4) = 0)
    (hpal : Palindrome (orbit 196 (t+4)))
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+3)) (2*k+3) (j+1) = 9),
    k%2 = 1 ∧
      ((columnSum d (2*k+3) (k+1) = 8 ∧
        CorePair (nextColumns (columnSum d (2*k+3)) (2*k+3)) k 16) ∨
       (columnSum d (2*k+3) (k+1) = 16 ∧
        CorePair (nextColumns (columnSum d (2*k+3)) (2*k+3)) k 15)) := @P196.Actual196NongrowthAdjacency.Incoming1000CoreTwo.actual1961000_core_two

#print axioms P196.Actual196NongrowthAdjacency.Incoming1000CoreTwo.actual1961000_core_two

end P196.Actual196NongrowthAdjacency.Incoming1000CoreTwo

namespace P196.Actual196NongrowthAdjacency.Incoming1000CoreTwoPhase

set_option autoImplicit false

open DecimalDigits DecimalMass DecimalUnboundedMass FoldedDecimal Lychrel196
open Incoming1000NineBoundary Incoming1000CoreTwo
open Incoming1000CoreThreePhase (value_mod9_wordSum)

example : ∀ (q : Nat → Nat) (k a : Nat)
    (hs : ∀ i, i < 2*k+4 → q i = q (2*k+4-1-i))
    (h0 : q 0 = 1) (hc : q (k+1) = a)
    (h9 : ∀ j, j < k → q (j+1) = 9),
    wordSum q (2*k+4) = 18*k+2*a+2 := @P196.Actual196NongrowthAdjacency.Incoming1000CoreTwoPhase.core_two_wordSum

#print axioms P196.Actual196NongrowthAdjacency.Incoming1000CoreTwoPhase.core_two_wordSum

example : ∀ (n : Nat) (d : Nat → Nat) (k a : Nat)
    (hcan : Canonical n d (2*k+4))
    (h0 : columnSum d (2*k+4) 0 = 1)
    (hc : columnSum d (2*k+4) (k+1) = a)
    (h9 : ∀ j, j < k → columnSum d (2*k+4) (j+1) = 9),
    step n % 9 = (2*a+2)%9 := @P196.Actual196NongrowthAdjacency.Incoming1000CoreTwoPhase.canonical_two_core_step_mod9

#print axioms P196.Actual196NongrowthAdjacency.Incoming1000CoreTwoPhase.canonical_two_core_step_mod9

example : ∀ (t : Nat),
    (orbit 196 (t+2)%9 = 7 → t%6 = 4) ∧
    (orbit 196 (t+2)%9 = 5 → t%6 = 5) := @P196.Actual196NongrowthAdjacency.Incoming1000CoreTwoPhase.orbit196_plus_two_core_phases

#print axioms P196.Actual196NongrowthAdjacency.Incoming1000CoreTwoPhase.orbit196_plus_two_core_phases

example : ∀ (t : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical (orbit 196 t) d (2*k+3))
    (hg : carry (columnSum d (2*k+3)) (2*k+3) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+3)) (2*k+3)) (2*k+4) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+3)) (2*k+3))
      (2*k+4)) (2*k+4) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+3))
      (2*k+3)) (2*k+4)) (2*k+4)) (2*k+4) = 0)
    (hpal : Palindrome (orbit 196 (t+4)))
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+3)) (2*k+3) (j+1) = 9),
    k%2 = 1 ∧
      ((t%6 = 4 ∧ columnSum d (2*k+3) (k+1) = 8 ∧
        CorePair (nextColumns (columnSum d (2*k+3)) (2*k+3)) k 16) ∨
       (t%6 = 5 ∧ columnSum d (2*k+3) (k+1) = 16 ∧
        CorePair (nextColumns (columnSum d (2*k+3)) (2*k+3)) k 15)) := @P196.Actual196NongrowthAdjacency.Incoming1000CoreTwoPhase.actual1961000_core_two_phase

#print axioms P196.Actual196NongrowthAdjacency.Incoming1000CoreTwoPhase.actual1961000_core_two_phase

example : ∀ (t : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical (orbit 196 t) d (2*k+3))
    (hg : carry (columnSum d (2*k+3)) (2*k+3) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+3)) (2*k+3)) (2*k+4) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+3)) (2*k+3))
      (2*k+4)) (2*k+4) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+3))
      (2*k+3)) (2*k+4)) (2*k+4)) (2*k+4) = 0)
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+3)) (2*k+3) (j+1) = 9)
    (hfour : t%6 ≠ 4) (hfive : t%6 ≠ 5),
    ¬ Palindrome (orbit 196 (t+4)) := @P196.Actual196NongrowthAdjacency.Incoming1000CoreTwoPhase.actual1961000_wrong_core_two_phase_excludes_palindrome

#print axioms P196.Actual196NongrowthAdjacency.Incoming1000CoreTwoPhase.actual1961000_wrong_core_two_phase_excludes_palindrome

end P196.Actual196NongrowthAdjacency.Incoming1000CoreTwoPhase

namespace P196.Actual196NongrowthAdjacency.Incoming1000CoreThree

set_option autoImplicit false

open DecimalDigits FoldedDecimal Lychrel196
open P196.Agent9.InverseFibers
open IncomingNineParity Incoming1000NineBoundary Incoming1000NineExclusion

example : ∀ (q : Nat → Nat) (N : Nat)
    (hq : ∀ j, j < N → q j ≤ 18) (hc : carry q N = 0)
    (i : Nat) (hi : i ≤ N),
    profileState q N hq hc (N-i) (by omega) =
      reflectState (profileState q N hq hc i hi) := @P196.Actual196NongrowthAdjacency.Incoming1000CoreThree.profileState_reflected

#print axioms P196.Actual196NongrowthAdjacency.Incoming1000CoreThree.profileState_reflected

example : ∀ (p x : Nat) (r : ProductState)
    (hp : OneClass p ∨ EightClass p) (hx : x < 19)
    (hf : edgeB (flankSymbol p x) 5 r = true)
    (hz : edgeB (centerSymbol p x) r (reflectState r) = true),
    CoreAlternative p x r := @P196.Actual196NongrowthAdjacency.Incoming1000CoreThree.core_three_finite

#print axioms P196.Actual196NongrowthAdjacency.Incoming1000CoreThree.core_three_finite

example : ∀ (q : Nat → Nat) (k : Nat)
    (ha : Admissible (2*k+4) q) (hg : carry q (2*k+4) = 1)
    (hp : OneClass (q k) ∨ EightClass (q k)),
    nextColumns q (2*k+4) (k+1) = flankValue (q k) (q (k+1)) ∧
    nextColumns q (2*k+4) (k+2) = centerValue (q k) (q (k+1)) := @P196.Actual196NongrowthAdjacency.Incoming1000CoreThree.source_core_values

#print axioms P196.Actual196NongrowthAdjacency.Incoming1000CoreThree.source_core_values

example : ∀ (q : Nat → Nat) (k : Nat)
    (ha : Admissible (2*k+4) q) (hg : carry q (2*k+4) = 1)
    (h0 : carry (nextColumns q (2*k+4)) (2*k+5) = 0)
    (h1 : carry (nextColumns (nextColumns q (2*k+4)) (2*k+5)) (2*k+5) = 0)
    (hsmall : ∀ i, i < 2*k+5 → nextColumns
      (nextColumns (nextColumns q (2*k+4)) (2*k+5)) (2*k+5) i ≤ 9)
    (hk : 0 < k) (h9 : ∀ j, j < k → nextColumns q (2*k+4) (j+1) = 9),
    (k%2 = 0 ∧ (q (k+1) = 8 ∨ q (k+1) = 17) ∧
      CoreTriple (nextColumns q (2*k+4)) k 9 16) ∨
    (k%2 = 1 ∧ (q (k+1) = 7 ∨ q (k+1) = 16) ∧
      CoreTriple (nextColumns q (2*k+4)) k 15 14) := @P196.Actual196NongrowthAdjacency.Incoming1000CoreThree.incoming1000_core_three

#print axioms P196.Actual196NongrowthAdjacency.Incoming1000CoreThree.incoming1000_core_three

example : ∀ (n : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical n d (2*k+4))
    (hg : carry (columnSum d (2*k+4)) (2*k+4) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+4)) (2*k+4)) (2*k+5) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+4)) (2*k+4))
      (2*k+5)) (2*k+5) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+4))
      (2*k+4)) (2*k+5)) (2*k+5)) (2*k+5) = 0)
    (hpal : Palindrome (step (step (step (step n)))))
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+4)) (2*k+4) (j+1) = 9),
    (k%2 = 0 ∧ (columnSum d (2*k+4) (k+1) = 8 ∨
      columnSum d (2*k+4) (k+1) = 17) ∧
      CoreTriple (nextColumns (columnSum d (2*k+4)) (2*k+4)) k 9 16) ∨
    (k%2 = 1 ∧ (columnSum d (2*k+4) (k+1) = 7 ∨
      columnSum d (2*k+4) (k+1) = 16) ∧
      CoreTriple (nextColumns (columnSum d (2*k+4)) (2*k+4)) k 15 14) := @P196.Actual196NongrowthAdjacency.Incoming1000CoreThree.canonical1000_core_three

#print axioms P196.Actual196NongrowthAdjacency.Incoming1000CoreThree.canonical1000_core_three

example : ∀ (t : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical (orbit 196 t) d (2*k+4))
    (hg : carry (columnSum d (2*k+4)) (2*k+4) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+4)) (2*k+4)) (2*k+5) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+4)) (2*k+4))
      (2*k+5)) (2*k+5) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+4))
      (2*k+4)) (2*k+5)) (2*k+5)) (2*k+5) = 0)
    (hpal : Palindrome (orbit 196 (t+4)))
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+4)) (2*k+4) (j+1) = 9),
    k%2 = 1 ∧ (columnSum d (2*k+4) (k+1) = 7 ∨
      columnSum d (2*k+4) (k+1) = 16) ∧
      CoreTriple (nextColumns (columnSum d (2*k+4)) (2*k+4)) k 15 14 := @P196.Actual196NongrowthAdjacency.Incoming1000CoreThree.actual1961000_core_three

#print axioms P196.Actual196NongrowthAdjacency.Incoming1000CoreThree.actual1961000_core_three

example : ∀ (t : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical (orbit 196 t) d (2*k+4))
    (hg : carry (columnSum d (2*k+4)) (2*k+4) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+4)) (2*k+4)) (2*k+5) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+4)) (2*k+4))
      (2*k+5)) (2*k+5) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+4))
      (2*k+4)) (2*k+5)) (2*k+5)) (2*k+5) = 0)
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+4)) (2*k+4) (j+1) = 9)
    (hbad : ¬ (k%2 = 1 ∧ (columnSum d (2*k+4) (k+1) = 7 ∨
      columnSum d (2*k+4) (k+1) = 16) ∧
      CoreTriple (nextColumns (columnSum d (2*k+4)) (2*k+4)) k 15 14)),
    ¬ Palindrome (orbit 196 (t+4)) := @P196.Actual196NongrowthAdjacency.Incoming1000CoreThree.actual1961000_bad_core_three_excludes_palindrome

#print axioms P196.Actual196NongrowthAdjacency.Incoming1000CoreThree.actual1961000_bad_core_three_excludes_palindrome

end P196.Actual196NongrowthAdjacency.Incoming1000CoreThree

namespace P196.Actual196NongrowthAdjacency.Incoming1000CoreThreePhase

set_option autoImplicit false

open DecimalDigits DecimalMass DecimalUnboundedMass FoldedDecimal Lychrel196
open Incoming1000NineBoundary Incoming1000CoreThree

example : ∀ (q : Nat → Nat) (L : Nat),
    value q L % 9 = wordSum q L % 9 := @P196.Actual196NongrowthAdjacency.Incoming1000CoreThreePhase.value_mod9_wordSum

#print axioms P196.Actual196NongrowthAdjacency.Incoming1000CoreThreePhase.value_mod9_wordSum

example : ∀ (q : Nat → Nat) (k : Nat)
    (hs : ∀ i, i < 2*k+5 → q i = q (2*k+5-1-i))
    (h0 : q 0 = 1) (hf : q (k+1) = 15) (hz : q (k+2) = 14)
    (h9 : ∀ j, j < k → q (j+1) = 9),
    wordSum q (2*k+5) = 18*k+46 := @P196.Actual196NongrowthAdjacency.Incoming1000CoreThreePhase.core_three_wordSum

#print axioms P196.Actual196NongrowthAdjacency.Incoming1000CoreThreePhase.core_three_wordSum

example : ∀ (n : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical n d (2*k+5))
    (h0 : columnSum d (2*k+5) 0 = 1)
    (hf : columnSum d (2*k+5) (k+1) = 15)
    (hz : columnSum d (2*k+5) (k+2) = 14)
    (h9 : ∀ j, j < k → columnSum d (2*k+5) (j+1) = 9),
    step n % 9 = 1 := @P196.Actual196NongrowthAdjacency.Incoming1000CoreThreePhase.canonical_three_core_step_mod9

#print axioms P196.Actual196NongrowthAdjacency.Incoming1000CoreThreePhase.canonical_three_core_step_mod9

example : ∀ (t : Nat)
    (h : orbit 196 (t+2) % 9 = 1),
    t%6 = 0 := @P196.Actual196NongrowthAdjacency.Incoming1000CoreThreePhase.orbit196_plus_two_mod9_one_forces_phase_zero

#print axioms P196.Actual196NongrowthAdjacency.Incoming1000CoreThreePhase.orbit196_plus_two_mod9_one_forces_phase_zero

example : ∀ (t : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical (orbit 196 t) d (2*k+4))
    (hg : carry (columnSum d (2*k+4)) (2*k+4) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+4)) (2*k+4)) (2*k+5) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+4)) (2*k+4))
      (2*k+5)) (2*k+5) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+4))
      (2*k+4)) (2*k+5)) (2*k+5)) (2*k+5) = 0)
    (hpal : Palindrome (orbit 196 (t+4)))
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+4)) (2*k+4) (j+1) = 9),
    t%6 = 0 := @P196.Actual196NongrowthAdjacency.Incoming1000CoreThreePhase.actual1961000_core_three_phase

#print axioms P196.Actual196NongrowthAdjacency.Incoming1000CoreThreePhase.actual1961000_core_three_phase

example : ∀ (t : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical (orbit 196 t) d (2*k+4))
    (hg : carry (columnSum d (2*k+4)) (2*k+4) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+4)) (2*k+4)) (2*k+5) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+4)) (2*k+4))
      (2*k+5)) (2*k+5) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+4))
      (2*k+4)) (2*k+5)) (2*k+5)) (2*k+5) = 0)
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+4)) (2*k+4) (j+1) = 9)
    (hphase : t%6 ≠ 0),
    ¬ Palindrome (orbit 196 (t+4)) := @P196.Actual196NongrowthAdjacency.Incoming1000CoreThreePhase.actual1961000_wrong_core_three_phase_excludes_palindrome

#print axioms P196.Actual196NongrowthAdjacency.Incoming1000CoreThreePhase.actual1961000_wrong_core_three_phase_excludes_palindrome

end P196.Actual196NongrowthAdjacency.Incoming1000CoreThreePhase
