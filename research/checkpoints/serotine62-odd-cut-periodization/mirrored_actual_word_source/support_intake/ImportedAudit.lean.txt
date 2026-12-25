import P196.Actual196NongrowthAdjacency.OuterElevenSupport
import P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport
import P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn
import P196.Actual196NongrowthAdjacency.OuterElevenConsequence
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false

section OuterElevenSupportAudit
open P196.Actual196NongrowthAdjacency
open P196.Actual196NongrowthAdjacency.OuterElevenSupport

example (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hL : 3 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hQ : Q U L 0 = 11) :
    U 0 = 1 ∧ T U L 0 = 2 ∧ R U L 0 = 5 ∧
    carry U 1 = 0 ∧ carry (T U L) 1 = 0 ∧ carry (R U L) 1 = 0 ∧
    carry U (L - 1) = 0 ∧
    carry (T U L) (L - 1) = 1 ∧
    carry (R U L) (L - 1) = 1 :=
  P196.Actual196NongrowthAdjacency.OuterElevenSupport.outer_chain U L hU hL hcU hcT hcR hQ

example (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hL : 3 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hQ : Q U L 0 = 11) :
    U 1 ≤ 18 ∧ T U L 1 ≤ 18 ∧ R U L 1 ≤ 18 ∧
    carry U (L - 2) ≤ 1 ∧
    carry (T U L) (L - 2) ≤ 1 ∧
    carry (R U L) (L - 2) ≤ 1 ∧
    (U 1 + carry U (L - 2)) / 10 = 0 ∧
    T U L 1 = U 1 % 10 + (U 1 + carry U (L - 2)) % 10 ∧
    (T U L 1 + carry (T U L) (L - 2)) / 10 = 1 ∧
    R U L 1 = T U L 1 % 10 +
      (T U L 1 + carry (T U L) (L - 2)) % 10 ∧
    (R U L 1 + carry (R U L) (L - 2)) / 10 = 1 ∧
    Q U L 1 = R U L 1 % 10 +
      (R U L 1 + carry (R U L) (L - 2)) % 10 :=
  P196.Actual196NongrowthAdjacency.OuterElevenSupport.second_column_data U L hU hL hcU hcT hcR hQ

example (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hL : 3 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hQ : Q U L 0 = 11) :
    U 2 ≤ 18 ∧ T U L 2 ≤ 18 ∧ R U L 2 ≤ 18 ∧
    carry U (L - 3) ≤ 1 ∧
    carry (T U L) (L - 3) ≤ 1 ∧
    carry (R U L) (L - 3) ≤ 1 ∧
    carry U (L - 2) = (U 2 + carry U (L - 3)) / 10 ∧
    T U L 2 = (U 2 + U 1 / 10) % 10 +
      (U 2 + carry U (L - 3)) % 10 ∧
    carry (T U L) (L - 2) =
      (T U L 2 + carry (T U L) (L - 3)) / 10 ∧
    R U L 2 = (T U L 2 + T U L 1 / 10) % 10 +
      (T U L 2 + carry (T U L) (L - 3)) % 10 ∧
    carry (R U L) (L - 2) =
      (R U L 2 + carry (R U L) (L - 3)) / 10 ∧
    Q U L 2 = (R U L 2 + R U L 1 / 10) % 10 +
      (R U L 2 + carry (R U L) (L - 3)) % 10 :=
  P196.Actual196NongrowthAdjacency.OuterElevenSupport.third_column_data U L hU hL hcU hcT hcR hQ

example (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hL : 4 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hQ : Q U L 0 = 11)
    (hUone : U 1 = 9) (hUtwo : U 2 = 7)
    (hUhigh : carry U (L - 3) = 0)
    (hThigh : carry (T U L) (L - 3) = 0) :
    U 3 ≤ 4 :=
  P196.Actual196NongrowthAdjacency.OuterElevenSupport.fourteen_fourth_small U L hU hL hcU hcT hcR hQ hUone hUtwo hUhigh hThigh

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenSupport.outer_chain
#print axioms P196.Actual196NongrowthAdjacency.OuterElevenSupport.second_column_data
#print axioms P196.Actual196NongrowthAdjacency.OuterElevenSupport.third_column_data
#print axioms P196.Actual196NongrowthAdjacency.OuterElevenSupport.fourteen_fourth_small
end OuterElevenSupportAudit

section OuterElevenScalarSupportAudit
open P196.Actual196NongrowthAdjacency
open P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport

example (a b c z h k j : Nat) :
    (a ≤ 18 ∧ b ≤ 18 ∧ c ≤ 18 ∧ h ≤ 1 ∧ k ≤ 1 ∧ j ≤ 1 ∧ (a+h)/10 = 0 ∧ b = a%10 + (a+h)%10 ∧ (b+k)/10 = 1 ∧ c = b%10 + (b+k)%10 ∧ (c+j)/10 = 1 ∧ z = c%10 + (c+j)%10 ∧ z ∈ [0,2,3,4,5,9,11,12,13,14]) ↔ Support a b c z h k j :=
  P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport.scalar_support_iff a b c z h k j

example (a b c z h k j : Nat)
    (hd : (a ≤ 18 ∧ b ≤ 18 ∧ c ≤ 18 ∧ h ≤ 1 ∧ k ≤ 1 ∧ j ≤ 1 ∧ (a+h)/10 = 0 ∧ b = a%10 + (a+h)%10 ∧ (b+k)/10 = 1 ∧ c = b%10 + (b+k)%10 ∧ (c+j)/10 = 1 ∧ z = c%10 + (c+j)%10 ∧ z ∈ [0,2,3,4,5,9,11,12,13,14])) :
    ((z = 0 ∨ z = 2 ∨ z = 3) → a = 7) ∧
    ((z = 4 ∨ z = 5 ∨ z = 11) → a = 8) ∧
    ((z = 12 ∨ z = 13 ∨ z = 14) → a = 9) ∧
    (z = 9 → a = 4 ∨ a = 7 ∨ a = 8) :=
  P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport.first_coefficient_cases a b c z h k j hd

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport.scalar_support_iff
#print axioms P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport.first_coefficient_cases
end OuterElevenScalarSupportAudit

section OuterElevenThirdColumnAudit
open P196.Actual196NongrowthAdjacency
open P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn

example
    (a b c j x y v w hn kn jn : Nat)
    (hd : (x ≤ 18 ∧ y ≤ 18 ∧ v ≤ 18 ∧ hn ≤ 1 ∧ kn ≤ 1 ∧ jn ≤ 1 ∧ 0 = (x+hn)/10 ∧ y = (x+a/10)%10 + (x+hn)%10 ∧ 0 = (y+kn)/10 ∧ v = (y+b/10)%10 + (y+kn)%10 ∧ j = (v+jn)/10 ∧ w = (v+c/10)%10 + (v+jn)%10))
    (ha : 7 ≤ a) (ha9 : a ≤ 9) (hincoming : a ≤ x + 2) : False :=
  P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn.two_zero_high_excludes a b c j x y v w hn kn jn hd ha ha9 hincoming

example
    (x y v w hn kn jn : Nat)
    (hd : (x ≤ 18 ∧ y ≤ 18 ∧ v ≤ 18 ∧ hn ≤ 1 ∧ kn ≤ 1 ∧ jn ≤ 1 ∧ 0 = (x+hn)/10 ∧ y = (x+9/10)%10 + (x+hn)%10 ∧ 1 = (y+kn)/10 ∧ v = (y+18/10)%10 + (y+kn)%10 ∧ 0 = (v+jn)/10 ∧ w = (v+17/10)%10 + (v+jn)%10))
    (hincoming : 9 ≤ x + 2) :
    x = 7 ∧ y = 14 ∧ v = 9 ∧ w = 9 ∧ hn = 0 ∧ kn = 0 ∧ jn = 0 :=
  P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn.fourteen_third_forced x y v w hn kn jn hd hincoming

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn.two_zero_high_excludes
#print axioms P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn.fourteen_third_forced
end OuterElevenThirdColumnAudit

section OuterElevenConsequenceAudit
open P196.Actual196NongrowthAdjacency
open P196.Actual196NongrowthAdjacency.OuterElevenConsequence
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport

example (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U)
    (hL : 3 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hQ : Q U L 0 = 11)
    (hallowed : Q U L 1 ∈ [0,2,3,4,5,9,11,12,13,14])
    (hincoming : U 1 ≤ U 2 + 2) :
    (Q U L 1 ∈ [0,2,3,9,11,14]) ∧
      (Q U L 1 = 14 →
        U 1 = 9 ∧ U 2 = 7 ∧ T U L 2 = 14 ∧ R U L 2 = 9 ∧
        Q U L 2 = 9 ∧ carry U (L - 3) = 0 ∧
        carry (T U L) (L - 3) = 0 ∧
        carry (R U L) (L - 3) = 0) :=
  P196.Actual196NongrowthAdjacency.OuterElevenConsequence.physical_residual U L hU hL hcU hcT hcR hQ hallowed hincoming

example
    (n : Nat) (d e : Nat → Nat) (W L : Nat)
    (hsource : Canonical n d W)
    (htarget : Canonical (step n) e L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum e L) L = 0)
    (hcT : carry (T (columnSum e L) L) L = 0)
    (hcR : carry (R (columnSum e L) L) L = 0)
    (hQ : Q (columnSum e L) L 0 = 11)
    (hallowed : Q (columnSum e L) L 1 ∈ [0,2,3,4,5,9,11,12,13,14]) :
    (Q (columnSum e L) L 1 ∈ [0,2,3,9,11,14]) ∧
      (Q (columnSum e L) L 1 = 14 →
        (columnSum e L) 1 = 9 ∧ (columnSum e L) 2 = 7 ∧ T (columnSum e L) L 2 = 14 ∧ R (columnSum e L) L 2 = 9 ∧
        Q (columnSum e L) L 2 = 9 ∧ carry (columnSum e L) (L - 3) = 0 ∧
        carry (T (columnSum e L) L) (L - 3) = 0 ∧
        carry (R (columnSum e L) L) (L - 3) = 0) :=
  P196.Actual196NongrowthAdjacency.OuterElevenConsequence.canonical_successor_residual n d e W L hsource htarget hL hcU hcT hcR hQ hallowed

example
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (e : Nat → Nat) (L : Nat)
    (htarget : Canonical (orbit n t) e L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum e L) L = 0)
    (hcT : carry (T (columnSum e L) L) L = 0)
    (hcR : carry (R (columnSum e L) L) L = 0)
    (hQ : Q (columnSum e L) L 0 = 11)
    (hallowed : Q (columnSum e L) L 1 ∈ [0,2,3,4,5,9,11,12,13,14]) :
    (Q (columnSum e L) L 1 ∈ [0,2,3,9,11,14]) ∧
      (Q (columnSum e L) L 1 = 14 →
        (columnSum e L) 1 = 9 ∧ (columnSum e L) 2 = 7 ∧ T (columnSum e L) L 2 = 14 ∧ R (columnSum e L) L 2 = 9 ∧
        Q (columnSum e L) L 2 = 9 ∧ carry (columnSum e L) (L - 3) = 0 ∧
        carry (T (columnSum e L) L) (L - 3) = 0 ∧
        carry (R (columnSum e L) L) (L - 3) = 0) :=
  P196.Actual196NongrowthAdjacency.OuterElevenConsequence.numeric_after_one_residual n t hn ht e L htarget hL hcU hcT hcR hQ hallowed

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenConsequence.physical_residual
#print axioms P196.Actual196NongrowthAdjacency.OuterElevenConsequence.canonical_successor_residual
#print axioms P196.Actual196NongrowthAdjacency.OuterElevenConsequence.numeric_after_one_residual
end OuterElevenConsequenceAudit

