import Std

/-!
Standalone Lean 4.19 draft of the exact local arithmetic used in README.md.
NOT kernel-checked in the authoring environment. No sorry, admit, native_decide,
or assumed existence statement. The full CRT placement and physical lift remain
paper arguments plus an independently executed checker.
-/

namespace CRTComplementaryPacketRelay

def norm : List Nat → Nat → List Nat
  | [], c => [c]
  | x :: xs, c => (x+c)%10 :: norm xs ((x+c)/10)

def grow (q : List Nat) : List Nat :=
  List.zipWith (· + ·) (norm q 0) (norm q.reverse 0).reverse

def flat (q : List Nat) : List Nat :=
  List.zipWith (· + ·) (0 :: norm q 0) ((norm q.reverse 0).reverse ++ [0])

/-- One constant run synchronizes in one column (or transmits a nine carry). -/
theorem carry_idempotent (x c : Nat) (hx : x ≤ 18) (hc : c ≤ 1) :
    (x+(x+c)/10)/10 = (x+c)/10 := by omega

theorem norm_repeat_stable (x c n : Nat) (h : (x+c)/10 = c) :
    norm (List.replicate n x) c =
      List.replicate n ((x+c)%10) ++ [c] := by
  induction n with
  | zero => simp [norm]
  | succ n ih => simp [List.replicate_succ, norm, h, ih]

theorem norm_repeat_after_first (x c n : Nat) (hx : x ≤ 18) (hc : c ≤ 1) :
    norm (List.replicate (n+1) x) c =
      ((x+c)%10) ::
        (List.replicate n ((x+(x+c)/10)%10) ++ [(x+c)/10]) := by
  have hs := carry_idempotent x c hx hc
  simp only [List.replicate_succ, norm]
  rw [norm_repeat_stable x ((x+c)/10) n hs]

/-- Matching physical carry bits yield the exact shifted growth convolution. -/
theorem growth_column (x y a b : Int) :
    (x+b-10*a)+(y+a-10*b) = (x-9*a)+(y-9*b) := by omega

/-- Complementary packets at one aligned residue cancel nine units of debt. -/
theorem complement_column (x y a b : Int)
    (hxy : x+y=18) (hab : a+b=1) :
    (x-9*a)+(y-9*b)=9 := by omega

/-- Exact flat folded-column carry correction. -/
theorem flat_column (x a b c d : Int) :
    (x+a-10*b)+(x+c-10*d) = 2*x+a+c-10*(b+d) := by omega

/-- Ordinary cyclic-debt target with a reflected seam. -/
theorem reflected_debt (e p n : Int) :
    (9+10*e-p)+(9+10*e-n)=18+20*e-p-n := by omega

/-- Two seam columns at the second physical growth. -/
theorem second_growth_seam :
    (8+10 : Nat)=18 ∧ (10+8 : Nat)=18 := by decide

/-- Three seam columns at the third physical growth. -/
theorem third_growth_seam :
    (17+1 : Nat)=18 ∧ (9+9 : Nat)=18 ∧ (1+17 : Nat)=18 := by decide

theorem flat_seam :
    (15+2 : Nat)=17 ∧ (19+19 : Nat)=38 ∧ (2+15 : Nat)=17 ∧
    (12+5 : Nat)=17 ∧ (5+12 : Nat)=17 := by decide

/-- Necessary arithmetic of the three strict rank changes. -/
theorem rank_changes (m b : Nat) (hb : 2 ≤ b) :
    2*(m+b) < 2*(m+2*b) ∧
    2*(m+2*b) < 2*(m+2*b)+5 ∧
    2*(m+2*b)+5 < 2*(m+2*b)+10 := by omega

def ordinary (b : Nat) : List Nat × List Nat :=
  (List.replicate b 4, List.replicate b 5)

def special (m : Nat) : List Nat × List Nat :=
  (18 :: List.replicate (m-1) 13, 0 :: List.replicate (m-1) 5)

def stage : Nat → List Nat → List Nat
  | 0, q => q
  | k+1, q =>
      if k < 3 then grow (stage k q) else flat (stage k q)

def profile (k : Nat) (p : List Nat × List Nat) : List Nat :=
  List.zipWith (· + ·) (stage k p.1) (stage k p.2)

-- Executable local profile controls, not the arbitrary-parameter lift theorem.
#eval (List.range 6).map (fun k => profile k (ordinary 2))
#eval (List.range 6).map (fun k => profile k (special 3))

#print axioms carry_idempotent
#print axioms norm_repeat_after_first
#print axioms growth_column
#print axioms reflected_debt
#print axioms rank_changes

end CRTComplementaryPacketRelay
