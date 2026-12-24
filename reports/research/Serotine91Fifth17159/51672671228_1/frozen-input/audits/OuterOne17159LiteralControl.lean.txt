import P196.Direct196Nongrowth.OuterOne17159LiteralControl

open Lychrel196 DecimalDigits

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-! Full intended type: decimal digit extraction is expanded explicitly.
All lists, times, widths, carries, first-hit quantifiers and residues are literal. -/
example :
  0 < 9300050082990931 ∧
  (List.range 9).map (orbit 9300050082990931) =
    [9300050082990931,
     10691042883490970,
     18600481707510571,
     36102052425911252,
     61314004850931415,
     112727910690972731,
     250007006710699942,
     500003024311399994,
     999996137731699999] ∧
  (Canonical (orbit 9300050082990931 0) (fun i => (orbit 9300050082990931 0 / 10 ^ i) % 10) 16 ∧
   Canonical (orbit 9300050082990931 1) (fun i => (orbit 9300050082990931 1 / 10 ^ i) % 10) 17 ∧
   Canonical (orbit 9300050082990931 2) (fun i => (orbit 9300050082990931 2 / 10 ^ i) % 10) 17 ∧
   Canonical (orbit 9300050082990931 3) (fun i => (orbit 9300050082990931 3 / 10 ^ i) % 10) 17 ∧
   Canonical (orbit 9300050082990931 4) (fun i => (orbit 9300050082990931 4 / 10 ^ i) % 10) 17 ∧
   Canonical (orbit 9300050082990931 5) (fun i => (orbit 9300050082990931 5 / 10 ^ i) % 10) 18 ∧
   Canonical (orbit 9300050082990931 6) (fun i => (orbit 9300050082990931 6 / 10 ^ i) % 10) 18 ∧
   Canonical (orbit 9300050082990931 7) (fun i => (orbit 9300050082990931 7 / 10 ^ i) % 10) 18 ∧
   Canonical (orbit 9300050082990931 8) (fun i => (orbit 9300050082990931 8 / 10 ^ i) % 10) 18) ∧
  [carry (columnSum (fun i => (orbit 9300050082990931 0 / 10 ^ i) % 10) 16) 16,
   carry (columnSum (fun i => (orbit 9300050082990931 1 / 10 ^ i) % 10) 17) 17,
   carry (columnSum (fun i => (orbit 9300050082990931 2 / 10 ^ i) % 10) 17) 17,
   carry (columnSum (fun i => (orbit 9300050082990931 3 / 10 ^ i) % 10) 17) 17,
   carry (columnSum (fun i => (orbit 9300050082990931 4 / 10 ^ i) % 10) 17) 17,
   carry (columnSum (fun i => (orbit 9300050082990931 5 / 10 ^ i) % 10) 18) 18,
   carry (columnSum (fun i => (orbit 9300050082990931 6 / 10 ^ i) % 10) 18) 18,
   carry (columnSum (fun i => (orbit 9300050082990931 7 / 10 ^ i) % 10) 18) 18] = [1,0,0,0,1,0,0,0] ∧
  (Palindrome (orbit 9300050082990931 8) ∧
    ∀ t : Nat, t < 8 → ¬ Palindrome (orbit 9300050082990931 t)) ∧
  (List.range 16).map
      (fun i => columnSum (fun i => (orbit 9300050082990931 0 / 10 ^ i) % 10) 16 i) =
    [10,6,9,0,9,14,2,8,8,2,14,9,0,9,6,10] ∧
  (List.range 17).map
      (fun i => columnSum (fun i => (orbit 9300050082990931 1 / 10 ^ i) % 10) 17 i) =
    [1,7,15,9,10,4,7,10,16,10,7,4,10,9,15,7,1] ∧
  (List.range 17).map
      (fun i => columnSum (fun i => (orbit 9300050082990931 4 / 10 ^ i) % 10) 17 i) =
    [11,2,7,2,7,9,0,9,16,9,0,9,7,2,7,2,11] ∧
  (∀ t : Nat, t ≤ 8 →
    orbit 9300050082990931 t % 3 ≠ 0 ∧ orbit 9300050082990931 t % 11 = 0) :=
  P196.Direct196Nongrowth.OuterOne17159LiteralControl.literal_control_first_hit_eight

#print axioms P196.Direct196Nongrowth.OuterOne17159LiteralControl.literal_control_first_hit_eight
