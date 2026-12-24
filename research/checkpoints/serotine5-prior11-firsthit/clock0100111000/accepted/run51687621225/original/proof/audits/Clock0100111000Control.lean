import P196.Actual196NongrowthAdjacency.Clock0100111000Control
set_option autoImplicit false

#check (P196.Actual196NongrowthAdjacency.Clock0100111000Control.ordinary_control :
  (∀ t : Nat, t ≤ 10 → Lychrel196.orbit 297209409934 t = (match t with | 0 => 297209409934 | 1 => 737114312726 | 2 => 1364327724463 | 3 => 5008604959094 | 4 => 9918199027099 | 5 => 19825408945298 | 6 => 109080389398189 | 7 => 1090974372479090 | 8 => 2000717107269991 | 9 => 4000344124439993 | 10 => 7999688338869997 | _ => 0)) ∧
  0 < 297209409934 ∧
  (∀ t : Nat, t ≤ 10 → DecimalDigits.Canonical (Lychrel196.orbit 297209409934 t)
    (fun i : Nat => Lychrel196.orbit 297209409934 t / 10 ^ i % 10) (match t with | 0 => 12 | 1 => 12 | 2 => 13 | 3 => 13 | 4 => 13 | 5 => 14 | 6 => 15 | 7 => 16 | 8 => 16 | 9 => 16 | 10 => 16 | _ => 16)) ∧
  (∀ t : Nat, t < 10 → DecimalDigits.carry
    (DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 t / 10 ^ i % 10) (match t with | 0 => 12 | 1 => 12 | 2 => 13 | 3 => 13 | 4 => 13 | 5 => 14 | 6 => 15 | 7 => 16 | 8 => 16 | 9 => 16 | 10 => 16 | _ => 16))
    (match t with | 0 => 12 | 1 => 12 | 2 => 13 | 3 => 13 | 4 => 13 | 5 => 14 | 6 => 15 | 7 => 16 | 8 => 16 | 9 => 16 | 10 => 16 | _ => 16) = (match t with | 1 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | _ => 0)) ∧
  DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 1 / 10 ^ i % 10) 12 0 = 13 ∧
  (DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 1 / 10 ^ i % 10) 12 1 = 5 ∨ DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 1 / 10 ^ i % 10) 12 1 = 14) ∧
  (DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 1 / 10 ^ i % 10) 12 2 = 5 ∨ DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 1 / 10 ^ i % 10) 12 2 = 14) ∧
  (DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 1 / 10 ^ i % 10) 12 3 = 3 ∨ DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 1 / 10 ^ i % 10) 12 3 = 12) ∧
  DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 2 / 10 ^ i % 10) 13 0 = 4 ∧
  DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 2 / 10 ^ i % 10) 13 1 = 9 ∧
  DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 2 / 10 ^ i % 10) 13 2 = 10 ∧
  DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 2 / 10 ^ i % 10) 13 3 = 8 ∧
  DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 3 / 10 ^ i % 10) 13 0 = 9 ∧
  DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 3 / 10 ^ i % 10) 13 1 = 9 ∧
  DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 3 / 10 ^ i % 10) 13 2 = 0 ∧
  DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 3 / 10 ^ i % 10) 13 3 = 17 ∧
  DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 4 / 10 ^ i % 10) 13 0 = 18 ∧
  DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 4 / 10 ^ i % 10) 13 1 = 18 ∧
  DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 4 / 10 ^ i % 10) 13 2 = 1 ∧
  DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 4 / 10 ^ i % 10) 13 3 = 15 ∧
  DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 6 / 10 ^ i % 10) 15 0 = 10 ∧
  DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 6 / 10 ^ i % 10) 15 1 = 8 ∧
  DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 6 / 10 ^ i % 10) 15 2 = 10 ∧
  DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 6 / 10 ^ i % 10) 15 3 = 8 ∧
  DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 5 / 10 ^ i % 10) 14 3 = 7 ∧
  DecimalDigits.carry (DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 3 / 10 ^ i % 10) 13) (13 - 2) = 0 ∧
  DecimalDigits.carry (DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 3 / 10 ^ i % 10) 13) (13 - 3) = 1 ∧
  DecimalDigits.carry (DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 3 / 10 ^ i % 10) 13) (13 - 4) = 1 ∧
  DecimalDigits.carry (DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 4 / 10 ^ i % 10) 13) (13 - 3) = 1 ∧
  DecimalDigits.carry (DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 297209409934 5 / 10 ^ i % 10) 14) (14 - 3) = 0 ∧
  Lychrel196.Palindrome (Lychrel196.orbit 297209409934 10) ∧
  (∀ t : Nat, t < 10 → ¬ Lychrel196.Palindrome (Lychrel196.orbit 297209409934 t)))

#check (P196.Actual196NongrowthAdjacency.Clock0100111000Control.row_one_third_coefficient_eq_fourteen :
  DecimalDigits.columnSum
    (fun i : Nat => Lychrel196.orbit 297209409934 1 / 10 ^ i % 10) 12 2 = 14)

#print axioms P196.Actual196NongrowthAdjacency.Clock0100111000Control.ordinary_control
#print axioms P196.Actual196NongrowthAdjacency.Clock0100111000Control.row_one_third_coefficient_eq_fourteen
