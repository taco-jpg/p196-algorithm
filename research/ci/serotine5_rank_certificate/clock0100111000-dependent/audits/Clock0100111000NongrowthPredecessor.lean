import P196.Actual196NongrowthAdjacency.Clock0100111000NongrowthPredecessor
set_option autoImplicit false

#check (P196.Actual196NongrowthAdjacency.Clock0100111000NongrowthPredecessor.nongrowing_predecessor_control :
  0 < 234353352431 ∧
  11 ∣ 234353352431 ∧
  DecimalDigits.Canonical 234353352431 (fun i : Nat => 234353352431 / 10 ^ i % 10) 12 ∧
  DecimalDigits.Canonical 368606705863 (fun i : Nat => 368606705863 / 10 ^ i % 10) 12 ∧
  Lychrel196.step 234353352431 = 368606705863 ∧
  (List.range 12).map (fun i => DecimalDigits.columnSum
    (fun k : Nat => 368606705863 / 10 ^ k % 10) 12 i) = [6,12,16,11,0,13,13,0,11,16,12,6] ∧
  Lychrel196.step 368606705863 = 737114312726 ∧
  (∀ t : Nat, t ≤ 11 → Lychrel196.orbit 234353352431 t = (if t = 0 then 234353352431 else if t = 1 then 368606705863 else (match (t - 1) with | 0 => 297209409934 | 1 => 737114312726 | 2 => 1364327724463 | 3 => 5008604959094 | 4 => 9918199027099 | 5 => 19825408945298 | 6 => 109080389398189 | 7 => 1090974372479090 | 8 => 2000717107269991 | 9 => 4000344124439993 | 10 => 7999688338869997 | _ => 0))) ∧
  (∀ t : Nat, t ≤ 11 → DecimalDigits.Canonical (Lychrel196.orbit 234353352431 t)
    (fun i : Nat => Lychrel196.orbit 234353352431 t / 10 ^ i % 10) (if t = 0 then 12 else (match (t - 1) with | 0 => 12 | 1 => 12 | 2 => 13 | 3 => 13 | 4 => 13 | 5 => 14 | 6 => 15 | 7 => 16 | 8 => 16 | 9 => 16 | 10 => 16 | _ => 16))) ∧
  (∀ t : Nat, t < 11 → DecimalDigits.carry
    (DecimalDigits.columnSum (fun i : Nat => Lychrel196.orbit 234353352431 t / 10 ^ i % 10) (if t = 0 then 12 else (match (t - 1) with | 0 => 12 | 1 => 12 | 2 => 13 | 3 => 13 | 4 => 13 | 5 => 14 | 6 => 15 | 7 => 16 | 8 => 16 | 9 => 16 | 10 => 16 | _ => 16)))
    (if t = 0 then 12 else (match (t - 1) with | 0 => 12 | 1 => 12 | 2 => 13 | 3 => 13 | 4 => 13 | 5 => 14 | 6 => 15 | 7 => 16 | 8 => 16 | 9 => 16 | 10 => 16 | _ => 16)) = (if t = 0 then 0 else (match (t - 1) with | 1 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | _ => 0))) ∧
  (∀ j : Nat, 0 < j → Lychrel196.orbit 234353352431 (j + 1) = Lychrel196.orbit 297209409934 j) ∧
  Lychrel196.Palindrome (Lychrel196.orbit 234353352431 11) ∧
  (∀ t : Nat, t < 11 → ¬ Lychrel196.Palindrome (Lychrel196.orbit 234353352431 t)))

#print axioms P196.Actual196NongrowthAdjacency.Clock0100111000NongrowthPredecessor.nongrowing_predecessor_control
