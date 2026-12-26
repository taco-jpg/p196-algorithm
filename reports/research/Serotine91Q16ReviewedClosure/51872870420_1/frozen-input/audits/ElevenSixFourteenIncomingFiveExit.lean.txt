import P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveExit
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
example
    (f a e u : Nat → Nat) (F A E : Nat)
    (hf : Admissible F f) (ha : Admissible A a) (he : Admissible E e)
    (hF : 6 ≤ F) (hAF : A = F+1) (hEA : E = A+1)
    (hfg : carry f F = 1) (hag : carry a A = 1) (heg : carry e E = 1)
    (hfa : ∀ i, i < A → a i = nextColumns f F i)
    (hae : ∀ i, i < E → e i = nextColumns a A i)
    (heu : ∀ i, i < E+1 → u i = nextColumns e E i)
    (hf4 : f 4 = 8 ∨ f 4 = 17) (hfdiff : f 2 ≠ f 3)
    (ha4 : a 4 = 13) (he4 : e 4 = 4) (hu5 : u 5 = 14)
    (hf0 : f 0 = 18) (hu6 : u 6 = 9)
    (hu7 : u 7 = 9)
    (hu8 : u 8 = 9)
    (hu9 : u 9 = 9) :
    (
    ((((6 < F ∧ (f 4 = 8 ∨ f 4 = 17) ∧ a 5 = 14 ∧
    (f 5 = 6 ∨ f 5 = 15) ∧ a 6 ≤ 16 ∧ e 5 = 9 ∧
    9 ≤ e 6 ∧ e 6 ≤ 13 ∧ u 6 = e 6 % 10 ∧
    (u 6 ≤ 3 ∨ u 6 = 9) ∧
    carry a 6 = 1 ∧ carry a (A-5) = 1 ∧
    carry e 6 = 0 ∧ carry e (E-5) = 1 ∧ carry e (E-6) = 1) ∧
    7 < F ∧ e 6 = 9 ∧ a 6 = 13 ∧
    (f 6 = 7 ∨ f 6 = 16) ∧
    carry e 7 = 0 ∧ carry e (E-7) = 1 ∧
    carry a 7 = 1 ∧ carry a (A-6) = 1 ∧
    6 ≤ a 7 ∧ a 7 ≤ 17 ∧
    9 ≤ e 7 ∧ e 7 ≤ 12 ∧
    u 7 = e 7 % 10 ∧ (u 7 ≤ 2 ∨ u 7 = 9)) ∧
    8 < F ∧ e 7 = 9 ∧ a 7 = 14 ∧
    (f 7 = 7 ∨ f 7 = 16) ∧
    carry e 8 = 0 ∧ carry e (E-8) = 1 ∧
    carry a 8 = 1 ∧ carry a (A-7) = 1 ∧
    6 ≤ a 8 ∧ a 8 ≤ 17 ∧
    9 ≤ e 8 ∧ e 8 ≤ 13 ∧
    u 8 = e 8 % 10 ∧ (u 8 ≤ 3 ∨ u 8 = 9)) ∧
    9 < F ∧ e 8 = 9 ∧ a 8 = 13 ∧
    (f 8 = 6 ∨ f 8 = 15) ∧
    carry e 9 = 0 ∧ carry e (E-9) = 1 ∧
    carry a 9 = 1 ∧ carry a (A-8) = 1 ∧
    5 ≤ a 9 ∧ a 9 ≤ 16 ∧
    9 ≤ e 9 ∧ e 9 ≤ 12 ∧
    u 9 = e 9 % 10 ∧ (u 9 ≤ 2 ∨ u 9 = 9)) ∧
    10 < F ∧ e 9 = 9 ∧
    carry e 10 = 0 ∧ carry e (E-10) = 1 ∧
    ((a 9 = 14 ∧
      ((f 9 = 8 ∧ carry f 10 = 0 ∧ carry f (F-9) = 0) ∨
       (f 9 = 17 ∧ carry f 10 = 1 ∧ carry f (F-9) = 1)) ∧
      carry a 10 = 1 ∧ carry a (A-9) = 1) ∨
     (a 9 = 5 ∧ f 8 = 15 ∧ f 9 = 9 ∧
      carry f 9 = 1 ∧ carry f 10 = 1 ∧
      carry f (F-9) = 0 ∧ carry f (F-10) = 0 ∧
      carry a 10 = 0 ∧ carry a (A-9) = 0)) ∧
    9 ≤ e 10 ∧ e 10 ≤ 15 ∧
    u 10 = e 10 % 10 ∧ (u 10 ≤ 5 ∨ u 10 = 9)
    ) ∧ (u 10 = 5 →
    11 < F ∧ a 9 = 5 ∧ f 8 = 15 ∧ f 9 = 9 ∧ f 10 = 9 ∧
    a 10 = 9 ∧ e 10 = 15 ∧
    carry f 10 = 1 ∧ carry f 11 = 1 ∧
    carry f (F-10) = 0 ∧ carry f (F-11) = 0 ∧
    carry a 10 = 0 ∧ carry a 11 = 0 ∧
    carry a (A-10) = 1 ∧ carry a (A-11) = 1 ∧
    carry e 10 = 0 ∧ carry e 11 = 1 ∧
    e 11 = f 11 ∧ f 11 ≤ 9 ∧
    a 11 = (f 11+1) % 10+9 ∧
    u 11 = (e 11+1) % 10+5+carry e (E-11) ∧
    5 ≤ u 11 ∧ u 11 ≤ 14 ∧
    (9 ≤ u 11 → e 11 ≤ 8 ∧ f 11 ≤ 8 ∧
      carry e (E-11) = 0 ∧ u 11 = e 11+6 ∧ 3 ≤ e 11)
    ) :=
  P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveExit.physical_three_growths_five_exit f a e u F A E hf ha he hF hAF hEA hfg hag heg hfa hae heu hf4 hfdiff ha4 he4 hu5 hf0 hu6 hu7 hu8 hu9

example
    (t : Nat) (f a e d : Nat → Nat) (F A E L : Nat)
    (hf : Canonical (orbit 196 (t-3)) f F)
    (ha : Canonical (orbit 196 (t-2)) a A)
    (he : Canonical (orbit 196 (t-1)) e E)
    (hd : Canonical (orbit 196 t) d L)
    (hL : 6 ≤ L)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5] = [1,7,15,11,6,14])
    (hu6 : columnSum d L 6 = 9)
    (hu7 : columnSum d L 7 = 9)
    (hu8 : columnSum d L 8 = 9)
    (hu9 : columnSum d L 9 = 9) :
    (
    ((((L = F+3 ∧ 6 < F ∧
    (columnSum f F 4 = 8 ∨ columnSum f F 4 = 17) ∧
    columnSum a A 5 = 14 ∧
    (columnSum f F 5 = 6 ∨ columnSum f F 5 = 15) ∧
    columnSum a A 6 ≤ 16 ∧ columnSum e E 5 = 9 ∧
    9 ≤ columnSum e E 6 ∧ columnSum e E 6 ≤ 13 ∧
    columnSum d L 6 = columnSum e E 6 % 10 ∧
    (columnSum d L 6 ≤ 3 ∨ columnSum d L 6 = 9) ∧
    carry (columnSum a A) 6 = 1 ∧ carry (columnSum a A) (A-5) = 1 ∧
    carry (columnSum e E) 6 = 0 ∧ carry (columnSum e E) (E-5) = 1 ∧
    carry (columnSum e E) (E-6) = 1) ∧
    7 < F ∧ (columnSum e E) 6 = 9 ∧ (columnSum a A) 6 = 13 ∧
    ((columnSum f F) 6 = 7 ∨ (columnSum f F) 6 = 16) ∧
    carry (columnSum e E) 7 = 0 ∧ carry (columnSum e E) (E-7) = 1 ∧
    carry (columnSum a A) 7 = 1 ∧ carry (columnSum a A) (A-6) = 1 ∧
    6 ≤ (columnSum a A) 7 ∧ (columnSum a A) 7 ≤ 17 ∧
    9 ≤ (columnSum e E) 7 ∧ (columnSum e E) 7 ≤ 12 ∧
    (columnSum d L) 7 = (columnSum e E) 7 % 10 ∧ ((columnSum d L) 7 ≤ 2 ∨ (columnSum d L) 7 = 9)) ∧
    8 < F ∧ (columnSum e E) 7 = 9 ∧ (columnSum a A) 7 = 14 ∧
    ((columnSum f F) 7 = 7 ∨ (columnSum f F) 7 = 16) ∧
    carry (columnSum e E) 8 = 0 ∧ carry (columnSum e E) (E-8) = 1 ∧
    carry (columnSum a A) 8 = 1 ∧ carry (columnSum a A) (A-7) = 1 ∧
    6 ≤ (columnSum a A) 8 ∧ (columnSum a A) 8 ≤ 17 ∧
    9 ≤ (columnSum e E) 8 ∧ (columnSum e E) 8 ≤ 13 ∧
    (columnSum d L) 8 = (columnSum e E) 8 % 10 ∧ ((columnSum d L) 8 ≤ 3 ∨ (columnSum d L) 8 = 9)) ∧
    9 < F ∧ (columnSum e E) 8 = 9 ∧ (columnSum a A) 8 = 13 ∧
    ((columnSum f F) 8 = 6 ∨ (columnSum f F) 8 = 15) ∧
    carry (columnSum e E) 9 = 0 ∧ carry (columnSum e E) (E-9) = 1 ∧
    carry (columnSum a A) 9 = 1 ∧ carry (columnSum a A) (A-8) = 1 ∧
    5 ≤ (columnSum a A) 9 ∧ (columnSum a A) 9 ≤ 16 ∧
    9 ≤ (columnSum e E) 9 ∧ (columnSum e E) 9 ≤ 12 ∧
    (columnSum d L) 9 = (columnSum e E) 9 % 10 ∧ ((columnSum d L) 9 ≤ 2 ∨ (columnSum d L) 9 = 9)) ∧
    10 < F ∧ (columnSum e E) 9 = 9 ∧
    carry (columnSum e E) 10 = 0 ∧ carry (columnSum e E) (E-10) = 1 ∧
    (((columnSum a A) 9 = 14 ∧
      (((columnSum f F) 9 = 8 ∧ carry (columnSum f F) 10 = 0 ∧ carry (columnSum f F) (F-9) = 0) ∨
       ((columnSum f F) 9 = 17 ∧ carry (columnSum f F) 10 = 1 ∧ carry (columnSum f F) (F-9) = 1)) ∧
      carry (columnSum a A) 10 = 1 ∧ carry (columnSum a A) (A-9) = 1) ∨
     ((columnSum a A) 9 = 5 ∧ (columnSum f F) 8 = 15 ∧ (columnSum f F) 9 = 9 ∧
      carry (columnSum f F) 9 = 1 ∧ carry (columnSum f F) 10 = 1 ∧
      carry (columnSum f F) (F-9) = 0 ∧ carry (columnSum f F) (F-10) = 0 ∧
      carry (columnSum a A) 10 = 0 ∧ carry (columnSum a A) (A-9) = 0)) ∧
    9 ≤ (columnSum e E) 10 ∧ (columnSum e E) 10 ≤ 15 ∧
    (columnSum d L) 10 = (columnSum e E) 10 % 10 ∧ ((columnSum d L) 10 ≤ 5 ∨ (columnSum d L) 10 = 9)
    ) ∧ ((columnSum d L) 10 = 5 →
    11 < F ∧ (columnSum a A) 9 = 5 ∧ (columnSum f F) 8 = 15 ∧ (columnSum f F) 9 = 9 ∧ (columnSum f F) 10 = 9 ∧
    (columnSum a A) 10 = 9 ∧ (columnSum e E) 10 = 15 ∧
    carry (columnSum f F) 10 = 1 ∧ carry (columnSum f F) 11 = 1 ∧
    carry (columnSum f F) (F-10) = 0 ∧ carry (columnSum f F) (F-11) = 0 ∧
    carry (columnSum a A) 10 = 0 ∧ carry (columnSum a A) 11 = 0 ∧
    carry (columnSum a A) (A-10) = 1 ∧ carry (columnSum a A) (A-11) = 1 ∧
    carry (columnSum e E) 10 = 0 ∧ carry (columnSum e E) 11 = 1 ∧
    (columnSum e E) 11 = (columnSum f F) 11 ∧ (columnSum f F) 11 ≤ 9 ∧
    (columnSum a A) 11 = ((columnSum f F) 11+1) % 10+9 ∧
    (columnSum d L) 11 = ((columnSum e E) 11+1) % 10+5+carry (columnSum e E) (E-11) ∧
    5 ≤ (columnSum d L) 11 ∧ (columnSum d L) 11 ≤ 14 ∧
    (9 ≤ (columnSum d L) 11 → (columnSum e E) 11 ≤ 8 ∧ (columnSum f F) 11 ≤ 8 ∧
      carry (columnSum e E) (E-11) = 0 ∧ (columnSum d L) 11 = (columnSum e E) 11+6 ∧ 3 ≤ (columnSum e E) 11)
    ) :=
  P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveExit.actual196_same_predecessors_five_exit t f a e d F A E L hf ha he hd hL hcurrent hu6 hu7 hu8 hu9

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveExit.physical_three_growths_five_exit
#print axioms P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveExit.actual196_same_predecessors_five_exit
