import Mirror23SuccessorScalar



set_option autoImplicit false

example
    (a h ah p : Nat)
    (hh : h ≤ 1) (hah : ah ≤ 1)
    (hp : p = (a + h) % 10 + (3 + 9 * h + ah) % 10) :
    2 ≤ p := P196.Research.Mirror23.same_predecessor_lower_bound a h ah p hh hah hp

#print axioms P196.Research.Mirror23.same_predecessor_lower_bound

example
    (p u v w q a b c : Nat)
    (hpLow : 2 ≤ p) (hpHigh : p ≤ 9)
    (hu : u = (p + 1) % 10 + 9)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huHigh : 1 = (u + a) / 10)
    (hvHigh : 0 = (v + b) / 10)
    (hwHigh : 0 = (w + c) / 10)
    (hv : v = u % 10 + (u + a) % 10)
    (hw : w = (v + 1) % 10 + (v + b) % 10)
    (hq : q = w % 10 + (w + c) % 10) : q = 18 := P196.Research.Mirror23.fifteen_successor_forces_eighteen p u v w q a b c hpLow hpHigh hu ha hb hc huHigh hvHigh hwHigh hv hw hq

#print axioms P196.Research.Mirror23.fifteen_successor_forces_eighteen

example
    (q ah bh ch b21 b22 b23 c21 c22 : Nat)
    (hah : ah ≤ 1) (hbh : bh ≤ 1) (hch : ch ≤ 1)
    (hb21 : b21 = 4) (hb22 : b22 = 7)
    (hb23 : b23 = (q + 1) % 10 + (15 + (q + ah) / 10) % 10)
    (hc21 : c21 = (b21 + 1) % 10 +
      (b21 + (b22 + (b23 + bh) / 10) / 10) % 10)
    (hc22 : c22 = b22 % 10 + (b22 + (b23 + bh) / 10) % 10)
    (hd22 : (c22 + c21 / 10) % 10 + (c22 + ch) % 10 ≤ 9) :
    q ≠ 18 := P196.Research.Mirror23.fifteen_future_forbids_eighteen q ah bh ch b21 b22 b23 c21 c22 hah hbh hch hb21 hb22 hb23 hc21 hc22 hd22

#print axioms P196.Research.Mirror23.fifteen_future_forbids_eighteen
