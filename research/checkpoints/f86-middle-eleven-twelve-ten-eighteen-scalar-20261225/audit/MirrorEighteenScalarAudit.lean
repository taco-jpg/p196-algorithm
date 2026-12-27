import MirrorEighteenScalar

set_option autoImplicit false
set_option Elab.async false

example
    (q a b c x y : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hx : x = (q + 1) % 10 + (18 + (q + a) / 10) % 10)
    (hy : y = (x + 1) % 10 + (x + b) % 10)
    (hd : y % 10 + (y + c) % 10 ≤ 9) :
    q ≠ 3 ∧ q ≠ 4 ∧ q ≠ 8 ∧ q ≠ 12 ∧ q ≠ 13 ∧
      (q = 9 → a = 1) := by
  exact P196.Research.MirrorEighteen.eighteen_future_exclusions_scalar q a b c x y ha hb hc hx hy hd

example
    (p u v w q a b c : Nat)
    (hpLow : 2 ≤ p) (hpHigh : p ≤ 9)
    (hu : u = (p + 1) % 10 + 9)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huHigh : 1 = (u + a) / 10)
    (hvHigh : 1 = (v + b) / 10)
    (hwHigh : 1 = (w + c) / 10)
    (hv : v = u % 10 + (u + a) % 10)
    (hw : w = (v + 1) % 10 + (v + b) % 10)
    (hq : q = w % 10 + (w + c) % 10)
    (h3 : q ≠ 3) (h4 : q ≠ 4) (h8 : q ≠ 8)
    (h12 : q ≠ 12) (h13 : q ≠ 13) :
    ((p = 7 ∧ u = 17) ∨ (p = 8 ∧ u = 18)) ∧
    ((p = 7 ∧ u = 17 ∧ v = 14 ∧ w = 9 ∧ q = 9 ∧
      a = 0 ∧ b = 0 ∧ c = 1) ∨
    (p = 7 ∧ u = 17 ∧ v = 14 ∧ w = 10 ∧ q = 0 ∧
      a = 0 ∧ b = 1 ∧ c = 0) ∨
    (p = 7 ∧ u = 17 ∧ v = 14 ∧ w = 10 ∧ q = 1 ∧
      a = 0 ∧ b = 1 ∧ c = 1) ∨
    (p = 7 ∧ u = 17 ∧ v = 15 ∧ w = 11 ∧ q = 2 ∧
      a = 1 ∧ b = 0 ∧ c = 0) ∨
    (p = 7 ∧ u = 17 ∧ v = 15 ∧ w = 12 ∧ q = 5 ∧
      a = 1 ∧ b = 1 ∧ c = 1) ∨
    (p = 8 ∧ u = 18 ∧ v = 16 ∧ w = 13 ∧ q = 6 ∧
      a = 0 ∧ b = 0 ∧ c = 0) ∨
    (p = 8 ∧ u = 18 ∧ v = 16 ∧ w = 13 ∧ q = 7 ∧
      a = 0 ∧ b = 0 ∧ c = 1) ∨
    (p = 8 ∧ u = 18 ∧ v = 16 ∧ w = 14 ∧ q = 9 ∧
      a = 0 ∧ b = 1 ∧ c = 1) ∨
    (p = 8 ∧ u = 18 ∧ v = 17 ∧ w = 15 ∧ q = 10 ∧
      a = 1 ∧ b = 0 ∧ c = 0) ∨
    (p = 8 ∧ u = 18 ∧ v = 17 ∧ w = 15 ∧ q = 11 ∧
      a = 1 ∧ b = 0 ∧ c = 1)) := by
  exact P196.Research.MirrorEighteen.eighteen_successor_scalar p u v w q a b c hpLow hpHigh hu ha hb hc huHigh hvHigh hwHigh hv hw hq h3 h4 h8 h12 h13

example
    (p z e f k n v u : Nat)
    (hp : p = 7 ∨ p = 8)
    (he : e ≤ 1) (hf : f ≤ 1) (hk : k ≤ 1) (hn : n ≤ 1)
    (hv : v = (z + e) % 10 + (p - 3 + 9 * e + f) % 10)
    (hHigh : k = (v + n) / 10)
    (hu : u = v % 10 + (p + k) % 10) :
    p ≤ v + 4 ∧ v ≤ p + 7 ∧ p + 1 ≤ u ∧ u ≤ p + 10 := by
  exact P196.Research.MirrorEighteen.eighteen_ancestor24_scalar p z e f k n v u hp he hf hk hn hv hHigh hu

#print axioms P196.Research.MirrorEighteen.eighteen_future_exclusions_scalar
#print axioms P196.Research.MirrorEighteen.eighteen_successor_scalar
#print axioms P196.Research.MirrorEighteen.eighteen_ancestor24_scalar
