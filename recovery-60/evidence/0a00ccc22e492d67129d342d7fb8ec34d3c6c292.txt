import Std

/-! Exact algebra for moving translated anti-copy seams.
Physical hypotheses and global argument:
reports/boundaries/seams/moving-anti-copy-seam-transfer.md.
Lean 4.19.0 was not available locally; compilation remains unverified.
This is not an existence certificate. -/

namespace MovingAntiCopyTransfer

def mass (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => mass f k + f k

theorem prefixBalance (q l h u v : Nat → Int)
    (hu : ∀ i, u i = q i + l i - 10 * l (i+1))
    (hv : ∀ i, v i = q i + h (i+1) - 10 * h i)
    (s : Nat) :
    mass u s + mass v s =
      2 * mass q s - 9 * mass (fun i => l (i+1) + h i) s +
      l 0 - l s + h s - h 0 := by
  induction s with
  | zero => simp [mass]
  | succ s ih =>
    simp only [mass]
    have hlow := hu s
    have hhigh := hv s
    omega

theorem fPrefix (p u v : Nat → Int)
    (hp : ∀ i, p i = u i + v i) (s : Nat) :
    mass p s = mass u s + mass v s := by
  induction s with
  | zero => simp [mass]
  | succ s ih =>
    simp only [mass]
    have h := hp s
    omega

theorem gPrefix (p u v : Nat → Int)
    (hhead : p 0 = u 0 + 1)
    (hstep : ∀ i, p (i+1) = u (i+1) + v i) (s : Nat) :
    mass p (s+1) = mass u (s+1) + mass v s + 1 := by
  induction s with
  | zero => simp [mass, hhead]
  | succ s ih =>
    simp only [mass] at ih ⊢
    have h := hstep s
    omega

theorem complementOutputs (q qb li lib lo lob hi hib ho hob u ub v vb : Int)
    (hq : q + qb = 18) (hli : li + lib = 1) (hlo : lo + lob = 1)
    (hhi : hi + hib = 1) (hho : ho + hob = 1)
    (hu : u = q + li - 10*lo) (hub : ub = qb + lib - 10*lob)
    (hv : v = q + hi - 10*ho) (hvb : vb = qb + hib - 10*hob) :
    u + ub = 9 ∧ v + vb = 9 := by omega

theorem gSeamDefect (u ub v a b : Int)
    (hc : u + ub = 9) (ha : a = u+1) (hb : b = ub+v) :
    b = 18-a+(v-8) := by omega

theorem overlapPeriod (p : Nat → Int) (s d j : Nat)
    (hold : p (s+(d+j)) = 18-p (d+j))
    (hnew : p ((s+d)+j) = 18-p j) : p (d+j) = p j := by
  rw [Nat.add_assoc] at hnew
  omega

theorem fRightTransfer (P C d H base added next : Int)
    (hb : base = 2*P-9*C) (ha : added = 18*d-H)
    (hn : next = base+added) : next = 2*P-9*C+18*d-H := by omega

theorem gRightTransfer (P C d H v base added next : Int)
    (hb : base = 2*P-9*C-1-v)
    (ha : added = 18*d-H+(v-8)) (hn : next = base+added) :
    next = 2*P-9*(C+1)+18*d-H := by omega

theorem fLeftTransfer (P C a H base removed next : Int)
    (hb : base = 2*P-9*C) (hr : removed = 18*a-H)
    (hn : next = base-removed) : next = 2*P-9*C-18*a+H := by omega

theorem gLeftTransfer (P C a H p0 pa v base removed next : Int)
    (hb : base = 2*P-9*C-1-v) (hv : v = 8+p0-pa)
    (hr : removed = 18*a-H) (hn : next = base-removed) :
    next = 2*P-9*(C+1)-18*a+(H+pa-p0) := by omega

theorem gStationaryTransfer (P C v a b next : Int)
    (hb : b = 18-a+(v-8)) (hc : b = 18-a)
    (hn : next = 2*P-9*C-1-v) : next = 2*P-9*(C+1) := by omega

theorem saturatedLow (q li lo u : Int)
    (hq : 0 ≤ q ∧ q ≤ 18) (hli : 0 ≤ li ∧ li ≤ 1)
    (hu : u = q+li-10*lo) (hlo : lo = 1) (hs : u = 9) :
    q = 18 ∧ li = 1 := by omega

theorem saturatedInjection (q li ho : Int)
    (hq : 0 ≤ q ∧ q ≤ 18) (hli : 0 ≤ li ∧ li ≤ 1)
    (hho : 0 ≤ ho ∧ ho ≤ 1) (hl : 10 ≤ q+li)
    (hv : q-10*ho = 8) : q = 18 := by
  have _ := hho
  omega

theorem saturatedPredecessor (q li ho : Int)
    (hq : 0 ≤ q ∧ q ≤ 18) (hli : 0 ≤ li ∧ li ≤ 1)
    (hho : 0 ≤ ho ∧ ho ≤ 1) (hl : 10 ≤ q+li)
    (hv : q+1-10*ho = 9) : q = 18 := by
  have _ := hho
  omega

end MovingAntiCopyTransfer
