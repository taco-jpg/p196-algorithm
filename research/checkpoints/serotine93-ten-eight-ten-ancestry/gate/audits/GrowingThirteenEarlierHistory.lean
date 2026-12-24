import P196.Actual196NongrowthAdjacency.GrowingThirteenEarlierHistory

/-!
UNCOMPILED FULL INTENDED-TYPE AUDIT; both producer imports are pending.
Source 109bed2b9b3350874e3a8e60ff9a78b2a60ff127; 8256B; SHA256db0cf757b8c2b2fe532099f3dde2c2ef11e8d68239e221725cdf5bf8ca23a03e.
One complete expected type retains actual F/G/H/P times, all three
numeric 和 physical edges, exact width joins, all17 H profile conjuncts,
the10/01 clock with both width increments, 和 a=1 forcing10.
No profile abbreviation, free carry port, or independent H is introduced.
-/

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.GrowingThirteenEarlierHistory.numeric_after_six_growing_thirteen_history :
  ∀ (n t : Nat) (_hn : 0 < n) (_ht : 6 ≤ t)
    (p : Nat → Nat) (W a b c : Nat)
    (_hp : Canonical (orbit n (t - 2)) p W)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_h0 : columnSum p W 0 = 13)
    (_h1 : columnSum p W 1 = 5 + 9 * a)
    (_h2 : columnSum p W 2 = 5 + 9 * b)
    (_h3 : columnSum p W 3 = 3 + 9 * c),
    ∃ (f : Nat → Nat) (LF : Nat) (g : Nat → Nat) (LG : Nat)
      (h : Nat → Nat) (LH : Nat),
      Canonical (orbit n (t - 5)) f LF ∧
      Canonical (orbit n (t - 4)) g LG ∧
      Canonical (orbit n (t - 3)) h LH ∧
      (step (orbit n (t - 5)) = orbit n (t - 4) ∧
        step (orbit n (t - 4)) = orbit n (t - 3) ∧
        step (orbit n (t - 3)) = orbit n (t - 2)) ∧
      LG = nextWidth (columnSum f LF) LF ∧
      (∀ i, i < LG → columnSum g LG i =
        nextColumns (columnSum f LF) LF i) ∧
      LH = nextWidth (columnSum g LG) LG ∧
      (∀ i, i < LH → columnSum h LH i =
        nextColumns (columnSum g LG) LG i) ∧
      W = nextWidth (columnSum h LH) LH ∧
      (∀ i, i < W → columnSum p W i =
        nextColumns (columnSum h LH) LH i) ∧
      LH = W ∧
      (7 ≤ LH ∧ carry (columnSum h LH) LH = 0 ∧ nextWidth (columnSum h LH) LH = LH ∧
      (columnSum h LH) 0 = 6 ∧ (columnSum h LH) 1 = 12 + 5 * a ∧ (columnSum h LH) 2 + 10 * a = 12 + 4 * b ∧
      (columnSum h LH) 3 = 1 + 10 * b + (4 + a) * c ∧
      carry (columnSum h LH) 1 = 0 ∧ carry (columnSum h LH) 2 = 1 ∧ carry (columnSum h LH) 3 + a = 1 ∧ carry (columnSum h LH) 4 = b ∧
      carry (columnSum h LH) (LH - 1) = 1 ∧ carry (columnSum h LH) (LH - 2) + a = 1 ∧
      carry (columnSum h LH) (LH - 3) = b ∧ carry (columnSum h LH) (LH - 4) = (a + c) % 2 ∧
      (LH = 7 → a = 1 ∧ c = 1) ∧ (LH = 8 → b = (a + c) % 2)) ∧
      ((carry (columnSum f LF) LF = 1 ∧ carry (columnSum g LG) LG = 0 ∧ LG = LF + 1 ∧ LH = LG) ∨
       (carry (columnSum f LF) LF = 0 ∧ carry (columnSum g LG) LG = 1 ∧ LG = LF ∧ LH = LG + 1)) ∧
      (a = 1 → carry (columnSum f LF) LF = 1 ∧ carry (columnSum g LG) LG = 0))
#print axioms P196.Actual196NongrowthAdjacency.GrowingThirteenEarlierHistory.numeric_after_six_growing_thirteen_history
