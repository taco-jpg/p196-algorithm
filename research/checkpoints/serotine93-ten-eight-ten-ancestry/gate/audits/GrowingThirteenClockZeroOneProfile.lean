import P196.Actual196NongrowthAdjacency.GrowingThirteenClockZeroOneProfile
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false

/-! Fully expanded intended type. Source and audit are UNCOMPILED. -/
#check (P196.Actual196NongrowthAdjacency.GrowingThirteenClockZeroOneProfile.numeric_after_six_growing_thirteen_clock_zero_one_profile :
  ∀
    (n t : Nat) (_hn : 0 < n) (_ht : 6 ≤ t)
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
      (a = 1 → carry (columnSum f LF) LF = 1 ∧ carry (columnSum g LG) LG = 0) ∧
      (carry (columnSum g LG) LG = 1 →
        a = 0 ∧ b = 0 ∧ c = 1 ∧
        9 ≤ LF ∧ LG = LF ∧ LH = LF + 1 ∧ W = LF + 1 ∧
        ∃ e z : Nat, e ≤ 1 ∧ z ≤ 1 ∧ z ≤ e ∧
          columnSum g LG 0 = 15 ∧
          columnSum g LG 1 = 6 + 9 * e ∧
          columnSum g LG 2 = 15 ∧ columnSum g LG 3 = 9 ∧
          carry (columnSum g LG) 1 = 1 ∧
          carry (columnSum g LG) 2 = e ∧
          carry (columnSum g LG) 3 = 1 ∧
          carry (columnSum g LG) 4 = 1 ∧
          carry (columnSum g LG) (LG - 1) = e ∧
          carry (columnSum g LG) (LG - 2) = 1 ∧
          carry (columnSum g LG) (LG - 3) = 0 ∧
          carry (columnSum g LG) (LG - 4) = 0 ∧
          columnSum f LF 0 = 7 ∧
          columnSum f LF 1 = 13 + 4 * e ∧
          columnSum f LF 2 = 7 + 10 * e ∧
          columnSum f LF 3 = 4 + 5 * z ∧
          carry (columnSum f LF) 1 = 0 ∧
          carry (columnSum f LF) 2 = 1 ∧
          carry (columnSum f LF) 3 = e ∧
          carry (columnSum f LF) 4 = z ∧
          carry (columnSum f LF) (LF - 1) = 1 ∧
          carry (columnSum f LF) (LF - 2) = e ∧
          carry (columnSum f LF) (LF - 3) = 0 ∧
          carry (columnSum f LF) (LF - 4) + e = 1))
#print axioms P196.Actual196NongrowthAdjacency.GrowingThirteenClockZeroOneProfile.numeric_after_six_growing_thirteen_clock_zero_one_profile
