import P196.Direct196Nongrowth.K3NotNineFifteenIncomingLower

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineFifteenFourthProfiles
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open Direct196Nongrowth.K3NotNineFifteenIncomingLower

set_option autoImplicit false

example
    (p : Nat → Nat) (N : Nat)
    (hp : Admissible N p) (hRoom : 5 ≤ N)
    (hGrow : carry p N = 1)
    (hPrefix : nextColumns p N 0 = 1 ∧ nextColumns p N 1 = 7 ∧
      nextColumns p N 2 = 15 ∧ nextColumns p N 3 = 14) :
    p 0 = 10 ∧
    (p 1 = 6 + 9 * backCarry p N 1 ∧ carry p 2 = backCarry p N 1) ∧
    (p 2 = 9 + 9 * backCarry p N 2 ∧ carry p 3 = backCarry p N 2) ∧
    (p 3 = 5 + 9 * backCarry p N 3 ∧ carry p 4 = backCarry p N 3) ∧
    4 ≤ nextColumns p N 4 := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.physical_one_seven_fifteen_fourteen_ports p N hp hRoom hGrow hPrefix

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.physical_one_seven_fifteen_fourteen_ports

example
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (step n) d L) (hL : 6 ≤ L)
    (hPrefix : columnSum d L 0 = 1 ∧ columnSum d L 1 = 7 ∧
      columnSum d L 2 = 15 ∧ columnSum d L 3 = 14) :
    4 ≤ columnSum d L 4 := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.canonical_one_seven_fifteen_fourteen_lower n d L hn hd hL hPrefix

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.canonical_one_seven_fifteen_fourteen_lower

example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        (FifteenContinuation (columnSum p L) L ∧
          (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
        columnSum p L 3 ≠ 14 ∧
        (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_no_fourteen t ell W d e g hCommon hK3

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_no_fourteen

example
    (p : Nat → Nat) (N : Nat)
    (hp : Admissible N p) (hRoom : 5 ≤ N)
    (hGrow : carry p N = 1)
    (hPrefix : nextColumns p N 0 = 1 ∧ nextColumns p N 1 = 7 ∧
      nextColumns p N 2 = 15) :
    (p 0 = 10 ∧
      (p 1 = 6 + 9 * backCarry p N 1 ∧ carry p 2 = backCarry p N 1) ∧
      (p 2 = 9 + 9 * backCarry p N 2 ∧ carry p 3 = backCarry p N 2)) ∧
    (nextColumns p N 3 = 9 →
      (p 3 = 9 * backCarry p N 3 ∧ carry p 4 = backCarry p N 3) ∧
      (p 3 = 0 ∨ p 3 = 9) ∧
      (p 3 = 9 → p 2 = 18) ∧
      nextColumns p N 4 + backCarry p N 3 ≤ 10) ∧
    (nextColumns p N 3 = 10 →
      (p 3 = 1 + 9 * backCarry p N 3 ∧ carry p 4 = backCarry p N 3) ∧
      nextColumns p N 4 + backCarry p N 3 ≤ 11) ∧
    (nextColumns p N 3 = 11 →
      (p 3 = 2 + 9 * backCarry p N 3 ∧ carry p 4 = backCarry p N 3) ∧
      1 ≤ nextColumns p N 4 ∧
      nextColumns p N 4 + backCarry p N 3 ≤ 12) := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.physical_one_seven_fifteen_small_fourth_ports p N hp hRoom hGrow hPrefix

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.physical_one_seven_fifteen_small_fourth_ports

example
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (step n) d L) (hL : 6 ≤ L)
    (hPrefix : columnSum d L 0 = 1 ∧ columnSum d L 1 = 7 ∧
      columnSum d L 2 = 15) :
    (columnSum d L 3 = 9 → columnSum d L 4 ≤ 10) ∧
    (columnSum d L 3 = 10 → columnSum d L 4 ≤ 11) ∧
    (columnSum d L 3 = 11 → 1 ≤ columnSum d L 4 ∧ columnSum d L 4 ≤ 12) := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.canonical_one_seven_fifteen_small_fourth_bounds n d L hn hd hL hPrefix

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.canonical_one_seven_fifteen_small_fourth_bounds

example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        ((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_small_fourth_bounds t ell W d e g hCommon hK3

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_small_fourth_bounds


example
    (p : Nat → Nat) (N : Nat)
    (hp : Admissible N p) (hRoom : 6 ≤ N)
    (hGrow : carry p N = 1)
    (hPrefix : nextColumns p N 0 = 1 ∧ nextColumns p N 1 = 7 ∧
      nextColumns p N 2 = 15 ∧ nextColumns p N 3 = 10 ∧
      nextColumns p N 4 = 11) :
    backCarry (nextColumns p N) (N + 1) 5 = 0 := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.physical_one_seven_fifteen_ten_eleven_zero_back p N hp hRoom hGrow hPrefix

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.physical_one_seven_fifteen_ten_eleven_zero_back

example
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (step n) d L) (hL : 7 ≤ L)
    (hPrefix : columnSum d L 0 = 1 ∧ columnSum d L 1 = 7 ∧
      columnSum d L 2 = 15 ∧ columnSum d L 3 = 10 ∧
      columnSum d L 4 = 11) :
    backCarry (columnSum d L) L 5 = 0 := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.canonical_one_seven_fifteen_ten_eleven_zero_back n d L hn hd hL hPrefix

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.canonical_one_seven_fifteen_ten_eleven_zero_back

example
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hRoom : 5 ≤ L)
    (hcU : carry u L = 0) (hcT : carry (T u L) L = 0)
    (hContinuation : FifteenContinuation u L)
    (hTen : u 3 = 10) (hUpper : u 4 ≤ 11)
    (hBack : carry u (L - 4) = 1) (hNotTen : Q u L 3 ≠ 10) :
    u 4 = 11 ∧ carry u (L - 5) = 1 := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.fifteen_ten_back_one_forces_eleven u L hu hRoom hcU hcT hContinuation hTen hUpper hBack hNotTen

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.fifteen_ten_back_one_forces_eleven

example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        (((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) ∧
        (columnSum p L 3 = 10 → carry (columnSum p L) (L - 4) = 0 ∧
          columnSum p L 4 ≤ 9)) := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_ten_zero_back t ell W d e g hCommon hK3

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_ten_zero_back


example
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hRoom : 5 ≤ L)
    (hcU : carry u L = 0) (hcT : carry (T u L) L = 0)
    (hContinuation : FifteenContinuation u L)
    (hNine : u 3 = 9) (hUpper : u 4 ≤ 10) :
    NineFollowing u L := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.fifteen_nine_following_ports u L hu hRoom hcU hcT hContinuation hNine hUpper

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.fifteen_nine_following_ports

example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        ((((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) ∧
        (columnSum p L 3 = 10 → carry (columnSum p L) (L - 4) = 0 ∧
          columnSum p L 4 ≤ 9)) ∧
        (columnSum p L 3 = 9 → NineFollowing (columnSum p L) L ∧
          columnSum e ell 3 = 9)) := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_nine_following t ell W d e g hCommon hK3

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_nine_following


example
    (p : Nat → Nat) (N : Nat)
    (hp : Admissible N p) (hRoom : 6 ≤ N)
    (hGrow : carry p N = 1)
    (hPrefix : nextColumns p N 0 = 1 ∧ nextColumns p N 1 = 7 ∧
      nextColumns p N 2 = 15 ∧ nextColumns p N 3 = 9) :
    NineIncoming p N := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.physical_one_seven_fifteen_nine_incoming p N hp hRoom hGrow hPrefix

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.physical_one_seven_fifteen_nine_incoming

example
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (step n) d L) (hL : 7 ≤ L)
    (hPrefix : columnSum d L 0 = 1 ∧ columnSum d L 1 = 7 ∧
      columnSum d L 2 = 15 ∧ columnSum d L 3 = 9) :
    ∃ (p : Nat → Nat) (N : Nat),
      Canonical n p N ∧ carry (columnSum p N) N = 1 ∧ N + 1 = L ∧
      (∀ i, i < L → nextColumns (columnSum p N) N i = columnSum d L i) ∧
      NineIncoming (columnSum p N) N := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.canonical_one_seven_fifteen_nine_incoming n d L hn hd hL hPrefix

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.canonical_one_seven_fifteen_nine_incoming

example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        (((((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) ∧
        (columnSum p L 3 = 10 → carry (columnSum p L) (L - 4) = 0 ∧
          columnSum p L 4 ≤ 9)) ∧
        (columnSum p L 3 = 9 → NineFollowing (columnSum p L) L ∧
          columnSum e ell 3 = 9)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            (columnSum p L 4 = 9 → 9 ≤ columnSum p L 5) ∧
            (columnSum p L 4 = 10 →
              backCarry (columnSum p L) L 5 = 0 ∧ columnSum p L 5 ≤ 9))) := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_nine_incoming t ell W d e g hCommon hK3

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_nine_incoming


example
    (p u : Nat → Nat) (N : Nat)
    (hp : Admissible N p) (hu : Admissible (N + 1) u)
    (hRoom : 6 ≤ N) (hGrow : carry p N = 1)
    (hMap : ∀ i, i < N + 1 → nextColumns p N i = u i)
    (hUOne : u 1 = 7) (hLow : carry u 4 = 1)
    (hBack : backCarry u (N + 1) 4 = 1)
    (hInitial : ZeroNineIncomingAt p N 4) :
    UniformNineIncomingExit p u N := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.nine_incoming_uniform_first_exit p u N hp hu hRoom hGrow hMap hUOne hLow hBack hInitial

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.nine_incoming_uniform_first_exit

example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        ((((((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) ∧
        (columnSum p L 3 = 10 → carry (columnSum p L) (L - 4) = 0 ∧
          columnSum p L 4 ≤ 9)) ∧
        (columnSum p L 3 = 9 → NineFollowing (columnSum p L) L ∧
          columnSum e ell 3 = 9)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            (columnSum p L 4 = 9 → 9 ≤ columnSum p L 5) ∧
            (columnSum p L 4 = 10 →
              backCarry (columnSum p L) L 5 = 0 ∧ columnSum p L 5 ≤ 9))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExit (columnSum a N) (columnSum p L) N)) := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_nine_uniform_exit t ell W d e g hCommon hK3

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_nine_uniform_exit


example
    (u : Nat → Nat) (L j : Nat) (hu : Admissible L u)
    (hcU : carry u L = 0) (hcT : carry (T u L) L = 0)
    (hcR : carry (R u L) L = 0)
    (hTLow : carry (T u L) 4 = 0) (hRLow : carry (R u L) 4 = 0)
    (hRoom : j < L)
    (hStrip : ∀ k, 4 ≤ k → k < j →
      u k = 9 ∧ carry u k = 1 ∧ backCarry u L k = 1) :
    ∀ k, 4 ≤ k → k < j → NineZeroStripAt u L k := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.nine_zero_strip_before_exit u L j hu hcU hcT hcR hTLow hRLow hRoom hStrip

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.nine_zero_strip_before_exit

example
    (u : Nat → Nat) (L j : Nat) (hu : Admissible L u)
    (hcU : carry u L = 0) (hcT : carry (T u L) L = 0)
    (hcR : carry (R u L) L = 0)
    (hTLow : carry (T u L) 4 = 0) (hRLow : carry (R u L) 4 = 0)
    (hRoom : 6 ≤ j ∧ j < L)
    (hStrip : ∀ k, 4 ≤ k → k < j →
      u k = 9 ∧ carry u k = 1 ∧ backCarry u L k = 1)
    (hQGrow : carry (Q u L) L = 1)
    (hEGuard : nextColumns (Q u L) L (j - 1) ≠ 3) :
    GuardedNineZeroExit u L j := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.nine_zero_exit_guarded_ports u L j hu hcU hcT hcR hTLow hRLow hRoom hStrip hQGrow hEGuard

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.nine_zero_exit_guarded_ports

example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 →
        columnSum p L 2 = 15 →
        (((((((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) ∧
        (columnSum p L 3 = 10 → carry (columnSum p L) (L - 4) = 0 ∧
          columnSum p L 4 ≤ 9)) ∧
        (columnSum p L 3 = 9 → NineFollowing (columnSum p L) L ∧
          columnSum e ell 3 = 9)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            (columnSum p L 4 = 9 → 9 ≤ columnSum p L 5) ∧
            (columnSum p L 4 = 10 →
              backCarry (columnSum p L) L 5 = 0 ∧ columnSum p L 5 ≤ 9))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExit (columnSum a N) (columnSum p L) N)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              GuardedNineZeroExit (columnSum p L) L j ∧
              columnSum e ell (j - 1) =
                2 * backCarry (T (columnSum p L) L) L j +
                  backCarry (R (columnSum p L) L) L j))) := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_nine_guarded_exit t ell W d e g hCommon hK3

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_nine_guarded_exit


example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 →
        columnSum p L 2 = 15 →
        ((((((((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) ∧
        (columnSum p L 3 = 10 → carry (columnSum p L) (L - 4) = 0 ∧
          columnSum p L 4 ≤ 9)) ∧
        (columnSum p L 3 = 9 → NineFollowing (columnSum p L) L ∧
          columnSum e ell 3 = 9)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            (columnSum p L 4 = 9 → 9 ≤ columnSum p L 5) ∧
            (columnSum p L 4 = 10 →
              backCarry (columnSum p L) L 5 = 0 ∧ columnSum p L 5 ≤ 9))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExit (columnSum a N) (columnSum p L) N)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              GuardedNineZeroExit (columnSum p L) L j ∧
              columnSum e ell (j - 1) =
                2 * backCarry (T (columnSum p L) L) L j +
                  backCarry (R (columnSum p L) L) L j))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16))) := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_nine_guarded_exit_upper t ell W d e g hCommon hK3

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_nine_guarded_exit_upper

example
    (p u : Nat → Nat) (N j : Nat)
    (hp : Admissible N p) (hGrow : carry p N = 1)
    (hMap : ∀ i, i < N + 1 → nextColumns p N i = u i)
    (hInitial : p 3 = 9 * backCarry p N 3)
    (hExit : UniformNineIncomingExitAt p u N j) :
    UniformNineIncomingParity p u N j := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.uniform_nine_incoming_exit_parity p u N j hp hGrow hMap hInitial hExit

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.uniform_nine_incoming_exit_parity

example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 →
        columnSum p L 2 = 15 →
        ((((((((((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) ∧
        (columnSum p L 3 = 10 → carry (columnSum p L) (L - 4) = 0 ∧
          columnSum p L 4 ≤ 9)) ∧
        (columnSum p L 3 = 9 → NineFollowing (columnSum p L) L ∧
          columnSum e ell 3 = 9)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            (columnSum p L 4 = 9 → 9 ≤ columnSum p L 5) ∧
            (columnSum p L 4 = 10 →
              backCarry (columnSum p L) L 5 = 0 ∧ columnSum p L 5 ≤ 9))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExit (columnSum a N) (columnSum p L) N)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              GuardedNineZeroExit (columnSum p L) L j ∧
              columnSum e ell (j - 1) =
                2 * backCarry (T (columnSum p L) L) L j +
                  backCarry (R (columnSum p L) L) L j))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            (Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j))) := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_nine_exit_parity t ell W d e g hCommon hK3

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_nine_exit_parity

example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 →
        columnSum p L 2 = 15 →
        ((((((((((((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) ∧
        (columnSum p L 3 = 10 → carry (columnSum p L) (L - 4) = 0 ∧
          columnSum p L 4 ≤ 9)) ∧
        (columnSum p L 3 = 9 → NineFollowing (columnSum p L) L ∧
          columnSum e ell 3 = 9)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            (columnSum p L 4 = 9 → 9 ≤ columnSum p L 5) ∧
            (columnSum p L 4 = 10 →
              backCarry (columnSum p L) L 5 = 0 ∧ columnSum p L 5 ≤ 9))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExit (columnSum a N) (columnSum p L) N)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              GuardedNineZeroExit (columnSum p L) L j ∧
              columnSum e ell (j - 1) =
                2 * backCarry (T (columnSum p L) L) L j +
                  backCarry (R (columnSum p L) L) L j))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            (Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            ((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j))))) := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_nine_even_exit_small_return t ell W d e g hCommon hK3

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_nine_even_exit_small_return

example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 →
        columnSum p L 2 = 15 →
        (((((((((((((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) ∧
        (columnSum p L 3 = 10 → carry (columnSum p L) (L - 4) = 0 ∧
          columnSum p L 4 ≤ 9)) ∧
        (columnSum p L 3 = 9 → NineFollowing (columnSum p L) L ∧
          columnSum e ell 3 = 9)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            (columnSum p L 4 = 9 → 9 ≤ columnSum p L 5) ∧
            (columnSum p L 4 = 10 →
              backCarry (columnSum p L) L 5 = 0 ∧ columnSum p L 5 ≤ 9))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExit (columnSum a N) (columnSum p L) N)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              GuardedNineZeroExit (columnSum p L) L j ∧
              columnSum e ell (j - 1) =
                2 * backCarry (T (columnSum p L) L) L j +
                  backCarry (R (columnSum p L) L) L j))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            (Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            ((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j))))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            (((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j)) ∧
            (6 ≤ j → j % 2 = 0 →
              j + 2 < N ∧
              P196.Direct196Nongrowth.EvenExitIncomingSmallReturn.IncomingSmallReturn
                (columnSum a N) (columnSum p L) N j))) := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_nine_even_exit_incoming_small_return t ell W d e g hCommon hK3

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_nine_even_exit_incoming_small_return

example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 →
        columnSum p L 2 = 15 →
        ((((((((((((((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) ∧
        (columnSum p L 3 = 10 → carry (columnSum p L) (L - 4) = 0 ∧
          columnSum p L 4 ≤ 9)) ∧
        (columnSum p L 3 = 9 → NineFollowing (columnSum p L) L ∧
          columnSum e ell 3 = 9)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            (columnSum p L 4 = 9 → 9 ≤ columnSum p L 5) ∧
            (columnSum p L 4 = 10 →
              backCarry (columnSum p L) L 5 = 0 ∧ columnSum p L 5 ≤ 9))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExit (columnSum a N) (columnSum p L) N)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              GuardedNineZeroExit (columnSum p L) L j ∧
              columnSum e ell (j - 1) =
                2 * backCarry (T (columnSum p L) L) L j +
                  backCarry (R (columnSum p L) L) L j))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            (Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            ((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j))))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            (((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j)) ∧
            (6 ≤ j → j % 2 = 0 →
              j + 2 < N ∧
              P196.Direct196Nongrowth.EvenExitIncomingSmallReturn.IncomingSmallReturn
                (columnSum a N) (columnSum p L) N j))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            ((((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j)) ∧
            (6 ≤ j → j % 2 = 0 →
              j + 2 < N ∧
              P196.Direct196Nongrowth.EvenExitIncomingSmallReturn.IncomingSmallReturn
                (columnSum a N) (columnSum p L) N j)) ∧
            (6 ≤ j → j % 2 = 0 →
              ∃ r, P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual
                (columnSum a N) (columnSum p L) N j r))) := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_nine_even_residual t ell W d e g hCommon hK3

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_nine_even_residual

example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 →
        columnSum p L 2 = 15 →
        (((((((((((((((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) ∧
        (columnSum p L 3 = 10 → carry (columnSum p L) (L - 4) = 0 ∧
          columnSum p L 4 ≤ 9)) ∧
        (columnSum p L 3 = 9 → NineFollowing (columnSum p L) L ∧
          columnSum e ell 3 = 9)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            (columnSum p L 4 = 9 → 9 ≤ columnSum p L 5) ∧
            (columnSum p L 4 = 10 →
              backCarry (columnSum p L) L 5 = 0 ∧ columnSum p L 5 ≤ 9))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExit (columnSum a N) (columnSum p L) N)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              GuardedNineZeroExit (columnSum p L) L j ∧
              columnSum e ell (j - 1) =
                2 * backCarry (T (columnSum p L) L) L j +
                  backCarry (R (columnSum p L) L) L j))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            (Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            ((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j))))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            (((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j)) ∧
            (6 ≤ j → j % 2 = 0 →
              j + 2 < N ∧
              P196.Direct196Nongrowth.EvenExitIncomingSmallReturn.IncomingSmallReturn
                (columnSum a N) (columnSum p L) N j))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            ((((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j)) ∧
            (6 ≤ j → j % 2 = 0 →
              j + 2 < N ∧
              P196.Direct196Nongrowth.EvenExitIncomingSmallReturn.IncomingSmallReturn
                (columnSum a N) (columnSum p L) N j)) ∧
            (6 ≤ j → j % 2 = 0 →
              ∃ r, P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual
                (columnSum a N) (columnSum p L) N j r))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            (((((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j)) ∧
            (6 ≤ j → j % 2 = 0 →
              j + 2 < N ∧
              P196.Direct196Nongrowth.EvenExitIncomingSmallReturn.IncomingSmallReturn
                (columnSum a N) (columnSum p L) N j)) ∧
            (6 ≤ j → j % 2 = 0 →
              ∃ r, P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual
                (columnSum a N) (columnSum p L) N j r)) ∧
            (6 ≤ j → j % 2 = 0 →
              ∃ r, P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual
                (columnSum a N) (columnSum p L) N j r ∧
                (columnSum p L r = 8 →
                  backCarry (columnSum p L) (N + 1) (r + 1) = 0)))) := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_nine_even_residual_clock_safe t ell W d e g hCommon hK3

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_nine_even_residual_clock_safe

example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 →
        columnSum p L 2 = 15 →
        ((((((((((((((((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) ∧
        (columnSum p L 3 = 10 → carry (columnSum p L) (L - 4) = 0 ∧
          columnSum p L 4 ≤ 9)) ∧
        (columnSum p L 3 = 9 → NineFollowing (columnSum p L) L ∧
          columnSum e ell 3 = 9)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            (columnSum p L 4 = 9 → 9 ≤ columnSum p L 5) ∧
            (columnSum p L 4 = 10 →
              backCarry (columnSum p L) L 5 = 0 ∧ columnSum p L 5 ≤ 9))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExit (columnSum a N) (columnSum p L) N)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              GuardedNineZeroExit (columnSum p L) L j ∧
              columnSum e ell (j - 1) =
                2 * backCarry (T (columnSum p L) L) L j +
                  backCarry (R (columnSum p L) L) L j))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            (Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            ((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j))))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            (((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j)) ∧
            (6 ≤ j → j % 2 = 0 →
              j + 2 < N ∧
              P196.Direct196Nongrowth.EvenExitIncomingSmallReturn.IncomingSmallReturn
                (columnSum a N) (columnSum p L) N j))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            ((((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j)) ∧
            (6 ≤ j → j % 2 = 0 →
              j + 2 < N ∧
              P196.Direct196Nongrowth.EvenExitIncomingSmallReturn.IncomingSmallReturn
                (columnSum a N) (columnSum p L) N j)) ∧
            (6 ≤ j → j % 2 = 0 →
              ∃ r, P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual
                (columnSum a N) (columnSum p L) N j r))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            (((((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j)) ∧
            (6 ≤ j → j % 2 = 0 →
              j + 2 < N ∧
              P196.Direct196Nongrowth.EvenExitIncomingSmallReturn.IncomingSmallReturn
                (columnSum a N) (columnSum p L) N j)) ∧
            (6 ≤ j → j % 2 = 0 →
              ∃ r, P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual
                (columnSum a N) (columnSum p L) N j r)) ∧
            (6 ≤ j → j % 2 = 0 →
              ∃ r, P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual
                (columnSum a N) (columnSum p L) N j r ∧
                (columnSum p L r = 8 →
                  backCarry (columnSum p L) (N + 1) (r + 1) = 0)))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            ((((((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j)) ∧
            (6 ≤ j → j % 2 = 0 →
              j + 2 < N ∧
              P196.Direct196Nongrowth.EvenExitIncomingSmallReturn.IncomingSmallReturn
                (columnSum a N) (columnSum p L) N j)) ∧
            (6 ≤ j → j % 2 = 0 →
              ∃ r, P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual
                (columnSum a N) (columnSum p L) N j r)) ∧
            (6 ≤ j → j % 2 = 0 →
              ∃ r, P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual
                (columnSum a N) (columnSum p L) N j r ∧
                (columnSum p L r = 8 →
                  backCarry (columnSum p L) (N + 1) (r + 1) = 0))) ∧
            (6 ≤ j → j % 2 = 0 →
              ∃ r,
                (P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual
                  (columnSum a N) (columnSum p L) N j r ∧
                  (columnSum p L r = 8 →
                    backCarry (columnSum p L) (N + 1) (r + 1) = 0)) ∧
                CroppedNongrowingOutput (columnSum a N) (columnSum p L) N r))) := by
  exact Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_nine_even_residual_nongrowing t ell W d e g hCommon hK3

#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower.global_not_nine_fifteen_nine_even_residual_nongrowing
