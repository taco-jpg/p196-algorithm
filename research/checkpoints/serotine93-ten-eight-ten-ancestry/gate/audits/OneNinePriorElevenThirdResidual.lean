import P196.Actual196NongrowthAdjacency.OneNinePriorElevenThirdResidual

/-! Fully expanded provisional type; this new consumer remains uncompiled. -/
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Direct196Nongrowth
open Direct196Nongrowth.FirstHitReduction
open Direct196Nongrowth.StrongEntryFrontier
open Direct196Nongrowth.OneNineClockFrontier

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000
set_option maxHeartbeats 1000000

#check (P196.Actual196NongrowthAdjacency.OneNinePriorElevenThirdResidual.first_hit_same_tuple_prior_eleven_third_residual :
  ∀ (t L : Nat) (d : Nat → Nat) (_ht : 110 ≤ t)
    (_hcan : Canonical (orbit 196 t) d L)
    (_hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (_hpal : Palindrome (orbit 196 (t + 1))),
    (carry (columnSum d L) L = 1 ∧
      (NonfullA t L d ∨ EntryFrontier.NonfullB t L d)) ∨
    (carry (columnSum d L) L = 0 ∧
      (∀ i, i < L → columnSum d L i ≤ 9) ∧
      ∃ (k : Nat) (g : Nat → Nat) (W : Nat) (e : Nat → Nat),
        1 ≤ k ∧ k ≤ 4 ∧ Canonical (orbit 196 (t - k)) g W ∧
        carry (columnSum g W) W = 1 ∧
        (∀ s, t - k < s → s ≤ t → ∀ (a : Nat → Nat) (B : Nat),
          Canonical (orbit 196 s) a B → carry (columnSum a B) B = 0) ∧
        OneNineClockProfiledRun t L k W d e g ∧
        (k = 3 → columnSum e L 1 = 9 →
          ∀ (f : Nat → Nat) (K : Nat),
            Canonical (orbit 196 (t - 5)) f K →
          ∀ (r : Nat → Nat) (R : Nat),
            Canonical (orbit 196 (t - 4)) r R →
            carry (columnSum r R) R = 1 →
            ClockCases f K r R g W ∧
            columnSum g W 0 = 10 ∧ columnSum g W 1 = 8 ∧
            carry (columnSum g W) W = 1 ∧
            carry (nextColumns (columnSum g W) W) (W + 1) = 0 ∧
            carry (nextColumns (nextColumns (columnSum g W) W)
              (W + 1)) (W + 1) = 0 ∧
            carry (nextColumns (nextColumns
              (nextColumns (columnSum g W) W) (W + 1)) (W + 1)) (W + 1) = 0 ∧
            Palindrome (step (step (step (step (orbit 196 (t - 3)))))) ∧
            ((columnSum g W 2 ≠ 10 ∧
                columnSum g W 2 ∈ [8, 9, 15, 16, 17, 18] ∧
                (columnSum g W 2 = 9 →
                  carry (columnSum g W) (W - 3) = 0) ∧
                columnSum e L 2 ∈ [14, 15, 16, 17]) ∨
              (columnSum g W 2 = 10 ∧
                ∃ (sp : Nat → Nat) (A : Nat),
                  Canonical (orbit 196 (t - 6)) sp A ∧
                  (
                    let sq := columnSum sp A
                    let fq := columnSum f K
                    let rq := columnSum r R
                    8 ≤ W ∧ nextColumns (columnSum g W) W 3 = 9 ∧
                      columnSum g W 3 = 8 ∧
                      K = A ∧ R = A + 1 ∧ W = A + 2 ∧
                      carry sq A = 0 ∧ carry fq K = 1 ∧ carry rq R = 1 ∧
                      sq 0 = 9 ∧ sq 1 = 9 ∧ carry sq (A - 2) = 0 ∧
                      rq 3 = 7 ∧ carry rq (R - 3) = 0 ∧
                      ((7 ≤ A ∧ fq 2 = 1 ∧ sq 2 = 0 ∧ carry sq (A - 3) = 1 ∧
                        ((sq 3 = 13 ∧ carry sq (A - 4) = 0 ∧
                            fq 3 = 6 ∧ carry fq (K - 3) = 0) ∨
                         (sq 3 = 17 ∧ carry sq (A - 4) = 1 ∧
                            fq 3 = 15 ∧ carry fq (K - 3) = 1))) ∨
                       (6 ≤ A ∧ fq 2 = 10 ∧ sq 2 = 5 ∧ carry sq (A - 3) = 0 ∧
                        ((sq 3 = 3 ∧ carry sq (A - 4) = 0 ∧
                            fq 3 = 6 ∧ carry fq (K - 3) = 0) ∨
                         (sq 3 = 7 ∧ carry sq (A - 4) = 1 ∧
                            fq 3 = 15 ∧ carry fq (K - 3) = 1))))
                  ) ∧
                  (columnSum sp A 2 = 0 → columnSum sp A 3 = 17 →
                    ∃ (a0 a1 a2 : Nat → Nat) (V0 W0 X0 : Nat),
                      Canonical (orbit 196 ((t - 6) - 3)) a0 V0 ∧
                      Canonical (orbit 196 ((t - 6) - 2)) a1 W0 ∧
                      Canonical (orbit 196 ((t - 6) - 1)) a2 X0 ∧
                      W0 = nextWidth (columnSum a0 V0) V0 ∧
                      (∀ i, i < W0 →
                        columnSum a1 W0 i = nextColumns (columnSum a0 V0) V0 i) ∧
                      X0 = nextWidth (columnSum a1 W0) W0 ∧
                      (∀ i, i < X0 →
                        columnSum a2 X0 i = nextColumns (columnSum a1 W0) W0 i) ∧
                      A = nextWidth (columnSum a2 X0) X0 ∧
                      (∀ i, i < A →
                        columnSum sp A i = nextColumns (columnSum a2 X0) X0 i) ∧
                      W0 = V0 + carry (columnSum a0 V0) V0 ∧
                      carry (columnSum a2 X0) X0 = 0 ∧ A = X0 ∧ 8 ≤ X0 ∧
                      columnSum a2 X0 0 = 4 ∧ columnSum a2 X0 1 = 9 ∧
                      columnSum a2 X0 2 = 10 ∧ columnSum a2 X0 3 = 8 ∧
                      carry (columnSum a2 X0) (X0 - 2) = 1 ∧
                      carry (columnSum a2 X0) (X0 - 3) = 0 ∧
                      carry (columnSum a2 X0) (X0 - 4) = 0 ∧
                      ((carry (columnSum a1 W0) W0 = 0 ∧ X0 = W0 ∧ 9 ≤ W0 ∧
                         columnSum a1 W0 0 = 2 ∧ columnSum a1 W0 1 = 4 ∧
                         columnSum a1 W0 2 = 15 ∧ columnSum a1 W0 3 = 3 ∧
                         carry (columnSum a1 W0) (W0 - 1) = 0 ∧
                         carry (columnSum a1 W0) (W0 - 2) = 1 ∧
                         carry (columnSum a1 W0) (W0 - 3) = 0 ∧
                         carry (columnSum a1 W0) (W0 - 4) = 1) ∨
                       (carry (columnSum a1 W0) W0 = 1 ∧ X0 = W0 + 1 ∧ 10 ≤ W0 ∧ 11 ≤ W0 ∧
                         columnSum a1 W0 0 = 13 ∧
                         ∃ a b c : Nat, a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧
                           columnSum a1 W0 1 = 5 + 9 * a ∧
                           columnSum a1 W0 2 = 5 + 9 * b ∧
                           columnSum a1 W0 3 = 3 + 9 * c ∧
                           carry (columnSum a1 W0) (W0 - 1) = a ∧
                           carry (columnSum a1 W0) (W0 - 2) = b ∧
                           carry (columnSum a1 W0) (W0 - 3) = c ∧
                           1 ≤ b + c ∧ (a = 1 → b = 1 ∧ c = 1) ∧
                           (a = 0 ∧ b = 1 → 12 ≤ W0)))
                  ))))))

#print axioms P196.Actual196NongrowthAdjacency.OneNinePriorElevenThirdResidual.first_hit_same_tuple_prior_eleven_third_residual
