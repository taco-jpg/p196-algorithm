import P196.Actual196NongrowthAdjacency.OneNinePriorElevenCorrelatedThirds

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Direct196Nongrowth
open Direct196Nongrowth.FirstHitReduction
open Direct196Nongrowth.StrongEntryFrontier
open Direct196Nongrowth.OneNineClockFrontier

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000
set_option maxHeartbeats 1000000

#check (P196.Actual196NongrowthAdjacency.OneNinePriorElevenCorrelatedThirds.first_hit_same_tuple_prior_eleven_correlated_thirds :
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
                columnSum e L 2 ∈ [14, 15, 16, 17] ∧
                (columnSum f K 2, columnSum r R 2, columnSum g W 2) ∈
                  ([(0,9,8), (0,9,9), (6,15,15), (7,16,16), (8,17,17), (9,8,17), (9,9,8), (9,9,9), (15,15,15), (16,16,16), (17,17,17), (18,18,18)] : List (Nat × Nat × Nat)) ∧
                (columnSum f K 2 = 9 →
                  columnSum r R 2 = 8 + carry (columnSum f K) (K - 3)) ∧
                (columnSum r R 2 = 9 →
                  columnSum g W 2 = 8 + carry (columnSum r R) (R - 3))) ∨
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
                           (a = 0 ∧ b = 1 → 12 ≤ W0) ∧
                           (∃ (deepF : Nat → Nat) (LF : Nat) (deepG : Nat → Nat) (LG : Nat),
      Canonical (orbit 196 ((t - 6) - 5)) deepF LF ∧
      Canonical (orbit 196 ((t - 6) - 4)) deepG LG ∧
      (step (orbit 196 ((t - 6) - 5)) = orbit 196 ((t - 6) - 4) ∧
        step (orbit 196 ((t - 6) - 4)) = orbit 196 ((t - 6) - 3) ∧
        step (orbit 196 ((t - 6) - 3)) = orbit 196 ((t - 6) - 2)) ∧
      LG = nextWidth (columnSum deepF LF) LF ∧
      (∀ i, i < LG → columnSum deepG LG i =
        nextColumns (columnSum deepF LF) LF i) ∧
      V0 = nextWidth (columnSum deepG LG) LG ∧
      (∀ i, i < V0 → columnSum a0 V0 i =
        nextColumns (columnSum deepG LG) LG i) ∧
      W0 = nextWidth (columnSum a0 V0) V0 ∧
      (∀ i, i < W0 → columnSum a1 W0 i =
        nextColumns (columnSum a0 V0) V0 i) ∧
      V0 = W0 ∧
      (7 ≤ V0 ∧ carry (columnSum a0 V0) V0 = 0 ∧ nextWidth (columnSum a0 V0) V0 = V0 ∧
      (columnSum a0 V0) 0 = 6 ∧ (columnSum a0 V0) 1 = 12 + 5 * a ∧ (columnSum a0 V0) 2 + 10 * a = 12 + 4 * b ∧
      (columnSum a0 V0) 3 = 1 + 10 * b + (4 + a) * c ∧
      carry (columnSum a0 V0) 1 = 0 ∧ carry (columnSum a0 V0) 2 = 1 ∧ carry (columnSum a0 V0) 3 + a = 1 ∧ carry (columnSum a0 V0) 4 = b ∧
      carry (columnSum a0 V0) (V0 - 1) = 1 ∧ carry (columnSum a0 V0) (V0 - 2) + a = 1 ∧
      carry (columnSum a0 V0) (V0 - 3) = b ∧ carry (columnSum a0 V0) (V0 - 4) = (a + c) % 2 ∧
      (V0 = 7 → a = 1 ∧ c = 1) ∧ (V0 = 8 → b = (a + c) % 2)) ∧
      ((carry (columnSum deepF LF) LF = 1 ∧ carry (columnSum deepG LG) LG = 0 ∧ LG = LF + 1 ∧ V0 = LG) ∨
       (carry (columnSum deepF LF) LF = 0 ∧ carry (columnSum deepG LG) LG = 1 ∧ LG = LF ∧ V0 = LG + 1)) ∧
      (a = 1 → carry (columnSum deepF LF) LF = 1 ∧ carry (columnSum deepG LG) LG = 0) ∧
      (carry (columnSum deepG LG) LG = 1 →
        a = 0 ∧ b = 0 ∧ c = 1 ∧
        9 ≤ LF ∧ LG = LF ∧ V0 = LF + 1 ∧ W0 = LF + 1 ∧
        ∃ epsilon z : Nat, epsilon ≤ 1 ∧ z ≤ 1 ∧ z ≤ epsilon ∧
          columnSum deepG LG 0 = 15 ∧
          columnSum deepG LG 1 = 6 + 9 * epsilon ∧
          columnSum deepG LG 2 = 15 ∧ columnSum deepG LG 3 = 9 ∧
          carry (columnSum deepG LG) 1 = 1 ∧
          carry (columnSum deepG LG) 2 = epsilon ∧
          carry (columnSum deepG LG) 3 = 1 ∧
          carry (columnSum deepG LG) 4 = 1 ∧
          carry (columnSum deepG LG) (LG - 1) = epsilon ∧
          carry (columnSum deepG LG) (LG - 2) = 1 ∧
          carry (columnSum deepG LG) (LG - 3) = 0 ∧
          carry (columnSum deepG LG) (LG - 4) = 0 ∧
          columnSum deepF LF 0 = 7 ∧
          columnSum deepF LF 1 = 13 + 4 * epsilon ∧
          columnSum deepF LF 2 = 7 + 10 * epsilon ∧
          columnSum deepF LF 3 = 4 + 5 * z ∧
          carry (columnSum deepF LF) 1 = 0 ∧
          carry (columnSum deepF LF) 2 = 1 ∧
          carry (columnSum deepF LF) 3 = epsilon ∧
          carry (columnSum deepF LF) 4 = z ∧
          carry (columnSum deepF LF) (LF - 1) = 1 ∧
          carry (columnSum deepF LF) (LF - 2) = epsilon ∧
          carry (columnSum deepF LF) (LF - 3) = 0 ∧
          carry (columnSum deepF LF) (LF - 4) + epsilon = 1))))
                  ))))))

#print axioms P196.Actual196NongrowthAdjacency.OneNinePriorElevenCorrelatedThirds.first_hit_same_tuple_prior_eleven_correlated_thirds
