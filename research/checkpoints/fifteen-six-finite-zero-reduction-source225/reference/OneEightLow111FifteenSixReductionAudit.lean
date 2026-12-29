import OneEightLow111FifteenSixReduction

namespace P196.Research.OneEightLow111FifteenSixReductionLiteralAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneEightLow111FifteenSixReduction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_same_matched_nine_low011_finite_high_exit
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : ((i < W) ∧
    ((((P i) = (9 + (9 * (carry P (W - i))))) ∧
    ((carry P (i + 1)) = (carry P (W - i)))) ∧
    (((U i) = 9) ∧
    (((nextColumns U L i) = 9) ∧
    (((nextColumns (nextColumns U L) L i) = 0) ∧
    (((carry U i) = 0) ∧
    (((carry (nextColumns U L) i) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) i) = 1) ∧
    (((carry U (L - (i + 1))) = 1) ∧
    ((carry (nextColumns U L) (L - (i + 1))) = 1))))))))))) :
    (((i < W) ∧
    ((((P i) = (9 + (9 * (carry P (W - i))))) ∧
    ((carry P (i + 1)) = (carry P (W - i)))) ∧
    (((U i) = 9) ∧
    (((nextColumns U L i) = 9) ∧
    (((nextColumns (nextColumns U L) L i) = 0) ∧
    (((carry U i) = 0) ∧
    (((carry (nextColumns U L) i) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) i) = 1) ∧
    (((carry U (L - (i + 1))) = 1) ∧
    ((carry (nextColumns U L) (L - (i + 1))) = 1)))))))))) ∧
    ((((nextColumns (nextColumns (nextColumns U L) L) L i) = 1) ∧
    ((((i + 1) < W) ∧
    (((((P (i + 1)) = (0 + (9 * (carry P (W - (i + 1)))))) ∧
    ((carry P ((i + 1) + 1)) = (carry P (W - (i + 1))))) ∨
    (((P (i + 1)) = (9 + (9 * (carry P (W - (i + 1)))))) ∧
    ((carry P ((i + 1) + 1)) = (carry P (W - (i + 1)))))) ∧
    (((U (i + 1)) = 9) ∧
    (((nextColumns U L (i + 1)) = 9) ∧
    (((nextColumns (nextColumns U L) L (i + 1)) = 0) ∧
    (((carry U (i + 1)) = 0) ∧
    (((carry (nextColumns U L) (i + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (i + 1)) = 0) ∧
    (((carry U (L - ((i + 1) + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - ((i + 1) + 1))) = 1) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L (i + 1)) = (carry (nextColumns (nextColumns U L) L) (L - ((i + 1) + 1)))) ∧
    ((carry (nextColumns (nextColumns U L) L) (L - ((i + 1) + 1))) ≤ 1)))))))))))) ∧
    ((((P (i + 1)) = (0 + (9 * (carry P (W - (i + 1)))))) ∧
    ((carry P ((i + 1) + 1)) = (carry P (W - (i + 1))))) ∧
    (∃ literalQ6_16, (((i + 1) ≤ literalQ6_16) ∧
    (((literalQ6_16 + 2) < W) ∧
    ((∀ literalQ6_17, (((i + 1) ≤ literalQ6_17) →
    ((literalQ6_17 ≤ literalQ6_16) →
    ((literalQ6_17 < W) ∧
    (((((P literalQ6_17) = (0 + (9 * (carry P (W - literalQ6_17))))) ∧
    ((carry P (literalQ6_17 + 1)) = (carry P (W - literalQ6_17)))) ∨
    (((P literalQ6_17) = (9 + (9 * (carry P (W - literalQ6_17))))) ∧
    ((carry P (literalQ6_17 + 1)) = (carry P (W - literalQ6_17))))) ∧
    (((U literalQ6_17) = 9) ∧
    (((nextColumns U L literalQ6_17) = 9) ∧
    (((nextColumns (nextColumns U L) L literalQ6_17) = 0) ∧
    (((carry U literalQ6_17) = 0) ∧
    (((carry (nextColumns U L) literalQ6_17) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) literalQ6_17) = 0) ∧
    (((carry U (L - (literalQ6_17 + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - (literalQ6_17 + 1))) = 1) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L literalQ6_17) = (carry (nextColumns (nextColumns U L) L) (L - (literalQ6_17 + 1)))) ∧
    ((carry (nextColumns (nextColumns U L) L) (L - (literalQ6_17 + 1))) ≤ 1))))))))))))))) ∧
    ((∀ literalQ6_18, (((i + 1) ≤ literalQ6_18) →
    ((literalQ6_18 < literalQ6_16) →
    ((((((P literalQ6_18) = (0 + (9 * (carry P (W - literalQ6_18))))) ∧
    ((carry P (literalQ6_18 + 1)) = (carry P (W - literalQ6_18)))) ∧
    (((P (literalQ6_18 + 1)) = (9 + (9 * (carry P (W - (literalQ6_18 + 1)))))) ∧
    ((carry P ((literalQ6_18 + 1) + 1)) = (carry P (W - (literalQ6_18 + 1)))))) ∨
    ((((P literalQ6_18) = (9 + (9 * (carry P (W - literalQ6_18))))) ∧
    ((carry P (literalQ6_18 + 1)) = (carry P (W - literalQ6_18)))) ∧
    (((P (literalQ6_18 + 1)) = (0 + (9 * (carry P (W - (literalQ6_18 + 1)))))) ∧
    ((carry P ((literalQ6_18 + 1) + 1)) = (carry P (W - (literalQ6_18 + 1))))))) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L literalQ6_18) = 0))))) ∧
    ((((P literalQ6_16) = (9 + (9 * (carry P (W - literalQ6_16))))) ∧
    ((carry P (literalQ6_16 + 1)) = (carry P (W - literalQ6_16)))) ∧
    (((((literalQ6_16 + 1) + 1) < W) ∧
    (∃ literalQ6_19, ((5 ≤ literalQ6_19) ∧
    ((literalQ6_19 ≤ 9) ∧
    ((((P (literalQ6_16 + 1)) = (literalQ6_19 + (9 * (carry P (W - (literalQ6_16 + 1)))))) ∧
    ((carry P ((literalQ6_16 + 1) + 1)) = (carry P (W - (literalQ6_16 + 1))))) ∧
    (((U (literalQ6_16 + 1)) = (9 + literalQ6_19)) ∧
    (((carry U (literalQ6_16 + 1)) = 0) ∧
    (((carry (nextColumns U L) (literalQ6_16 + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (literalQ6_16 + 1)) = 0) ∧
    (((carry U (L - (literalQ6_16 + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - (literalQ6_16 + 1))) = 1) ∧
    (((carry U (L - ((literalQ6_16 + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns U L) (L - ((literalQ6_16 + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (L - ((literalQ6_16 + 1) + 1))) ≤ 1) ∧
    ((((nextColumns U L (literalQ6_16 + 1)) + 20) = ((2 * (U (literalQ6_16 + 1))) + (carry U (L - ((literalQ6_16 + 1) + 1))))) ∧
    (((nextColumns (nextColumns U L) L (literalQ6_16 + 1)) = ((((nextColumns U L (literalQ6_16 + 1)) + 1) % 10) + (((nextColumns U L (literalQ6_16 + 1)) + (carry (nextColumns U L) (L - ((literalQ6_16 + 1) + 1)))) % 10))) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L (literalQ6_16 + 1)) = (((nextColumns (nextColumns U L) L (literalQ6_16 + 1)) % 10) + (((nextColumns (nextColumns U L) L (literalQ6_16 + 1)) + (carry (nextColumns (nextColumns U L) L) (L - ((literalQ6_16 + 1) + 1)))) % 10))) ∧
    (((((U (literalQ6_16 + 1)) + (carry U (L - ((literalQ6_16 + 1) + 1)))) / 10) = 1) ∧
    ((((nextColumns U L (literalQ6_16 + 1)) + (carry (nextColumns U L) (L - ((literalQ6_16 + 1) + 1)))) / 10) = 1))))))))))))))))))) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L literalQ6_16) = (((nextColumns (nextColumns U L) L (literalQ6_16 + 1)) + (carry (nextColumns (nextColumns U L) L) (L - ((literalQ6_16 + 1) + 1)))) / 10)))))))))))) ∨
    (((((i + 1) + 1) < W) ∧
    (∃ literalQ6_20, ((5 ≤ literalQ6_20) ∧
    ((literalQ6_20 ≤ 9) ∧
    ((((P (i + 1)) = (literalQ6_20 + (9 * (carry P (W - (i + 1)))))) ∧
    ((carry P ((i + 1) + 1)) = (carry P (W - (i + 1))))) ∧
    (((U (i + 1)) = (9 + literalQ6_20)) ∧
    (((carry U (i + 1)) = 0) ∧
    (((carry (nextColumns U L) (i + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (i + 1)) = 0) ∧
    (((carry U (L - (i + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - (i + 1))) = 1) ∧
    (((carry U (L - ((i + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns U L) (L - ((i + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (L - ((i + 1) + 1))) ≤ 1) ∧
    ((((nextColumns U L (i + 1)) + 20) = ((2 * (U (i + 1))) + (carry U (L - ((i + 1) + 1))))) ∧
    (((nextColumns (nextColumns U L) L (i + 1)) = ((((nextColumns U L (i + 1)) + 1) % 10) + (((nextColumns U L (i + 1)) + (carry (nextColumns U L) (L - ((i + 1) + 1)))) % 10))) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L (i + 1)) = (((nextColumns (nextColumns U L) L (i + 1)) % 10) + (((nextColumns (nextColumns U L) L (i + 1)) + (carry (nextColumns (nextColumns U L) L) (L - ((i + 1) + 1)))) % 10))) ∧
    (((((U (i + 1)) + (carry U (L - ((i + 1) + 1)))) / 10) = 1) ∧
    ((((nextColumns U L (i + 1)) + (carry (nextColumns U L) (L - ((i + 1) + 1)))) / 10) = 1))))))))))))))))))) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L i) = (1 + (((nextColumns (nextColumns U L) L (i + 1)) + (carry (nextColumns (nextColumns U L) L) (L - ((i + 1) + 1)))) / 10)))))) :=
  same_matched_nine_low011_finite_high_exit
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state

theorem literal_same_matched_six_fifteen_current_six_reduction
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (entry : ((i < W) ∧
    ((((P i) = (6 + (9 * (carry P (W - i))))) ∧
    ((carry P (i + 1)) = (carry P (W - i)))) ∧
    (((U i) = 15) ∧
    (((carry U i) = 0) ∧
    (((carry (nextColumns U L) i) = 1) ∧
    ((carry (nextColumns (nextColumns U L) L) i) = 1)))))))
    (qSix : nextColumns (nextColumns (nextColumns U L) L) L i=6) :
    (((nextColumns U L i) = 10) ∧
    (((nextColumns (nextColumns U L) L i) = 2) ∧
    (((carry U (L - (i + 1))) = 0) ∧
    (((carry (nextColumns U L) (L - (i + 1))) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (L - (i + 1))) = 1) ∧
    (((i + 1) < W) ∧
    (∃ literalQ6_21, ((literalQ6_21 ≤ 2) ∧
    ((((P (i + 1)) = (literalQ6_21 + (9 * (carry P (W - (i + 1)))))) ∧
    ((carry P ((i + 1) + 1)) = (carry P (W - (i + 1))))) ∧
    (((U (i + 1)) = (6 + literalQ6_21)) ∧
    (((carry U (i + 1)) = 1) ∧
    (((carry (nextColumns U L) (i + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (i + 1)) = 0) ∧
    (((carry U (L - ((i + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns U L) (L - ((i + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (L - ((i + 1) + 1))) ≤ 1) ∧
    (((nextColumns U L (i + 1)) = ((((U (i + 1)) + 1) % 10) + (((U (i + 1)) + (carry U (L - ((i + 1) + 1)))) % 10))) ∧
    (((nextColumns (nextColumns U L) L (i + 1)) = ((((nextColumns U L (i + 1)) + 1) % 10) + (((nextColumns U L (i + 1)) + (carry (nextColumns U L) (L - ((i + 1) + 1)))) % 10))) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L (i + 1)) = (((nextColumns (nextColumns U L) L (i + 1)) % 10) + (((nextColumns (nextColumns U L) L (i + 1)) + (carry (nextColumns (nextColumns U L) L) (L - ((i + 1) + 1)))) % 10))) ∧
    (((((U (i + 1)) + (carry U (L - ((i + 1) + 1)))) / 10) = 0) ∧
    (((((nextColumns U L (i + 1)) + (carry (nextColumns U L) (L - ((i + 1) + 1)))) / 10) = 1) ∧
    (((((nextColumns (nextColumns U L) L (i + 1)) + (carry (nextColumns (nextColumns U L) L) (L - ((i + 1) + 1)))) / 10) = 1) ∧
    ((literalQ6_21 = 0) →
    ((((U (i + 1)) = 6) ∧
    (((nextColumns U L (i + 1)) = 14) ∧
    (((nextColumns (nextColumns U L) L (i + 1)) = 10) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L (i + 1)) = 0) ∧
    (((carry U (L - ((i + 1) + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - ((i + 1) + 1))) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (L - ((i + 1) + 1))) = 0) ∧
    (((((i + 1) + 1) < W) ∧
    ((((P ((i + 1) + 1)) = (9 + (9 * (carry P (W - ((i + 1) + 1)))))) ∧
    ((carry P (((i + 1) + 1) + 1)) = (carry P (W - ((i + 1) + 1))))) ∧
    (((U ((i + 1) + 1)) = 9) ∧
    (((nextColumns U L ((i + 1) + 1)) = 9) ∧
    (((nextColumns (nextColumns U L) L ((i + 1) + 1)) = 0) ∧
    (((carry U ((i + 1) + 1)) = 0) ∧
    (((carry (nextColumns U L) ((i + 1) + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) ((i + 1) + 1)) = 1) ∧
    (((carry U (L - (((i + 1) + 1) + 1))) = 1) ∧
    ((carry (nextColumns U L) (L - (((i + 1) + 1) + 1))) = 1)))))))))) ∧
    ((((nextColumns (nextColumns (nextColumns U L) L) L ((i + 1) + 1)) = 1) ∧
    ((((((i + 1) + 1) + 1) < W) ∧
    (((((P (((i + 1) + 1) + 1)) = (0 + (9 * (carry P (W - (((i + 1) + 1) + 1)))))) ∧
    ((carry P ((((i + 1) + 1) + 1) + 1)) = (carry P (W - (((i + 1) + 1) + 1))))) ∨
    (((P (((i + 1) + 1) + 1)) = (9 + (9 * (carry P (W - (((i + 1) + 1) + 1)))))) ∧
    ((carry P ((((i + 1) + 1) + 1) + 1)) = (carry P (W - (((i + 1) + 1) + 1)))))) ∧
    (((U (((i + 1) + 1) + 1)) = 9) ∧
    (((nextColumns U L (((i + 1) + 1) + 1)) = 9) ∧
    (((nextColumns (nextColumns U L) L (((i + 1) + 1) + 1)) = 0) ∧
    (((carry U (((i + 1) + 1) + 1)) = 0) ∧
    (((carry (nextColumns U L) (((i + 1) + 1) + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (((i + 1) + 1) + 1)) = 0) ∧
    (((carry U (L - ((((i + 1) + 1) + 1) + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - ((((i + 1) + 1) + 1) + 1))) = 1) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L (((i + 1) + 1) + 1)) = (carry (nextColumns (nextColumns U L) L) (L - ((((i + 1) + 1) + 1) + 1)))) ∧
    ((carry (nextColumns (nextColumns U L) L) (L - ((((i + 1) + 1) + 1) + 1))) ≤ 1)))))))))))) ∧
    ((((P (((i + 1) + 1) + 1)) = (0 + (9 * (carry P (W - (((i + 1) + 1) + 1)))))) ∧
    ((carry P ((((i + 1) + 1) + 1) + 1)) = (carry P (W - (((i + 1) + 1) + 1))))) ∧
    (∃ literalQ6_22, (((((i + 1) + 1) + 1) ≤ literalQ6_22) ∧
    (((literalQ6_22 + 2) < W) ∧
    ((∀ literalQ6_23, (((((i + 1) + 1) + 1) ≤ literalQ6_23) →
    ((literalQ6_23 ≤ literalQ6_22) →
    ((literalQ6_23 < W) ∧
    (((((P literalQ6_23) = (0 + (9 * (carry P (W - literalQ6_23))))) ∧
    ((carry P (literalQ6_23 + 1)) = (carry P (W - literalQ6_23)))) ∨
    (((P literalQ6_23) = (9 + (9 * (carry P (W - literalQ6_23))))) ∧
    ((carry P (literalQ6_23 + 1)) = (carry P (W - literalQ6_23))))) ∧
    (((U literalQ6_23) = 9) ∧
    (((nextColumns U L literalQ6_23) = 9) ∧
    (((nextColumns (nextColumns U L) L literalQ6_23) = 0) ∧
    (((carry U literalQ6_23) = 0) ∧
    (((carry (nextColumns U L) literalQ6_23) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) literalQ6_23) = 0) ∧
    (((carry U (L - (literalQ6_23 + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - (literalQ6_23 + 1))) = 1) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L literalQ6_23) = (carry (nextColumns (nextColumns U L) L) (L - (literalQ6_23 + 1)))) ∧
    ((carry (nextColumns (nextColumns U L) L) (L - (literalQ6_23 + 1))) ≤ 1))))))))))))))) ∧
    ((∀ literalQ6_24, (((((i + 1) + 1) + 1) ≤ literalQ6_24) →
    ((literalQ6_24 < literalQ6_22) →
    ((((((P literalQ6_24) = (0 + (9 * (carry P (W - literalQ6_24))))) ∧
    ((carry P (literalQ6_24 + 1)) = (carry P (W - literalQ6_24)))) ∧
    (((P (literalQ6_24 + 1)) = (9 + (9 * (carry P (W - (literalQ6_24 + 1)))))) ∧
    ((carry P ((literalQ6_24 + 1) + 1)) = (carry P (W - (literalQ6_24 + 1)))))) ∨
    ((((P literalQ6_24) = (9 + (9 * (carry P (W - literalQ6_24))))) ∧
    ((carry P (literalQ6_24 + 1)) = (carry P (W - literalQ6_24)))) ∧
    (((P (literalQ6_24 + 1)) = (0 + (9 * (carry P (W - (literalQ6_24 + 1)))))) ∧
    ((carry P ((literalQ6_24 + 1) + 1)) = (carry P (W - (literalQ6_24 + 1))))))) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L literalQ6_24) = 0))))) ∧
    ((((P literalQ6_22) = (9 + (9 * (carry P (W - literalQ6_22))))) ∧
    ((carry P (literalQ6_22 + 1)) = (carry P (W - literalQ6_22)))) ∧
    (((((literalQ6_22 + 1) + 1) < W) ∧
    (∃ literalQ6_25, ((5 ≤ literalQ6_25) ∧
    ((literalQ6_25 ≤ 9) ∧
    ((((P (literalQ6_22 + 1)) = (literalQ6_25 + (9 * (carry P (W - (literalQ6_22 + 1)))))) ∧
    ((carry P ((literalQ6_22 + 1) + 1)) = (carry P (W - (literalQ6_22 + 1))))) ∧
    (((U (literalQ6_22 + 1)) = (9 + literalQ6_25)) ∧
    (((carry U (literalQ6_22 + 1)) = 0) ∧
    (((carry (nextColumns U L) (literalQ6_22 + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (literalQ6_22 + 1)) = 0) ∧
    (((carry U (L - (literalQ6_22 + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - (literalQ6_22 + 1))) = 1) ∧
    (((carry U (L - ((literalQ6_22 + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns U L) (L - ((literalQ6_22 + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (L - ((literalQ6_22 + 1) + 1))) ≤ 1) ∧
    ((((nextColumns U L (literalQ6_22 + 1)) + 20) = ((2 * (U (literalQ6_22 + 1))) + (carry U (L - ((literalQ6_22 + 1) + 1))))) ∧
    (((nextColumns (nextColumns U L) L (literalQ6_22 + 1)) = ((((nextColumns U L (literalQ6_22 + 1)) + 1) % 10) + (((nextColumns U L (literalQ6_22 + 1)) + (carry (nextColumns U L) (L - ((literalQ6_22 + 1) + 1)))) % 10))) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L (literalQ6_22 + 1)) = (((nextColumns (nextColumns U L) L (literalQ6_22 + 1)) % 10) + (((nextColumns (nextColumns U L) L (literalQ6_22 + 1)) + (carry (nextColumns (nextColumns U L) L) (L - ((literalQ6_22 + 1) + 1)))) % 10))) ∧
    (((((U (literalQ6_22 + 1)) + (carry U (L - ((literalQ6_22 + 1) + 1)))) / 10) = 1) ∧
    ((((nextColumns U L (literalQ6_22 + 1)) + (carry (nextColumns U L) (L - ((literalQ6_22 + 1) + 1)))) / 10) = 1))))))))))))))))))) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L literalQ6_22) = (((nextColumns (nextColumns U L) L (literalQ6_22 + 1)) + (carry (nextColumns (nextColumns U L) L) (L - ((literalQ6_22 + 1) + 1)))) / 10)))))))))))) ∨
    (((((((i + 1) + 1) + 1) + 1) < W) ∧
    (∃ literalQ6_26, ((5 ≤ literalQ6_26) ∧
    ((literalQ6_26 ≤ 9) ∧
    ((((P (((i + 1) + 1) + 1)) = (literalQ6_26 + (9 * (carry P (W - (((i + 1) + 1) + 1)))))) ∧
    ((carry P ((((i + 1) + 1) + 1) + 1)) = (carry P (W - (((i + 1) + 1) + 1))))) ∧
    (((U (((i + 1) + 1) + 1)) = (9 + literalQ6_26)) ∧
    (((carry U (((i + 1) + 1) + 1)) = 0) ∧
    (((carry (nextColumns U L) (((i + 1) + 1) + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (((i + 1) + 1) + 1)) = 0) ∧
    (((carry U (L - (((i + 1) + 1) + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - (((i + 1) + 1) + 1))) = 1) ∧
    (((carry U (L - ((((i + 1) + 1) + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns U L) (L - ((((i + 1) + 1) + 1) + 1))) ≤ 1) ∧
    (((carry (nextColumns (nextColumns U L) L) (L - ((((i + 1) + 1) + 1) + 1))) ≤ 1) ∧
    ((((nextColumns U L (((i + 1) + 1) + 1)) + 20) = ((2 * (U (((i + 1) + 1) + 1))) + (carry U (L - ((((i + 1) + 1) + 1) + 1))))) ∧
    (((nextColumns (nextColumns U L) L (((i + 1) + 1) + 1)) = ((((nextColumns U L (((i + 1) + 1) + 1)) + 1) % 10) + (((nextColumns U L (((i + 1) + 1) + 1)) + (carry (nextColumns U L) (L - ((((i + 1) + 1) + 1) + 1)))) % 10))) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L (((i + 1) + 1) + 1)) = (((nextColumns (nextColumns U L) L (((i + 1) + 1) + 1)) % 10) + (((nextColumns (nextColumns U L) L (((i + 1) + 1) + 1)) + (carry (nextColumns (nextColumns U L) L) (L - ((((i + 1) + 1) + 1) + 1)))) % 10))) ∧
    (((((U (((i + 1) + 1) + 1)) + (carry U (L - ((((i + 1) + 1) + 1) + 1)))) / 10) = 1) ∧
    ((((nextColumns U L (((i + 1) + 1) + 1)) + (carry (nextColumns U L) (L - ((((i + 1) + 1) + 1) + 1)))) / 10) = 1))))))))))))))))))) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L ((i + 1) + 1)) = (1 + (((nextColumns (nextColumns U L) L (((i + 1) + 1) + 1)) + (carry (nextColumns (nextColumns U L) L) (L - ((((i + 1) + 1) + 1) + 1)))) / 10))))))))))))) ∨
    (((U (i + 1)) = 6) ∧
    (((nextColumns U L (i + 1)) = 14) ∧
    (((nextColumns (nextColumns U L) L (i + 1)) = 9) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L (i + 1)) = 9) ∧
    (((carry U (L - ((i + 1) + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - ((i + 1) + 1))) = 0) ∧
    (((carry (nextColumns (nextColumns U L) L) (L - ((i + 1) + 1))) = 1) ∧
    (((((i + 1) + 1) + 1) < W) ∧
    ((((P ((i + 1) + 1)) = (9 + (9 * (carry P (W - ((i + 1) + 1)))))) ∧
    ((carry P (((i + 1) + 1) + 1)) = (carry P (W - ((i + 1) + 1))))) ∧
    (((U ((i + 1) + 1)) = 9) ∧
    (((nextColumns U L ((i + 1) + 1)) = 9) ∧
    (((nextColumns (nextColumns U L) L ((i + 1) + 1)) = 9) ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L ((i + 1) + 1)) = 9) ∧
    (((carry U ((i + 1) + 1)) = 0) ∧
    (((carry (nextColumns U L) ((i + 1) + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns U L) L) ((i + 1) + 1)) = 0) ∧
    (((carry U (L - (((i + 1) + 1) + 1))) = 1) ∧
    (((carry (nextColumns U L) (L - (((i + 1) + 1) + 1))) = 0) ∧
    ((carry (nextColumns (nextColumns U L) L) (L - (((i + 1) + 1) + 1))) = 1))))))))))))))))))))))))))))))))))))))))))) :=
  same_matched_six_fifteen_current_six_reduction
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR entry qSix

#check literal_same_matched_nine_low011_finite_high_exit
#print axioms literal_same_matched_nine_low011_finite_high_exit

#check literal_same_matched_six_fifteen_current_six_reduction
#print axioms literal_same_matched_six_fifteen_current_six_reduction

end P196.Research.OneEightLow111FifteenSixReductionLiteralAudit
