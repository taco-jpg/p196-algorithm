import OneEightLow111SmallSevenLowerFour

namespace P196.Research.OneEightLow111SmallSevenLowerFourAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneEightLow111SmallSevenLowerFour
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_same_small_seven_low011_lower_four
    (P : (Nat → Nat))
    (U : (Nat → Nat))
    (W : Nat)
    (L : Nat)
    (i : Nat)
    (base : Nat)
    (hP : ((Admissible W) P))
    (hU : ((Admissible L) U))
    (hT : ((Admissible L) ((nextColumns U) L)))
    (hR : ((Admissible L) ((nextColumns ((nextColumns U) L)) L)))
    (hLW : (L = (W + 1)))
    (hGrowP : (((carry P) W) = 1))
    (hPU : (∀ _bound0, ((_bound0 < (W + 1)) → ((((nextColumns P) W) _bound0) = (U _bound0)))))
    (hP0 : ((P 0) = 10))
    (hcU : (((carry U) L) = 0))
    (hcT : (((carry ((nextColumns U) L)) L) = 0))
    (hcR : (((carry ((nextColumns ((nextColumns U) L)) L)) L) = 0))
    (state : ((i < W) ∧ (((base = 5) ∨ (base = 6)) ∧ ((((P i) = (base + (9 * ((carry P) (W - i))))) ∧ (((carry P) (i + 1)) = ((carry P) (W - i)))) ∧ (((U i) = 7) ∧ ((((carry U) i) = 0) ∧ ((((carry ((nextColumns U) L)) i) = 1) ∧ ((((carry ((nextColumns ((nextColumns U) L)) L)) i) = 1) ∧ (((carry ((nextColumns ((nextColumns U) L)) L)) (L - i)) = 0))))))))) :
    (((i < W) ∧ (((base = 5) ∨ (base = 6)) ∧ ((((P i) = (base + (9 * ((carry P) (W - i))))) ∧ (((carry P) (i + 1)) = ((carry P) (W - i)))) ∧ (((U i) = 7) ∧ ((((carry U) i) = 0) ∧ ((((carry ((nextColumns U) L)) i) = 1) ∧ ((((carry ((nextColumns ((nextColumns U) L)) L)) i) = 1) ∧ (((carry ((nextColumns ((nextColumns U) L)) L)) (L - i)) = 0)))))))) ∧ ((base = 5) ∧ ((((i + 1) + 1) < W) ∧ (((((nextColumns U) L) i) = 14) ∧ (((((nextColumns ((nextColumns U) L)) L) i) = 9) ∧ (((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) i) = 9) ∧ ((((carry U) (L - (i + 1))) = 0) ∧ ((((carry ((nextColumns U) L)) (L - (i + 1))) = 0) ∧ ((((carry ((nextColumns ((nextColumns U) L)) L)) (L - (i + 1))) = 0) ∧ ((((P (i + 1)) = 9) ∧ ((((carry P) ((i + 1) + 1)) = 1) ∧ (((carry P) (W - (i + 1))) = 0))) ∧ (((U (i + 1)) = 4) ∧ (((((nextColumns U) L) (i + 1)) = 9) ∧ (((((nextColumns ((nextColumns U) L)) L) (i + 1)) = 9) ∧ (((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) (i + 1)) = 9) ∧ ((((carry U) (i + 1)) = 0) ∧ ((((carry ((nextColumns U) L)) (i + 1)) = 1) ∧ ((((carry ((nextColumns ((nextColumns U) L)) L)) (i + 1)) = 1) ∧ ((((carry U) (L - ((i + 1) + 1))) = 1) ∧ ((((carry ((nextColumns U) L)) (L - ((i + 1) + 1))) = 0) ∧ ((((carry ((nextColumns ((nextColumns U) L)) L)) (L - ((i + 1) + 1))) = 0) ∧ ((((carry U) ((i + 1) + 1)) = 0) ∧ ((((carry ((nextColumns U) L)) ((i + 1) + 1)) = 1) ∧ (((carry ((nextColumns ((nextColumns U) L)) L)) ((i + 1) + 1)) = 1))))))))))))))))))))))) := by
  exact same_small_seven_low011_lower_four P U W L i base hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state

#check literal_same_small_seven_low011_lower_four
#print axioms literal_same_small_seven_low011_lower_four

theorem literal_same_small_low110_seven_reduction
    (P : (Nat → Nat))
    (U : (Nat → Nat))
    (W : Nat)
    (L : Nat)
    (i : Nat)
    (hP : ((Admissible W) P))
    (hU : ((Admissible L) U))
    (hT : ((Admissible L) ((nextColumns U) L)))
    (hR : ((Admissible L) ((nextColumns ((nextColumns U) L)) L)))
    (hLW : (L = (W + 1)))
    (hGrowP : (((carry P) W) = 1))
    (hPU : (∀ _bound0, ((_bound0 < (W + 1)) → ((((nextColumns P) W) _bound0) = (U _bound0)))))
    (hP0 : ((P 0) = 10))
    (hcU : (((carry U) L) = 0))
    (hcT : (((carry ((nextColumns U) L)) L) = 0))
    (hcR : (((carry ((nextColumns ((nextColumns U) L)) L)) L) = 0))
    (state : (∃ _bound0, ((i < W) ∧ (((_bound0 = 1) ∨ (_bound0 = 2)) ∧ ((((P i) = (_bound0 + (9 * ((carry P) (W - i))))) ∧ (((carry P) (i + 1)) = ((carry P) (W - i)))) ∧ (((U i) = (6 + _bound0)) ∧ ((((carry U) i) = 1) ∧ ((((carry ((nextColumns U) L)) i) = 1) ∧ ((((carry ((nextColumns ((nextColumns U) L)) L)) i) = 0) ∧ (((_bound0 = 1) ∧ (((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) i) = 3) ∨ (((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) i) = 4) ∨ (((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) i) = 5) ∨ ((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) i) = 8))))) ∨ ((_bound0 = 2) ∧ (((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) i) = 12) ∨ (((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) i) = 13) ∨ ((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) i) = 14)))))))))))))) :
    ((∃ _bound0, (((i < W) ∧ (((_bound0 = 1) ∨ (_bound0 = 2)) ∧ ((((P i) = (_bound0 + (9 * ((carry P) (W - i))))) ∧ (((carry P) (i + 1)) = ((carry P) (W - i)))) ∧ (((U i) = (6 + _bound0)) ∧ ((((carry U) i) = 1) ∧ ((((carry ((nextColumns U) L)) i) = 1) ∧ ((((carry ((nextColumns ((nextColumns U) L)) L)) i) = 0) ∧ (((_bound0 = 1) ∧ (((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) i) = 3) ∨ (((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) i) = 4) ∨ (((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) i) = 5) ∨ ((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) i) = 8))))) ∨ ((_bound0 = 2) ∧ (((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) i) = 12) ∨ (((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) i) = 13) ∨ ((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) i) = 14)))))))))))) ∧ (((i + 1) < W) ∧ (((((carry U) (i + 1)) = 0) ∧ ((((carry ((nextColumns U) L)) (i + 1)) = 1) ∧ ((((carry ((nextColumns ((nextColumns U) L)) L)) (i + 1)) = 1) ∧ ((((carry U) (L - ((i + 1) + 1))) ≤ 1) ∧ ((((carry ((nextColumns U) L)) (L - ((i + 1) + 1))) ≤ 1) ∧ ((((carry ((nextColumns ((nextColumns U) L)) L)) (L - ((i + 1) + 1))) ≤ 1) ∧ (((((nextColumns U) L) (i + 1)) = (((U (i + 1)) % 10) + (((U (i + 1)) + ((carry U) (L - ((i + 1) + 1)))) % 10))) ∧ (((((nextColumns ((nextColumns U) L)) L) (i + 1)) = ((((((nextColumns U) L) (i + 1)) + 1) % 10) + (((((nextColumns U) L) (i + 1)) + ((carry ((nextColumns U) L)) (L - ((i + 1) + 1)))) % 10))) ∧ (((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) (i + 1)) = ((((((nextColumns ((nextColumns U) L)) L) (i + 1)) + 1) % 10) + (((((nextColumns ((nextColumns U) L)) L) (i + 1)) + ((carry ((nextColumns ((nextColumns U) L)) L)) (L - ((i + 1) + 1)))) % 10))) ∧ ((((carry U) (L - (i + 1))) = (((U (i + 1)) + ((carry U) (L - ((i + 1) + 1)))) / 10)) ∧ ((((carry ((nextColumns U) L)) (L - (i + 1))) = (((((nextColumns U) L) (i + 1)) + ((carry ((nextColumns U) L)) (L - ((i + 1) + 1)))) / 10)) ∧ (((carry ((nextColumns ((nextColumns U) L)) L)) (L - (i + 1))) = (((((nextColumns ((nextColumns U) L)) L) (i + 1)) + ((carry ((nextColumns ((nextColumns U) L)) L)) (L - ((i + 1) + 1)))) / 10))))))))))))) ∧ ((((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) i) = 3) → (∃ _bound1, ((1 ≤ _bound1) ∧ ((_bound1 ≤ 3) ∧ ((((P (i + 1)) = (_bound1 + (9 * ((carry P) (W - (i + 1)))))) ∧ (((carry P) ((i + 1) + 1)) = ((carry P) (W - (i + 1))))) ∧ ((U (i + 1)) = (_bound0 + _bound1))))))) ∧ ((((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) i) = 4) → (∃ _bound2, ((3 ≤ _bound2) ∧ ((_bound2 ≤ 6) ∧ ((((P (i + 1)) = (_bound2 + (9 * ((carry P) (W - (i + 1)))))) ∧ (((carry P) ((i + 1) + 1)) = ((carry P) (W - (i + 1))))) ∧ ((U (i + 1)) = (_bound0 + _bound2))))))) ∧ ((((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) i) = 5) → (∃ _bound3, ((6 ≤ _bound3) ∧ ((_bound3 ≤ 8) ∧ ((((P (i + 1)) = (_bound3 + (9 * ((carry P) (W - (i + 1)))))) ∧ (((carry P) ((i + 1) + 1)) = ((carry P) (W - (i + 1))))) ∧ ((U (i + 1)) = (_bound0 + _bound3))))))) ∧ ((((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) i) = 8) → ((((P (i + 1)) = (8 + (9 * ((carry P) (W - (i + 1)))))) ∧ (((carry P) ((i + 1) + 1)) = ((carry P) (W - (i + 1))))) ∧ (((U (i + 1)) = 9) ∧ (((((nextColumns U) L) (i + 1)) = 9) ∧ (((((nextColumns ((nextColumns U) L)) L) (i + 1)) = 0) ∧ (((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) (i + 1)) = 1) ∨ ((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) (i + 1)) = 2))))))) ∧ ((((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) i) = 12) → (∃ _bound4, ((2 ≤ _bound4) ∧ ((_bound4 ≤ 5) ∧ ((((P (i + 1)) = (_bound4 + (9 * ((carry P) (W - (i + 1)))))) ∧ (((carry P) ((i + 1) + 1)) = ((carry P) (W - (i + 1))))) ∧ ((U (i + 1)) = (_bound0 + _bound4))))))) ∧ ((((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) i) = 13) → (∃ _bound5, ((5 ≤ _bound5) ∧ ((_bound5 ≤ 7) ∧ ((((P (i + 1)) = (_bound5 + (9 * ((carry P) (W - (i + 1)))))) ∧ (((carry P) ((i + 1) + 1)) = ((carry P) (W - (i + 1))))) ∧ ((U (i + 1)) = (_bound0 + _bound5))))))) ∧ (((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) i) = 14) → ((∃ _bound6, ((7 ≤ _bound6) ∧ ((_bound6 ≤ 9) ∧ ((((P (i + 1)) = (_bound6 + (9 * ((carry P) (W - (i + 1)))))) ∧ (((carry P) ((i + 1) + 1)) = ((carry P) (W - (i + 1))))) ∧ ((U (i + 1)) = (2 + _bound6)))))) ∨ ((((P (i + 1)) = 9) ∧ ((((carry P) ((i + 1) + 1)) = 0) ∧ (((carry P) (W - (i + 1))) = 1))) ∧ ((U (i + 1)) = 12)))))))))))))) ∧ ((((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) i) = 4) → (∃ _bound7, ((3 ≤ _bound7) ∧ ((_bound7 ≤ 5) ∧ ((((P (i + 1)) = (_bound7 + (9 * ((carry P) (W - (i + 1)))))) ∧ (((carry P) ((i + 1) + 1)) = ((carry P) (W - (i + 1))))) ∧ ((U (i + 1)) = (1 + _bound7))))))) ∧ (((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) i) = 12) → (((U (i + 1)) = 7) → ((((i + 1) < W) ∧ (((5 = 5) ∨ (5 = 6)) ∧ ((((P (i + 1)) = (5 + (9 * ((carry P) (W - (i + 1)))))) ∧ (((carry P) ((i + 1) + 1)) = ((carry P) (W - (i + 1))))) ∧ (((U (i + 1)) = 7) ∧ ((((carry U) (i + 1)) = 0) ∧ ((((carry ((nextColumns U) L)) (i + 1)) = 1) ∧ ((((carry ((nextColumns ((nextColumns U) L)) L)) (i + 1)) = 1) ∧ (((carry ((nextColumns ((nextColumns U) L)) L)) (L - (i + 1))) = 0)))))))) ∧ ((5 = 5) ∧ (((((i + 1) + 1) + 1) < W) ∧ (((((nextColumns U) L) (i + 1)) = 14) ∧ (((((nextColumns ((nextColumns U) L)) L) (i + 1)) = 9) ∧ (((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) (i + 1)) = 9) ∧ ((((carry U) (L - ((i + 1) + 1))) = 0) ∧ ((((carry ((nextColumns U) L)) (L - ((i + 1) + 1))) = 0) ∧ ((((carry ((nextColumns ((nextColumns U) L)) L)) (L - ((i + 1) + 1))) = 0) ∧ ((((P ((i + 1) + 1)) = 9) ∧ ((((carry P) (((i + 1) + 1) + 1)) = 1) ∧ (((carry P) (W - ((i + 1) + 1))) = 0))) ∧ (((U ((i + 1) + 1)) = 4) ∧ (((((nextColumns U) L) ((i + 1) + 1)) = 9) ∧ (((((nextColumns ((nextColumns U) L)) L) ((i + 1) + 1)) = 9) ∧ (((((nextColumns ((nextColumns ((nextColumns U) L)) L)) L) ((i + 1) + 1)) = 9) ∧ ((((carry U) ((i + 1) + 1)) = 0) ∧ ((((carry ((nextColumns U) L)) ((i + 1) + 1)) = 1) ∧ ((((carry ((nextColumns ((nextColumns U) L)) L)) ((i + 1) + 1)) = 1) ∧ ((((carry U) (L - (((i + 1) + 1) + 1))) = 1) ∧ ((((carry ((nextColumns U) L)) (L - (((i + 1) + 1) + 1))) = 0) ∧ ((((carry ((nextColumns ((nextColumns U) L)) L)) (L - (((i + 1) + 1) + 1))) = 0) ∧ ((((carry U) (((i + 1) + 1) + 1)) = 0) ∧ ((((carry ((nextColumns U) L)) (((i + 1) + 1) + 1)) = 1) ∧ (((carry ((nextColumns ((nextColumns U) L)) L)) (((i + 1) + 1) + 1)) = 1))))))))))))))))))))))))))) := by
  exact same_small_low110_seven_reduction P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state

#check literal_same_small_low110_seven_reduction
#print axioms literal_same_small_low110_seven_reduction

end P196.Research.OneEightLow111SmallSevenLowerFourAudit
