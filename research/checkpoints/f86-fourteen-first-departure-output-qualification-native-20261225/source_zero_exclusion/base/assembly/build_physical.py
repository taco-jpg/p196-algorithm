from pathlib import Path
B=Path('/home/agent/uniform_u14four_zero_0001')
s='''private theorem physical_zero_impossible
    (U : Nat → Nat) (L : Nat) (hL : 18 ≤ L)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQad : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hg : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hQ0 : Q U L 0 = 11) (hQ9 : Q U L 9 = 1)
    (hQ10 : Q U L 10 = 9) (hQHigh10 : carry (Q U L) (L - 10) = 1)
    (hQ11 : Q U L 11 = 9) (hQ12 : Q U L 12 = 9)
    (hQ13 : Q U L 13 = 9) (hQ14 : Q U L 14 = 9)
    (hF : FourFourFifteenthSupport U L) (hZero : U 15 = 0)
    (hIncoming : U 16 ≤ 10)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9) :
    False := by
  let B := nextColumns (Q U L) L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hcB
  change carry C (L + 1) = 0 at hcC
  change ∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9 at hsmall
  have hC : Admissible (L + 1) C := by
    simpa only [C, nextWidth, hcB, if_true] using
      NormalizationBridge.admissible_next B (L + 1) hB
  have hQLow10 : carry (Q U L) 10 = 0 := by
    have hb := carry_bounded (Q U L) L hQad.2.2.1 9 (by omega)
    change (Q U L 9 + carry (Q U L) 9) / 10 = 0
    rw [hQ9]
    omega
'''
for j in range(10,15):
 k=j+1
 s+=f'''  have hQBit{k} : carry (Q U L) (L - {k}) ≤ 1 :=
    carry_bounded (Q U L) L hQad.2.2.1 (L - {k}) (Nat.sub_le L {k})
  have hQRec{j} : carry (Q U L) (L - {j}) =
      (Q U L {j} + carry (Q U L) (L - {k})) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition (Q U L) L {j} (by omega) hQad.2.2.2.1).2
  have hQHigh{k} : carry (Q U L) (L - {k}) = 1 := by
    rw [hQ{j}, hQHigh{j}] at hQRec{j}
    exact nine_cut _ hQBit{k} hQRec{j}.symm
  have hQLow{k} : carry (Q U L) {k} = 0 := by
    change (Q U L {j} + carry (Q U L) {j}) / 10 = 0
    rw [hQ{j}, hQLow{j}]
'''
s+='''  have hBBack11 : carry B ((L + 1) - 11) = 0 := by
    have h := companion_cut_zero (Q U L) L 10 hQad hg hQ0 (by omega)
      hQ10 hQLow10 hQHigh10
    have hind : (L + 1) - 11 = L - 10 := by omega
    rw [hind]
    exact h
  have hB10 : B 10 = 11 := by
    simpa only [B, hQ10, hQLow10, hQ9, hQHigh10] using
      growing_emission_adjacent (Q U L) L 10 hQad hg (by decide) (by omega)
  have hBLow10 : carry B 10 ≤ 1 := carry_bounded B (L + 1) hB.2.2.1 10 (by omega)
  have hBLow11 : carry B 11 = 1 := by
    change (B 10 + carry B 10) / 10 = 1
    rw [hB10]
    omega
  have hC10 : C 10 ≤ 3 := by
    have he : C 10 = (B 10 + carry B 10) % 10 +
        (B 10 + carry B ((L + 1) - 11)) % 10 := by
      simpa only [C, Nat.sub_sub] using
        folded_emission_no_overflow B (L + 1) 10 (by omega) hB.2.2.2.1 hcB
    rw [hB10, hBBack11] at he
    omega
  have hCLow11 : carry C 11 = 0 := by
    have hb := carry_bounded C (L + 1) hC.2.2.1 10 (by omega)
    change (C 10 + carry C 10) / 10 = 0
    omega
'''
for j in range(11,15):
 k=j+1
 s+=f'''  have hB{j} : B {j} = 9 := by
    simpa only [B, hQ{j}, hQLow{j}, hQ{j-1}, hQHigh{j}] using
      growing_emission_adjacent (Q U L) L {j} hQad hg (by decide) (by omega)
  have hBBit{k} : carry B ((L + 1) - {k}) ≤ 1 :=
    carry_bounded B (L + 1) hB.2.2.1 ((L + 1) - {k}) (Nat.sub_le _ _)
  have hBRec{j} : carry B ((L + 1) - {j}) =
      (B {j} + carry B ((L + 1) - {k})) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition B (L + 1) {j} (by omega) hB.2.2.2.1).2
  have hBBack{k} : carry B ((L + 1) - {k}) = 0 := by
    rw [hB{j}, hBBack{j}] at hBRec{j}
    exact nine_zero_cut _ hBBit{k} hBRec{j}.symm
  have hC{j} : C {j} = 9 := by
    have he : C {j} = (B {j} + carry B {j}) % 10 +
        (B {j} + carry B ((L + 1) - {k})) % 10 := by
      simpa only [C, Nat.sub_sub] using
        folded_emission_no_overflow B (L + 1) {j} (by omega) hB.2.2.2.1 hcB
    simpa only [hB{j}, hBLow{j}, hBBack{k}] using he
  have hBLow{k} : carry B {k} = 1 := by
    change (B {j} + carry B {j}) / 10 = 1
    rw [hB{j}, hBLow{j}]
  have hCLow{k} : carry C {k} = 0 := by
    change (C {j} + carry C {j}) / 10 = 0
    rw [hC{j}, hCLow{j}]
'''
s+=(B/'physical_tail.lean.part').read_text()
(B/'physical.lean.part').write_text(s)
print(len(s.encode()))
