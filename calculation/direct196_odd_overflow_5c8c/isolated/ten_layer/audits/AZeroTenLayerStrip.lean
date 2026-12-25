import P196.Direct196Overflow.AZeroTenLayerStrip
open Direct196Overflow.AZeroTenLayerStrip
open Agent107.FoldedTransducer (Transition emit initial)
open N152CarrySeparation.NeutralRunInverse (Route)
open X07AdaptiveZeros.RegularInverseLanguage (interval)
set_option autoImplicit false
set_option Elab.async false

example : ∀ (m b finish : Nat)
    (R P L K J I H G F E D : Nat → Nat)
    (sR sP sL sK sJ sI sH sG sF sE : Nat → FState)
    (_hcase : Excluded m b)
    (_hR0 : sR 0 = initial 1)
    (_hP0 : sP 0 = initial 1)
    (_hL0 : sL 0 = initial 0)
    (_hK0 : sK 0 = initial 0)
    (_hJ0 : sJ 0 = initial 0)
    (_hI0 : sI 0 = initial 0)
    (_hH0 : sH 0 = initial 1)
    (_hG0 : sG 0 = initial 0)
    (_hF0 : sF 0 = initial 1)
    (_hE0 : sE 0 = initial 0)
    (_hRt : ∀ i, i < 11 → Transition (sR i) (R i) (sR (i+1)))
    (_hPt : ∀ i, i < 11 → Transition (sP i) (P i) (sP (i+1)))
    (_hLt : ∀ i, i < 11 → Transition (sL i) (L i) (sL (i+1)))
    (_hKt : ∀ i, i < 11 → Transition (sK i) (K i) (sK (i+1)))
    (_hJt : ∀ i, i < 11 → Transition (sJ i) (J i) (sJ (i+1)))
    (_hIt : ∀ i, i < 11 → Transition (sI i) (I i) (sI (i+1)))
    (_hHt : ∀ i, i < 11 → Transition (sH i) (H i) (sH (i+1)))
    (_hGt : ∀ i, i < 11 → Transition (sG i) (G i) (sG (i+1)))
    (_hFt : ∀ i, i < 11 → Transition (sF i) (F i) (sF (i+1)))
    (_hEt : ∀ i, i < 11 → Transition (sE i) (E i) (sE (i+1)))
    (_hRe : ∀ i, i < 11 → emit (sR i) (R i)
      (sR (i+1)).high = P i)
    (_hPe : ∀ i, i < 11 → emit (sP i) (P i)
      (sP (i+1)).high = L i)
    (_hLe : ∀ i, i < 11 → emit (sL i) (L i)
      (sL (i+1)).high = K i)
    (_hKe : ∀ i, i < 11 → emit (sK i) (K i)
      (sK (i+1)).high = J i)
    (_hJe : ∀ i, i < 11 → emit (sJ i) (J i)
      (sJ (i+1)).high = I i)
    (_hIe : ∀ i, i < 11 → emit (sI i) (I i)
      (sI (i+1)).high = H i)
    (_hHe : ∀ i, i < 11 → emit (sH i) (H i)
      (sH (i+1)).high = G i)
    (_hGe : ∀ i, i < 11 → emit (sG i) (G i)
      (sG (i+1)).high = F i)
    (_hFe : ∀ i, i < 11 → emit (sF i) (F i)
      (sF (i+1)).high = E i)
    (_hEe : ∀ i, i < 11 → emit (sE i) (E i)
      (sE (i+1)).high = D i)
    (_hRp : ∀ i, i < 3 → R i = ([9,9,11] : List Nat).getD i 0)
    (_hPp : ∀ i, i < 3 → P i = ([10,9,1] : List Nat).getD i 0)
    (_hLp : ∀ i, i < 4 → L i = ([1,0,11,3] : List Nat).getD i 0)
    (_hKp : ∀ i, i < 4 → K i = ([2,1,2,7] : List Nat).getD i 0)
    (_hJp : ∀ i, i < 4 → J i = ([4,2,4,14] : List Nat).getD i 0)
    (_hIp : ∀ i, i < 4 → I i = ([8,4,9,9] : List Nat).getD i 0)
    (_hHp : ∀ i, i < (hPrefix m b).length →
      H i = (hPrefix m b).getD i 0)
    (_hGp : ∀ i, i < (gPrefix m b).length →
      G i = (gPrefix m b).getD i 0)
    (_hFp : ∀ i, i < (fPrefix m b).length →
      F i = (fPrefix m b).getD i 0)
    (_hEp : ∀ i, i < (ePrefix m b).length →
      E i = (ePrefix m b).getD i 0)
    (_hDp : ∀ i, i < (dPrefix m b).length →
      D i = (dPrefix m b).getD i 0)
    (_hbinary : ∀ i, i < 11 → D i = 0 ∨ D i = 11)
    (_hroute : Route 1 (interval I 2 (m+1)) finish),
    False :=
  @Direct196Overflow.AZeroTenLayerStrip.eleven_columns_impossible

#print axioms Direct196Overflow.AZeroTenLayerStrip.eleven_columns_impossible
