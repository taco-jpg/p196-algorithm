import P196.Direct196Overflow.AZeroFiveLayerStrip

namespace Direct196Overflow.AZeroFiveLayerStrip
open Agent107.FoldedTransducer (Transition emit initial nextState)
open N152CarrySeparation.NeutralRunInverse (Route canHold tile tick)
open X07AdaptiveZeros.RegularInverseLanguage (interval)
set_option autoImplicit false
set_option Elab.async false

-- Frozen complete expected type for Direct196Overflow.AZeroFiveLayerStrip.reachable_eleven_empty
example : reachable 11 = [] := @Direct196Overflow.AZeroFiveLayerStrip.reachable_eleven_empty
#check Direct196Overflow.AZeroFiveLayerStrip.reachable_eleven_empty
#print axioms Direct196Overflow.AZeroFiveLayerStrip.reachable_eleven_empty

-- Frozen complete expected type for Direct196Overflow.AZeroFiveLayerStrip.eleven_columns_impossible
example : ∀ (R P L K J I : Nat → Nat)
    (sR sP sL sK sJ : Nat → FState) (finish : Nat)
    (_hR0 : sR 0 = initial 1) (_hP0 : sP 0 = initial 1)
    (_hL0 : sL 0 = initial 0) (_hK0 : sK 0 = initial 0)
    (_hJ0 : sJ 0 = initial 0)
    (_hRt : ∀ i, i < 11 → Transition (sR i) (R i) (sR (i+1)))
    (_hPt : ∀ i, i < 11 → Transition (sP i) (P i) (sP (i+1)))
    (_hLt : ∀ i, i < 11 → Transition (sL i) (L i) (sL (i+1)))
    (_hKt : ∀ i, i < 11 → Transition (sK i) (K i) (sK (i+1)))
    (_hJt : ∀ i, i < 11 → Transition (sJ i) (J i) (sJ (i+1)))
    (_hRe : ∀ i, i < 11 → emit (sR i) (R i) (sR (i+1)).high = P i)
    (_hPe : ∀ i, i < 11 → emit (sP i) (P i) (sP (i+1)).high = L i)
    (_hLe : ∀ i, i < 11 → emit (sL i) (L i) (sL (i+1)).high = K i)
    (_hKe : ∀ i, i < 11 → emit (sK i) (K i) (sK (i+1)).high = J i)
    (_hJe : ∀ i, i < 11 → emit (sJ i) (J i) (sJ (i+1)).high = I i)
    (_hRp : ∀ i, i < 3 → R i = ([9,9,11] : List Nat).getD i 0)
    (_hPp : ∀ i, i < 3 → P i = ([10,9,1] : List Nat).getD i 0)
    (_hLp : ∀ i, i < 4 → L i = ([1,0,11,3] : List Nat).getD i 0)
    (_hKp : ∀ i, i < 4 → K i = ([2,1,2,7] : List Nat).getD i 0)
    (_hJp : ∀ i, i < 4 → J i = ([4,2,4,14] : List Nat).getD i 0)
    (_hIp : ∀ i, i < 6 → I i = ([8,4,9,9,14,14] : List Nat).getD i 0)
    (_hroute : Route 1 (interval I 2 9) finish),
    False := @Direct196Overflow.AZeroFiveLayerStrip.eleven_columns_impossible
#check Direct196Overflow.AZeroFiveLayerStrip.eleven_columns_impossible
#print axioms Direct196Overflow.AZeroFiveLayerStrip.eleven_columns_impossible

end Direct196Overflow.AZeroFiveLayerStrip
