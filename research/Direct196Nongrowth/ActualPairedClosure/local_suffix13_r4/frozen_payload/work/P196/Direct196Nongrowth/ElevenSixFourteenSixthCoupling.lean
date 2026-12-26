import P196.Direct196Nongrowth.ElevenSixFourteenCoupledPrefix

/-!
The SAME current first-six [1,7,15,11,6,14] and the three actual nongrowth
transitions determine the outgoing sixth coefficient up to the two actual
reflected carry bits. The original coupled first-five conclusion is retained.
The actual196 endpoint derives the current zero reflected cut from the accepted
Upper theorem; it adds no age, palindrome, first-hit, replacement-row, or free
reflected-bit premise. The coupled-prefix dependency remains source-only until
its genuine original acceptance.
-/
namespace P196.Direct196Nongrowth.ElevenSixFourteenSixthCoupling
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem six_coordinates (q : Nat → Nat) (a b c d e f : Nat)
    (h : [q 0,q 1,q 2,q 3,q 4,q 5] = [a,b,c,d,e,f]) :
    q 0 = a ∧ q 1 = b ∧ q 2 = c ∧ q 3 = d ∧ q 4 = e ∧ q 5 = f := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have hx := congrArg (fun w : List Nat => w.getD 0 0) h
    change q 0 = a at hx
    exact hx
  · have hx := congrArg (fun w : List Nat => w.getD 1 0) h
    change q 1 = b at hx
    exact hx
  · have hx := congrArg (fun w : List Nat => w.getD 2 0) h
    change q 2 = c at hx
    exact hx
  · have hx := congrArg (fun w : List Nat => w.getD 3 0) h
    change q 3 = d at hx
    exact hx
  · have hx := congrArg (fun w : List Nat => w.getD 4 0) h
    change q 4 = e at hx
    exact hx
  · have hx := congrArg (fun w : List Nat => w.getD 5 0) h
    change q 5 = f at hx
    exact hx

private theorem back_equation (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    carry q (L-i) = (q i + carry q (L-(i+1))) / 10 := by
  have h := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have he : L-1-i = L-(i+1) := by omega
  simpa only [he] using h

private theorem ng_emission (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hc : carry q L = 0) :
    nextColumns q L i = (q i + carry q i) % 10 +
      (q i + carry q (L-(i+1))) % 10 := by
  have h := folded_emission_no_overflow q L i hi ha.2.2.2.1 hc
  have he : L-1-i = L-(i+1) := by omega
  simpa only [he] using h

theorem three_nongrowths_sixth_identity
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcT : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hp : [u 0,u 1,u 2,u 3,u 4,u 5] = [1,7,15,11,6,14])
    (hback : carry u (L-6) = 0) :
    ([nextColumns (nextColumns (nextColumns u L) L) L 0,nextColumns (nextColumns (nextColumns u L) L) L 1,nextColumns (nextColumns (nextColumns u L) L) L 2,nextColumns (nextColumns (nextColumns u L) L) L 3,nextColumns (nextColumns (nextColumns u L) L) L 4] =
      [11,2,7,16,17]) ∧
    carry u (L-6) = 0 ∧ carry u (L-5) = 1 ∧
    carry (nextColumns u L) 5 = 1 ∧ carry (nextColumns u L) 6 = 0 ∧
    carry (nextColumns u L) (L-5) = 0 ∧
    carry (nextColumns (nextColumns u L) L) 5 = 0 ∧ carry (nextColumns (nextColumns u L) L) 6 = 1 ∧
    carry (nextColumns (nextColumns u L) L) (L-5) = 1 ∧
    nextColumns u L 5 = 8 ∧
    nextColumns (nextColumns u L) L 5 = 17 + carry (nextColumns u L) (L-6) ∧
    nextColumns (nextColumns (nextColumns u L) L) L 5 =
      14 + 2 * carry (nextColumns u L) (L-6) + carry (nextColumns (nextColumns u L) L) (L-6) ∧
    carry (nextColumns u L) (L-6) ≤ 1 ∧ carry (nextColumns (nextColumns u L) L) (L-6) ≤ 1 ∧
    14 ≤ nextColumns (nextColumns (nextColumns u L) L) L 5 ∧
    nextColumns (nextColumns (nextColumns u L) L) L 5 ≤ 17 := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have htNG : carry T L = 0 := hcT
  have hrNG : carry R L = 0 := hcR
  have hT : Admissible L T := by
    simpa [nextWidth,hcU] using (NormalizationBridge.admissible_next u L hu)
  have hR : Admissible L R := by
    simpa [nextWidth,htNG] using (NormalizationBridge.admissible_next T L hT)
  obtain ⟨uVal0,uVal1,uVal2,uVal3,uVal4,uVal5⟩ :=
    six_coordinates u 1 7 15 11 6 14 hp
  have uLow0 : carry u 0 = 0 := rfl
  have uLow1 : carry u 1 = 0 := by
    change (u 0 + carry u 0) / 10 = 0
    simp [uVal0,uLow0]
  have uLow2 : carry u 2 = 0 := by
    change (u 1 + carry u 1) / 10 = 0
    simp [uVal1,uLow1]
  have uLow3 : carry u 3 = 1 := by
    change (u 2 + carry u 2) / 10 = 1
    simp [uVal2,uLow2]
  have uLow4 : carry u 4 = 1 := by
    change (u 3 + carry u 3) / 10 = 1
    simp [uVal3,uLow3]
  have uLow5 : carry u 5 = 0 := by
    change (u 4 + carry u 4) / 10 = 0
    simp [uVal4,uLow4]
  have uHigh6 : carry u (L-6) = 0 := hback
  have uHigh5 : carry u (L-5) = 1 := by
    have he := back_equation u L 5 hu (by omega)
    simpa [uVal5,uHigh6] using he
  have uHigh4 : carry u (L-4) = 0 := by
    have he := back_equation u L 4 hu (by omega)
    simpa [uVal4,uHigh5] using he
  have uHigh3 : carry u (L-3) = 1 := by
    have he := back_equation u L 3 hu (by omega)
    simpa [uVal3,uHigh4] using he
  have uHigh2 : carry u (L-2) = 1 := by
    have he := back_equation u L 2 hu (by omega)
    simpa [uVal2,uHigh3] using he
  have uHigh1 : carry u (L-1) = 0 := by
    have he := back_equation u L 1 hu (by omega)
    simpa [uVal1,uHigh2] using he
  have TVal0 : T 0 = 2 := by
    have he := ng_emission u L 0 hu (by omega) hcU
    simpa [uVal0,uLow0,uHigh1] using he
  have TVal1 : T 1 = 15 := by
    have he := ng_emission u L 1 hu (by omega) hcU
    simpa [uVal1,uLow1,uHigh2] using he
  have TVal2 : T 2 = 11 := by
    have he := ng_emission u L 2 hu (by omega) hcU
    simpa [uVal2,uLow2,uHigh3] using he
  have TVal3 : T 3 = 3 := by
    have he := ng_emission u L 3 hu (by omega) hcU
    simpa [uVal3,uLow3,uHigh4] using he
  have TVal4 : T 4 = 14 := by
    have he := ng_emission u L 4 hu (by omega) hcU
    simpa [uVal4,uLow4,uHigh5] using he
  have TVal5 : T 5 = 8 := by
    have he := ng_emission u L 5 hu (by omega) hcU
    simpa [uVal5,uLow5,uHigh6] using he
  have TLow0 : carry T 0 = 0 := rfl
  have TLow1 : carry T 1 = 0 := by
    change (T 0 + carry T 0) / 10 = 0
    simp [TVal0,TLow0]
  have TLow2 : carry T 2 = 1 := by
    change (T 1 + carry T 1) / 10 = 1
    simp [TVal1,TLow1]
  have TLow3 : carry T 3 = 1 := by
    change (T 2 + carry T 2) / 10 = 1
    simp [TVal2,TLow2]
  have TLow4 : carry T 4 = 0 := by
    change (T 3 + carry T 3) / 10 = 0
    simp [TVal3,TLow3]
  have TLow5 : carry T 5 = 1 := by
    change (T 4 + carry T 4) / 10 = 1
    simp [TVal4,TLow4]
  have TInnerBound := carry_bounded T L hT.2.2.1 (L-6) (Nat.sub_le L 6)
  have THigh5 : carry T (L-5) = 0 := by
    have he := back_equation T L 5 hT (by omega)
    change carry T (L-5) = (T 5 + carry T (L-6)) / 10 at he
    rw [TVal5] at he
    omega
  have THigh4 : carry T (L-4) = 1 := by
    have he := back_equation T L 4 hT (by omega)
    simpa [TVal4,THigh5] using he
  have THigh3 : carry T (L-3) = 0 := by
    have he := back_equation T L 3 hT (by omega)
    simpa [TVal3,THigh4] using he
  have THigh2 : carry T (L-2) = 1 := by
    have he := back_equation T L 2 hT (by omega)
    simpa [TVal2,THigh3] using he
  have THigh1 : carry T (L-1) = 1 := by
    have he := back_equation T L 1 hT (by omega)
    simpa [TVal1,THigh2] using he
  have RVal0 : R 0 = 5 := by
    have he := ng_emission T L 0 hT (by omega) htNG
    simpa [TVal0,TLow0,THigh1] using he
  have RVal1 : R 1 = 11 := by
    have he := ng_emission T L 1 hT (by omega) htNG
    simpa [TVal1,TLow1,THigh2] using he
  have RVal2 : R 2 = 3 := by
    have he := ng_emission T L 2 hT (by omega) htNG
    simpa [TVal2,TLow2,THigh3] using he
  have RVal3 : R 3 = 8 := by
    have he := ng_emission T L 3 hT (by omega) htNG
    simpa [TVal3,TLow3,THigh4] using he
  have RVal4 : R 4 = 8 := by
    have he := ng_emission T L 4 hT (by omega) htNG
    simpa [TVal4,TLow4,THigh5] using he
  have RVal5 : R 5 = 17 + carry T (L-6) := by
    have he := ng_emission T L 5 hT (by omega) htNG
    change R 5 = (T 5 + carry T 5) % 10 +
      (T 5 + carry T (L-6)) % 10 at he
    rw [TVal5,TLow5] at he
    omega
  have RLower : 17 ≤ R 5 := by omega
  have RUpper : R 5 ≤ 18 := by omega
  have RLow0 : carry R 0 = 0 := rfl
  have RLow1 : carry R 1 = 0 := by
    change (R 0 + carry R 0) / 10 = 0
    simp [RVal0,RLow0]
  have RLow2 : carry R 2 = 1 := by
    change (R 1 + carry R 1) / 10 = 1
    simp [RVal1,RLow1]
  have RLow3 : carry R 3 = 0 := by
    change (R 2 + carry R 2) / 10 = 0
    simp [RVal2,RLow2]
  have RLow4 : carry R 4 = 0 := by
    change (R 3 + carry R 3) / 10 = 0
    simp [RVal3,RLow3]
  have RInnerBound := carry_bounded R L hR.2.2.1 (L-6) (Nat.sub_le L 6)
  have RHigh5 : carry R (L-5) = 1 := by
    have he := back_equation R L 5 hR (by omega)
    change carry R (L-5) = (R 5 + carry R (L-6)) / 10 at he
    omega
  have TLow6 : carry T 6 = 0 := by
    change (T 5 + carry T 5) / 10 = 0
    simp [TVal5,TLow5]
  have RLow5 : carry R 5 = 0 := by
    change (R 4 + carry R 4) / 10 = 0
    simp [RVal4,RLow4]
  have RLow6 : carry R 6 = 1 := by
    change (R 5 + carry R 5) / 10 = 1
    rw [RVal5,RLow5]
    omega
  have QVal5 : Q 5 = 14 + 2 * carry T (L-6) + carry R (L-6) := by
    have he := ng_emission R L 5 hR (by omega) hrNG
    change Q 5 = (R 5 + carry R 5) % 10 +
      (R 5 + carry R (L-6)) % 10 at he
    rw [RVal5,RLow5] at he
    omega
  have hprefix := ElevenSixFourteenCoupledPrefix.three_nongrowths_force_prefix
    u L hu hL hcU hcT hcR hp hback
  refine ⟨hprefix,uHigh6,uHigh5,TLow5,TLow6,THigh5,
    RLow5,RLow6,RHigh5,TVal5,RVal5,QVal5,TInnerBound,RInnerBound,?_,?_⟩
  · change 14 ≤ Q 5
    omega
  · change Q 5 ≤ 17
    omega

theorem actual196_six_fourteen_future_sixth
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hp : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = [1,7,15,11,6,14])
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (nextColumns (columnSum d L) L) L = 0)
    (hcR : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0) :
    ([nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 0,nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 1,nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 2,nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 3,nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 4] =
        [11,2,7,16,17]) ∧
    carry (columnSum d L) (L-6) = 0 ∧ carry (columnSum d L) (L-5) = 1 ∧
    carry (nextColumns (columnSum d L) L) 5 = 1 ∧ carry (nextColumns (columnSum d L) L) 6 = 0 ∧
    carry (nextColumns (columnSum d L) L) (L-5) = 0 ∧
    carry (nextColumns (nextColumns (columnSum d L) L) L) 5 = 0 ∧ carry (nextColumns (nextColumns (columnSum d L) L) L) 6 = 1 ∧
    carry (nextColumns (nextColumns (columnSum d L) L) L) (L-5) = 1 ∧
    nextColumns (columnSum d L) L 5 = 8 ∧
    nextColumns (nextColumns (columnSum d L) L) L 5 = 17 + carry (nextColumns (columnSum d L) L) (L-6) ∧
    nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 5 =
      14 + 2 * carry (nextColumns (columnSum d L) L) (L-6) + carry (nextColumns (nextColumns (columnSum d L) L) L) (L-6) ∧
    carry (nextColumns (columnSum d L) L) (L-6) ≤ 1 ∧ carry (nextColumns (nextColumns (columnSum d L) L) L) (L-6) ≤ 1 ∧
    14 ≤ nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 5 ∧
    nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 5 ≤ 17 := by
  obtain ⟨hv0,hv1,hv2,hv3,hv4,hv5⟩ :=
    six_coordinates (columnSum d L) 1 7 15 11 6 14 hp
  have hpFive : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,6] := by
    rw [hv0,hv1,hv2,hv3,hv4]
  have hback := ElevenUpperSixthReflectedCut.actual196_upper_endpoint_reflected_zero
    t d L 6 hd hL (by decide) (by decide) hpFive hv5
  exact three_nongrowths_sixth_identity (columnSum d L) L
    (NormalizationBridge.canonical_admissible (orbit 196 t) d L hd)
    hL hcU hcT hcR hp hback

#print axioms three_nongrowths_sixth_identity
#print axioms actual196_six_fourteen_future_sixth

end P196.Direct196Nongrowth.ElevenSixFourteenSixthCoupling
