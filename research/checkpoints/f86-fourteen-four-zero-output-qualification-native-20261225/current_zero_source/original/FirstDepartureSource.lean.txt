import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumnPruning

/-!
SOURCE_ONLY_UNCOMPILED. A SAME-history first departure from the U14=9 plateau.
The matched incoming base alternates 4/5 while the physical low111/back00d frame persists.
The five generic private incoming transfers reuse accepted NineCorridor source;
two copies qualify DecimalDigits.output to preserve the intended name resolution.
That provider's public low100/back011 corridor is not invoked or transplanted.
The original17/14/five contract and the entire Q14Pruning conclusion are retained.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenNineFirstDeparture
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQOneTwoSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQFourTwelfthSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwelveSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThirdColumn
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumn
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumnPruning

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

def NineFrame (P U : Nat → Nat) (W L i base d : Nat) : Prop :=
  P (i - 1) = base + 9 * carry P (W - (i - 1)) ∧
  carry P i = carry P (W - (i - 1)) ∧
  carry U i = 1 ∧ carry (T U L) i = 1 ∧ carry (R U L) i = 1 ∧
  carry U (L - i) = 0 ∧ carry (T U L) (L - i) = 0 ∧
  carry (R U L) (L - i) = d

def DepartureRows (U : Nat → Nat) (L i d : Nat) : Prop :=
  ((U i = 4 ∧ T U L i = 9 ∧ R U L i = 9 ∧
    carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 0 ∧
    carry (R U L) (L - (i + 1)) = d ∧ Q U L i = (9 + d) % 10) ∨
   (U i = 3 ∧ d = 1 ∧
    T U L i = 7 + carry U (L - (i + 1)) ∧
    R U L i = 15 + 2 * carry U (L - (i + 1)) +
      carry (T U L) (L - (i + 1)) ∧
    Q U L i = 11 + 4 * carry U (L - (i + 1)) +
      2 * carry (T U L) (L - (i + 1)) + carry (R U L) (L - (i + 1))))

def NineFirstDeparture (t : Nat) (U : Nat → Nat) (L : Nat) : Prop :=
  ∃ (a p : Nat → Nat) (V W j base delta : Nat),
    Canonical (orbit 196 (t - 2)) a V ∧ Canonical (orbit 196 (t - 1)) p W ∧
    15 ≤ V ∧ W = V + 1 ∧ L = W + 1 ∧
    carry (columnSum a V) V = 1 ∧ carry (columnSum p W) W = 1 ∧
    (∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i) ∧
    (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = U i) ∧
    15 ≤ j ∧ j < W - 1 ∧ (base = 4 ∨ base = 5) ∧ delta ≤ 1 ∧
    NineFrame (columnSum p W) U W L j base delta ∧
    ((Q U L 9 = 1 ∧ delta = 0) ∨ (Q U L 9 = 2 ∧ delta = 1)) ∧
    (∀ k, 15 ≤ k → k < j →
      U k = 9 ∧ T U L k = 9 ∧ R U L k = 9 ∧ Q U L k = (9 + delta) % 10 ∧
      ∃ b, (b = 4 ∨ b = 5) ∧ NineFrame (columnSum p W) U W L k b delta ∧
        NineFrame (columnSum p W) U W L (k + 1) (9 - b) delta) ∧
    (U j = 3 ∨ U j = 4) ∧ (base = 5 → U j = 4) ∧
    (columnSum p W j = 0 ∨ columnSum p W j = 9) ∧ DepartureRows U L j delta

private theorem first_eight_coordinates (q : Nat → Nat)
    (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7] =
      [a0, a1, a2, a3, a4, a5, a6, a7]) :
    q 0 = a0 ∧ q 1 = a1 ∧ q 2 = a2 ∧ q 3 = a3 ∧
      q 4 = a4 ∧ q 5 = a5 ∧ q 6 = a6 ∧ q 7 = a7 := by
  obtain ⟨h0, h⟩ := List.cons.inj h
  obtain ⟨h1, h⟩ := List.cons.inj h
  obtain ⟨h2, h⟩ := List.cons.inj h
  obtain ⟨h3, h⟩ := List.cons.inj h
  obtain ⟨h4, h⟩ := List.cons.inj h
  obtain ⟨h5, h⟩ := List.cons.inj h
  obtain ⟨h6, h⟩ := List.cons.inj h
  obtain ⟨h7, _⟩ := List.cons.inj h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

private theorem grand_width_fifteen (A : Nat → Nat) (V x : Nat)
    (hA : Admissible V A) (hV : 8 ≤ V) (hx : 4 ≤ x)
    (hA1 : A 1 = 16) (hA2 : A 2 = 11) (hA4 : A 4 = 7)
    (hA5 : A 5 = 2) (hA6 : A 6 = 9) (hA7 : A 7 = x + 7) :
    15 ≤ V := by
  by_cases hV15 : 15 ≤ V
  · exact hV15
  · have hCases : V = 8 ∨ V = 9 ∨ V = 10 ∨ V = 11 ∨
        V = 12 ∨ V = 13 ∨ V = 14 := by omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hs : A 1 = A 6 := hA.2.2.2.1 1 (by decide)
      rw [hA1, hA6] at hs
      omega
    · have hs : A 2 = A 6 := hA.2.2.2.1 2 (by decide)
      rw [hA2, hA6] at hs
      omega
    · have hs : A 4 = A 5 := hA.2.2.2.1 4 (by decide)
      rw [hA4, hA5] at hs
      omega
    · have hs : A 4 = A 6 := hA.2.2.2.1 4 (by decide)
      rw [hA4, hA6] at hs
      omega
    · have hs : A 5 = A 6 := hA.2.2.2.1 5 (by decide)
      rw [hA5, hA6] at hs
      omega
    · have hs : A 5 = A 7 := hA.2.2.2.1 5 (by decide)
      rw [hA5, hA7] at hs
      omega
    · have hs : A 6 = A 7 := hA.2.2.2.1 6 (by decide)
      rw [hA6, hA7] at hs
      omega

private theorem delayed_eleven_bound (b : Nat) (hb : b ≤ 1) :
    (11 + b) % 10 ≤ 2 := by
  omega

private theorem incoming_nine_from_one (p b : Nat) (hp : p ≤ 11) (hb : b ≤ 1)
    (he : 9 = p % 10 + (1 + (p + b) / 10) % 10) : p = 8 := by
  have hl : p / 10 = 0 ∨ p / 10 = 1 := by omega
  have hh : (p + b) / 10 = 0 ∨ (p + b) / 10 = 1 := by omega
  rcases hl with hl | hl <;> rcases hh with hh | hh <;> omega

private theorem incoming_eight_from_eleven (a b : Nat) (ha : a ≤ 18) (hb : b ≤ 1)
    (he : 8 = (a + 1) % 10 + (11 + (a + b) / 10) % 10) :
    a = 6 ∨ a = 15 := by
  have hl : (a + 1) / 10 = 0 ∨ (a + 1) / 10 = 1 := by omega
  have hh : (a + b) / 10 = 0 ∨ (a + b) / 10 = 1 := by omega
  rcases hl with hl | hl <;> rcases hh with hh | hh <;> omega

private theorem delayed_six_fifteen (a b : Nat) (ha : a = 6 ∨ a = 15) (hb : b ≤ 1) :
    5 ≤ (a + b) % 10 ∧ (a + b) % 10 ≤ 7 := by
  rcases ha with rfl | rfl <;> omega

private theorem incoming_ninth_coupling (p b z : Nat)
    (hp0 : 5 ≤ p) (hp1 : p ≤ 16) (hb : b ≤ 1)
    (he : z = p % 10 + (8 + (p + b) / 10) % 10) :
    (z = 9 → p = 10) ∧ (z = 14 → p = 6 ∨ p = 15) ∧
    (z = 16 → p = 8) ∧ (z = 17 → p = 9 ∧ b = 0) ∧
    (z = 18 → p = 9 ∧ b = 1) := by
  have hl : p / 10 = 0 ∨ p / 10 = 1 := by omega
  have hh : (p + b) / 10 = 0 ∨ (p + b) / 10 = 1 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals intro hz
  all_goals rcases hl with hl | hl
  all_goals rcases hh with hh | hh
  all_goals omega

private theorem incoming_four_nine
    (A P U : Nat → Nat) (V W : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 15 ≤ V) (hWV : W = V + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hA0 : A 0 = 9) (hA1 : A 1 = 16) (hA2 : A 2 = 11) (hA3 : A 3 = 9)
    (hA4 : A 4 = 7) (hA5 : A 5 = 2) (hA6 : A 6 = 9) (hA7 : A 7 = 11)
    (hP0 : P 0 = 10) (hP1 : P 1 = 6) (hP2 : P 2 = 9) (hP3 : P 3 = 1)
    (hP4 : P 4 = 17) (hP5 : P 5 = 9) (hP6 : P 6 = 12) (hP7 : P 7 = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hU8 : U 8 = 9) :
    (A 8 = 6 ∨ A 8 = 15) ∧ P 8 = 8 ∧ 5 ≤ P 9 ∧ P 9 ≤ 16 ∧
    (U 9 = 9 → P 9 = 10) ∧ (U 9 = 14 → P 9 = 6 ∨ P 9 = 15) ∧
    (U 9 = 16 → P 9 = 8) ∧ (U 9 = 17 → P 9 = 9 ∧ carry P (W - 10) = 0) ∧
    (U 9 = 18 → P 9 = 9 ∧ carry P (W - 10) = 1) := by
  have hi7A : 7 < V := by omega
  have hi8A : 8 < V := by omega
  have hi9A : 9 < V := by omega
  have hi7P : 7 < W := by omega
  have hi8P : 8 < W := by omega
  have hi9P : 9 < W := by omega
  have hALow8 : carry A 8 = 1 := by
    simp only [carry, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7]
  have hPLow8 : carry P 8 = 0 := by
    simp only [carry, hP0, hP1, hP2, hP3, hP4, hP5, hP6, hP7]
  have hABit8 : carry A (V - 8) ≤ 1 :=
    carry_bounded A V hA.2.2.1 (V - 8) (Nat.sub_le V 8)
  have hABit9 : carry A (V - 9) ≤ 1 :=
    carry_bounded A V hA.2.2.1 (V - 9) (Nat.sub_le V 9)
  have hPBit9 : carry P (W - 9) ≤ 1 :=
    carry_bounded P W hP.2.2.1 (W - 9) (Nat.sub_le W 9)
  have hADelay7 : extended A V (V - 8) = (11 + carry A (V - 8)) % 10 := by
    simpa only [Nat.sub_sub, hA7] using folded_delay_update A V 7 hi7A hA.2.2.2.1
  have hPEmit8 := folded_emission_overflow A V 8 hi8A hGrowA
  rw [hAP 8 (by omega), hALow8, hADelay7] at hPEmit8
  have hDigit8 : (A 8 + 1) % 10 ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hDelayBound := delayed_eleven_bound (carry A (V - 8)) hABit8
  have hP8Bound : P 8 ≤ 11 := by omega
  have hPHigh8 : carry P (W - 8) = (P 8 + carry P (W - 9)) / 10 := by
    simpa only [Nat.sub_sub] using (folded_carry_transition P W 8 hi8P hP.2.2.2.1).2
  have hPDelay7 : extended P W (W - 8) = (1 + carry P (W - 8)) % 10 := by
    simpa only [Nat.sub_sub, hP7] using folded_delay_update P W 7 hi7P hP.2.2.2.1
  have hUEmit8 := folded_emission_overflow P W 8 hi8P hGrowP
  rw [hPU 8 (by omega), hU8, hPLow8, Nat.add_zero, hPDelay7, hPHigh8] at hUEmit8
  have hP8 : P 8 = 8 := incoming_nine_from_one (P 8) (carry P (W - 9)) hP8Bound hPBit9 hUEmit8
  have hAHigh8 : carry A (V - 8) = (A 8 + carry A (V - 9)) / 10 := by
    simpa only [Nat.sub_sub] using (folded_carry_transition A V 8 hi8A hA.2.2.2.1).2
  have hA8 : A 8 = 6 ∨ A 8 = 15 := by
    apply incoming_eight_from_eleven (A 8) (carry A (V - 9)) (hA.2.2.1 8 hi8A) hABit9
    simpa only [hP8, hAHigh8] using hPEmit8
  have hADelay8 : extended A V (V - 9) = (A 8 + carry A (V - 9)) % 10 := by
    simpa only [Nat.sub_sub] using folded_delay_update A V 8 hi8A hA.2.2.2.1
  have hPEmit9 := folded_emission_overflow A V 9 hi9A hGrowA
  rw [hAP 9 (by omega), hADelay8] at hPEmit9
  have hDigit9 : (A 9 + carry A 9) % 10 ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hDelay9 := delayed_six_fifteen (A 8) (carry A (V - 9)) hA8 hABit9
  have hP9lo : 5 ≤ P 9 := by omega
  have hP9hi : P 9 ≤ 16 := by omega
  have hPLow9 : carry P 9 = 0 := by
    change (P 8 + carry P 8) / 10 = 0
    rw [hP8, hPLow8]
  have hPBit10 : carry P (W - 10) ≤ 1 :=
    carry_bounded P W hP.2.2.1 (W - 10) (Nat.sub_le W 10)
  have hPHigh9 : carry P (W - 9) = (P 9 + carry P (W - 10)) / 10 := by
    simpa only [Nat.sub_sub] using (folded_carry_transition P W 9 hi9P hP.2.2.2.1).2
  have hPDelay8 : extended P W (W - 9) = (8 + carry P (W - 9)) % 10 := by
    simpa only [Nat.sub_sub, hP8] using folded_delay_update P W 8 hi8P hP.2.2.2.1
  have hUEmit9 := folded_emission_overflow P W 9 hi9P hGrowP
  rw [hPU 9 (by omega), hPLow9, Nat.add_zero, hPDelay8, hPHigh9] at hUEmit9
  have hCoupling := incoming_ninth_coupling (P 9) (carry P (W - 10)) (U 9)
    hP9lo hP9hi hPBit10 hUEmit9
  exact ⟨hA8, hP8, hP9lo, hP9hi, hCoupling⟩

private theorem predecessor_five (p b : Nat)
    (hcut : 0 = (p + b) / 10) (he : 14 = p % 10 + 9) : p = 5 := by
  have hs : p ≤ 9 := by omega
  have hm : p % 10 = p := Nat.mod_eq_of_lt (by omega)
  rw [hm] at he
  omega

private theorem fourth_column_scalar (z a b c v w q d : Nat)
    (hz : 3 ≤ z) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : (z + a) / 10 = 0)
    (hT : v = (z + 1) % 10 + (z + a) % 10)
    (hV : (v + b) / 10 = 0)
    (hR : w = (v + 1) % 10 + (v + b) % 10)
    (hC : d = (w + c) / 10)
    (hQ : q = (w + 1) % 10 + (w + c) % 10) :
    (((z = 4 ∨ z = 9) ∧ v = 9 ∧ w = 9 ∧ a = 0 ∧ b = 0 ∧
        c = d ∧ q = (9 + d) % 10) ∨
     (z = 3 ∧ d = 1 ∧ v = 7 + a ∧ w = 15 + 2 * a + b ∧
        q = 11 + 4 * a + 2 * b + c)) := by
  have hza : z + a ≤ 9 := by omega
  have hvb : v + b ≤ 9 := by omega
  have hzCases : z = 3 ∨ z = 4 ∨ z = 9 := by
    by_cases hz8 : z ≤ 8
    · have hm1 : (z + 1) % 10 = z + 1 := Nat.mod_eq_of_lt (by omega)
      have hma : (z + a) % 10 = z + a := Nat.mod_eq_of_lt (by omega)
      rw [hm1, hma] at hT
      omega
    · omega
  have haCases : a = 0 ∨ a = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hzCases with rfl | rfl | rfl
  all_goals rcases haCases with rfl | rfl
  all_goals rcases hbCases with rfl | rfl
  all_goals rcases hcCases with rfl | rfl
  all_goals omega

private theorem incoming_a_base (a alpha delta back lowNext c : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hDelta : delta≤1)
    (hC0 : 1≤c) (hC8 : c≤8)
    (hBack : back=(a+delta)/10) (hLow : lowNext=(a+alpha)/10)
    (hBalance : a+back=c+10*lowNext) :
    a=c+9*back ∧ lowNext=back := by
  by_cases hSmall : a≤8
  · have hBDiv : (a+delta)/10=0 := Nat.div_eq_of_lt (by omega)
    have hLDiv : (a+alpha)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hBDiv] at hBack
    rw [hLDiv] at hLow
    omega
  · by_cases hNine : a=9
    · have hBackBound : back≤1 := by omega
      have hLowBound : lowNext≤1 := by omega
      omega
    · have hBDiv : (a+delta)/10=1 := by
        clear hBalance
        omega
      have hLDiv : (a+alpha)/10=1 := by
        clear hBalance
        omega
      rw [hBDiv] at hBack
      rw [hLDiv] at hLow
      omega

private theorem back_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    carry q (L-i) = (q i + carry q (L-(i+1))) / 10 := by
  have he := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

private theorem growth_identity (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hg : carry q N = 1)
    (hi0 : 0 < i) (hi : i < N) :
    nextColumns q N i + 10 * carry q (N-(i-1)) =
      DecimalDigits.output q i + q (i-1) + carry q (N-i) := by
  have he := next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg
  have hc := column_equation q i
  have hind : N-i+1 = N-(i-1) := by omega
  rw [hind] at he
  omega

private theorem matched_frame_balance
    (x value base c alpha beta digit low : Nat)
    (hValue : value=base+c)
    (hGrowth : value+10*alpha=digit+(base+9*alpha)+beta)
    (hColumn : digit+10*low=x+alpha) :
    x+beta=c+10*low := by
  omega

private theorem matched_e_step
    (e : Nat → Nat) (E i base c : Nat)
    (he : Admissible E e) (hi0 : 0<i) (hi : i<E)
    (heg : carry e E=1) (hc0 : 1≤c) (hc8 : c≤8)
    (hPrevious : e (i-1)=base+9*carry e (E-(i-1)))
    (hLow : carry e i=carry e (E-(i-1)))
    (hNext : nextColumns e E i=base+c) :
    e i=c+9*carry e (E-i) ∧ carry e (i+1)=carry e (E-i) := by
  have hAlpha : carry e (E-(i-1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(i-1)) (Nat.sub_le _ _)
  have hDelta : carry e (E-(i+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(i+1)) (Nat.sub_le _ _)
  have hGrowth := growth_identity e E i he heg hi0 hi
  rw [hNext,hPrevious] at hGrowth
  have hColumn := column_equation e i
  rw [hLow] at hColumn
  have hBalance := matched_frame_balance (e i) (base+c) base c
    (carry e (E-(i-1))) (carry e (E-i)) (DecimalDigits.output e i) (carry e (i+1))
    rfl hGrowth hColumn
  have hBack := back_equation e E i he hi
  have hLowEquation : carry e (i+1)=(e i+carry e (E-(i-1)))/10 := by
    change (e i+carry e i)/10=(e i+carry e (E-(i-1)))/10
    rw [hLow]
  exact incoming_a_base (e i) (carry e (E-(i-1)))
    (carry e (E-(i+1))) (carry e (E-i)) (carry e (i+1)) c
    (he.2.2.1 i hi) hAlpha hDelta hc0 hc8 hBack hLowEquation hBalance

private theorem matched_lower
    (P U : Nat → Nat) (W i base : Nat)
    (hP : Admissible W P)
    (hg : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hi0 : 0 < i) (hi : i < W)
    (hPrevious : P (i - 1) = base + 9 * carry P (W - (i - 1))) :
    base ≤ U i + 1 := by
  have he := growth_identity P W i hP hg hi0 hi
  rw [hPU i (by omega), hPrevious] at he
  have hbit : carry P (W - (i - 1)) ≤ 1 :=
    carry_bounded P W hP.2.2.1 (W - (i - 1)) (Nat.sub_le _ _)
  omega

private theorem actual_boundary
    (P U : Nat → Nat) (W L i base d : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hLW : L = W + 1) (hg : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hi0 : 0 < i) (hi : i < W)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hBase : base = 4 ∨ base = 5)
    (hFrame : NineFrame P U W L i base d) :
    (((U i = 4 ∨ U i = 9) ∧ T U L i = 9 ∧ R U L i = 9 ∧
      carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 0 ∧
      carry (R U L) (L - (i + 1)) = d ∧ Q U L i = (9 + d) % 10) ∨
     (U i = 3 ∧ d = 1 ∧
      T U L i = 7 + carry U (L - (i + 1)) ∧
      R U L i = 15 + 2 * carry U (L - (i + 1)) +
        carry (T U L) (L - (i + 1)) ∧
      Q U L i = 11 + 4 * carry U (L - (i + 1)) +
        2 * carry (T U L) (L - (i + 1)) + carry (R U L) (L - (i + 1)))) := by
  obtain ⟨hPrevious,_hLowP,hUL,hTL,hRL,hUB,hTB,hRB⟩ := hFrame
  have hiL : i < L := by omega
  have hLower := matched_lower P U W i base hP hg hPU hi0 hi hPrevious
  have hLower3 : 3 ≤ U i := by omega
  have hindex : L - 1 - i = L - (i + 1) := by omega
  have hUR : 0 = (U i + carry U (L - (i + 1))) / 10 := by
    have h := back_equation U L i hU hiL
    rw [hUB] at h
    exact h
  have hTR : 0 = (T U L i + carry (T U L) (L - (i + 1))) / 10 := by
    have h := back_equation (T U L) L i hT hiL
    rw [hTB] at h
    exact h
  have hRR : d = (R U L i + carry (R U L) (L - (i + 1))) / 10 := by
    have h := back_equation (R U L) L i hR hiL
    rw [hRB] at h
    exact h
  have hEmitU : T U L i = (U i + 1) % 10 +
      (U i + carry U (L - (i + 1))) % 10 := by
    simpa only [T, hindex, hUL] using
      folded_emission_no_overflow U L i hiL hU.2.2.2.1 hcU
  have hEmitT : R U L i = (T U L i + 1) % 10 +
      (T U L i + carry (T U L) (L - (i + 1))) % 10 := by
    simpa only [R, hindex, hTL] using
      folded_emission_no_overflow (T U L) L i hiL hT.2.2.2.1 hcT
  have hEmitR : Q U L i = (R U L i + 1) % 10 +
      (R U L i + carry (R U L) (L - (i + 1))) % 10 := by
    simpa only [Q, hindex, hRL] using
      folded_emission_no_overflow (R U L) L i hiL hR.2.2.2.1 hcR
  exact fourth_column_scalar (U i) (carry U (L - (i + 1)))
    (carry (T U L) (L - (i + 1))) (carry (R U L) (L - (i + 1)))
    (T U L i) (R U L i) (Q U L i) d hLower3
    (carry_bounded U L hU.2.2.1 (L - (i + 1)) (Nat.sub_le _ _))
    (carry_bounded (T U L) L hT.2.2.1 (L - (i + 1)) (Nat.sub_le _ _))
    (carry_bounded (R U L) L hR.2.2.1 (L - (i + 1)) (Nat.sub_le _ _))
    hUR.symm hEmitU hTR.symm hEmitT hRR hEmitR

private theorem nine_step
    (P U : Nat → Nat) (W L i base d : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hLW : L = W + 1) (hg : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hi0 : 0 < i) (hi : i < W)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hBase : base = 4 ∨ base = 5)
    (hFrame : NineFrame P U W L i base d) (hNine : U i = 9) :
    T U L i = 9 ∧ R U L i = 9 ∧ Q U L i = (9 + d) % 10 ∧
      NineFrame P U W L (i + 1) (9 - base) d := by
  have hCases := actual_boundary P U W L i base d hP hU hT hR hLW hg hPU
    hi0 hi hcU hcT hcR hBase hFrame
  have hRegular :
      T U L i = 9 ∧ R U L i = 9 ∧
      carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 0 ∧
      carry (R U L) (L - (i + 1)) = d ∧ Q U L i = (9 + d) % 10 := by
    rcases hCases with h | h
    · exact h.2
    · have hThree := h.1
      omega
  obtain ⟨hTi,hRi,hUNext,hTNext,hRNext,hQi⟩ := hRegular
  obtain ⟨hPrevious,hLowP,hUL,hTL,hRL,_hUB,_hTB,_hRB⟩ := hFrame
  have hc0 : 1 ≤ 9 - base := by omega
  have hc8 : 9 - base ≤ 8 := by omega
  have hNext : nextColumns P W i = base + (9 - base) := by
    rw [hPU i (by omega), hNine]
    omega
  have hHistory := matched_e_step P W i base (9 - base) hP hi0 hi hg
    hc0 hc8 hPrevious hLowP hNext
  have hULnext : carry U (i + 1) = 1 := by
    change (U i + carry U i) / 10 = 1
    rw [hNine, hUL]
  have hTLnext : carry (T U L) (i + 1) = 1 := by
    change (T U L i + carry (T U L) i) / 10 = 1
    rw [hTi, hTL]
  have hRLnext : carry (R U L) (i + 1) = 1 := by
    change (R U L i + carry (R U L) i) / 10 = 1
    rw [hRi, hRL]
  refine ⟨hTi,hRi,hQi,?_⟩
  change P i = (9 - base) + 9 * carry P (W - i) ∧
    carry P (i + 1) = carry P (W - i) ∧
    carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 1 ∧
    carry (R U L) (i + 1) = 1 ∧
    carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 0 ∧
    carry (R U L) (L - (i + 1)) = d
  exact ⟨hHistory.1,hHistory.2,hULnext,hTLnext,hRLnext,hUNext,hTNext,hRNext⟩

private theorem matched_exit_scalar
    (x base value alpha delta back lowNext : Nat)
    (hx : x ≤ 18) (hBase : base = 4 ∨ base = 5)
    (hValue : value = 3 ∨ value = 4)
    (hAlpha : alpha ≤ 1) (hDelta : delta ≤ 1)
    (hBack : back = (x + delta) / 10)
    (hLow : lowNext = (x + alpha) / 10)
    (hBalance : value + 10 * lowNext = x + base + back) :
    x = 0 ∨ x = 9 := by
  by_cases hSmall : x ≤ 8
  · have hBDiv : (x + delta) / 10 = 0 := Nat.div_eq_of_lt (by omega)
    have hLDiv : (x + alpha) / 10 = 0 := Nat.div_eq_of_lt (by omega)
    rw [hBDiv] at hBack
    rw [hLDiv] at hLow
    left
    omega
  · by_cases hNine : x = 9
    · exact Or.inr hNine
    · have hBDiv : (x + delta) / 10 = 1 := by
        clear hBalance
        omega
      have hLDiv : (x + alpha) / 10 = 1 := by
        clear hBalance
        omega
      rw [hBDiv] at hBack
      rw [hLDiv] at hLow
      omega

private theorem actual_exit_predecessor
    (P U : Nat → Nat) (W i base : Nat)
    (hP : Admissible W P) (hg : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hi0 : 0 < i) (hi : i < W)
    (hBase : base = 4 ∨ base = 5) (hValue : U i = 3 ∨ U i = 4)
    (hPrevious : P (i - 1) = base + 9 * carry P (W - (i - 1)))
    (hLow : carry P i = carry P (W - (i - 1))) :
    P i = 0 ∨ P i = 9 := by
  have hGrowth := growth_identity P W i hP hg hi0 hi
  rw [hPU i (by omega), hPrevious] at hGrowth
  have hColumn := column_equation P i
  rw [hLow] at hColumn
  have hBalance : U i + 10 * carry P (i + 1) =
      P i + base + carry P (W - i) := by
    omega
  have hBack := back_equation P W i hP hi
  have hLowEquation : carry P (i + 1) =
      (P i + carry P (W - (i - 1))) / 10 := by
    change (P i + carry P i) / 10 = _
    rw [hLow]
  exact matched_exit_scalar (P i) base (U i)
    (carry P (W - (i - 1))) (carry P (W - (i + 1)))
    (carry P (W - i)) (carry P (i + 1)) (hP.2.2.1 i hi)
    hBase hValue
    (carry_bounded P W hP.2.2.1 (W - (i - 1)) (Nat.sub_le _ _))
    (carry_bounded P W hP.2.2.1 (W - (i + 1)) (Nat.sub_le _ _))
    hBack hLowEquation hBalance

private theorem corridor_exit_aux
    (P U : Nat → Nat) (W L start selected d : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hLW : L = W + 1) (hg : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hStart0 : 0 < start) (hRoom : selected < W)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hSelected : U selected = 7) (gap : Nat) :
    ∀ i base, start ≤ i → i + gap = selected → (base = 4 ∨ base = 5) →
      NineFrame P U W L i base d →
      ∃ j b, i ≤ j ∧ j ≤ selected ∧ (b = 4 ∨ b = 5) ∧
        NineFrame P U W L j b d ∧ U j ≠ 9 ∧
        (∀ k, i ≤ k → k < j →
          U k = 9 ∧ T U L k = 9 ∧ R U L k = 9 ∧ Q U L k = (9 + d) % 10 ∧
          ∃ c, (c = 4 ∨ c = 5) ∧ NineFrame P U W L k c d ∧
            NineFrame P U W L (k + 1) (9 - c) d) := by
  induction gap with
  | zero =>
      intro i base _hStart hGap hBase hFrame
      have hIsel : i = selected := by omega
      have hNot : U i ≠ 9 := by
        rw [hIsel, hSelected]
        decide
      refine ⟨i,base,Nat.le_refl i,by omega,hBase,hFrame,hNot,?_⟩
      intro k hk hklt
      omega
  | succ gap ih =>
      intro i base hStart hGap hBase hFrame
      by_cases hNine : U i = 9
      · obtain ⟨hTi,hRi,hQi,hNextFrame⟩ :=
          nine_step P U W L i base d hP hU hT hR hLW hg hPU
            (by omega) (by omega) hcU hcT hcR hBase hFrame hNine
        have hNextBase : 9 - base = 4 ∨ 9 - base = 5 := by omega
        obtain ⟨j,b,hNextJ,hJSelected,hB,hF,hNot,hPrefix⟩ :=
          ih (i + 1) (9 - base) (by omega) (by omega) hNextBase hNextFrame
        refine ⟨j,b,by omega,hJSelected,hB,hF,hNot,?_⟩
        intro k hk hklt
        by_cases hki : k = i
        · subst k
          exact ⟨hNine,hTi,hRi,hQi,base,hBase,hFrame,hNextFrame⟩
        · exact hPrefix k (by omega) hklt
      · refine ⟨i,base,Nat.le_refl i,by omega,hBase,hFrame,hNine,?_⟩
        intro k hk hklt
        omega

private theorem first_departure
    (P U : Nat → Nat) (W L start selected d : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hLW : L = W + 1) (hg : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hStart0 : 0 < start) (hStartSelected : start ≤ selected)
    (hRoom : selected < W)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hFrame : NineFrame P U W L start 5 d)
    (hSelected : U selected = 7) :
    ∃ j base, start ≤ j ∧ j < selected ∧ (base = 4 ∨ base = 5) ∧
      NineFrame P U W L j base d ∧
      (∀ k, start ≤ k → k < j →
        U k = 9 ∧ T U L k = 9 ∧ R U L k = 9 ∧ Q U L k = (9 + d) % 10 ∧
        ∃ b, (b = 4 ∨ b = 5) ∧ NineFrame P U W L k b d ∧
          NineFrame P U W L (k + 1) (9 - b) d) ∧
      (U j = 3 ∨ U j = 4) ∧ (base = 5 → U j = 4) ∧
      (P j = 0 ∨ P j = 9) ∧ DepartureRows U L j d := by
  obtain ⟨j,base,hStartJ,hJSelected,hBase,hF,hNot,hPrefix⟩ :=
    corridor_exit_aux P U W L start selected d hP hU hT hR hLW hg hPU
      hStart0 hRoom hcU hcT hcR hSelected (selected - start)
      start 5 (Nat.le_refl start) (by omega) (Or.inr rfl) hFrame
  have hj0 : 0 < j := by omega
  have hjW : j < W := by omega
  have hCases := actual_boundary P U W L j base d hP hU hT hR hLW hg hPU
    hj0 hjW hcU hcT hcR hBase hF
  have hRows : DepartureRows U L j d := by
    rcases hCases with h | h
    · left
      have hValue : U j = 4 := by
        rcases h.1 with hFour | hNine
        · exact hFour
        · exact False.elim (hNot hNine)
      exact ⟨hValue,h.2⟩
    · exact Or.inr h
  have hValues : U j = 3 ∨ U j = 4 := by
    rcases hRows with h | h
    · exact Or.inr h.1
    · exact Or.inl h.1
  have hStrict : j < selected := by
    by_cases heq : j = selected
    · have hv : U j = 7 := by rw [heq,hSelected]
      omega
    · omega
  have hLower := matched_lower P U W j base hP hg hPU hj0 hjW hF.1
  have hFive : base = 5 → U j = 4 := by
    intro hb
    omega
  have hPj := actual_exit_predecessor P U W j base hP hg hPU
    hj0 hjW hBase hValues hF.1 hF.2.1
  exact ⟨j,base,hStartJ,hStrict,hBase,hF,hPrefix,hValues,hFive,hPj,hRows⟩

private theorem incoming_base_five
    (P U : Nat → Nat) (W : Nat)
    (hP : Admissible W P) (hW : 16 ≤ W) (hg : carry P W = 1)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hP8 : P 8 = 8) (hPLow8 : carry P 8 = 0)
    (hP9 : P 9 = 9) (hPHigh10 : carry P (W - 10) = 0)
    (hU10 : U 10 = 14) :
    P 10 = 5 ∧ carry P 11 = carry P (W - 10) := by
  have hi9 : 9 < W := by omega
  have hi10 : 10 < W := by omega
  have hPLow9 : carry P 9 = 0 := by
    change (P 8 + carry P 8) / 10 = 0
    rw [hP8,hPLow8]
  have hPLow10 : carry P 10 = 0 := by
    change (P 9 + carry P 9) / 10 = 0
    rw [hP9,hPLow9]
  have hPRec10 : 0 = (P 10 + carry P (W - 11)) / 10 := by
    have h := back_equation P W 10 hP hi10
    simpa only [hPHigh10] using h
  have hPDelay9 : extended P W (W - 10) = 9 := by
    have h := folded_delay_update P W 9 hi9 hP.2.2.2.1
    simpa only [Nat.sub_sub,hP9,hPHigh10] using h
  have hUEmit10 := folded_emission_overflow P W 10 hi10 hg
  rw [hPU 10 (by omega),hU10,hPLow10,Nat.add_zero,hPDelay9] at hUEmit10
  have hP10 : P 10 = 5 :=
    predecessor_five (P 10) (carry P (W - 11)) hPRec10 hUEmit10
  refine ⟨hP10,?_⟩
  change (P 10 + carry P 10) / 10 = carry P (W - 10)
  rw [hP10,hPLow10,hPHigh10]

private theorem incoming_to_fourteen
    (P U : Nat → Nat) (W : Nat)
    (hP : Admissible W P) (hW : 16 ≤ W) (hg : carry P W = 1)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hP10 : P 10 = 5) (hLow11 : carry P 11 = carry P (W - 10))
    (hBack10 : carry P (W - 10) = 0)
    (hU11 : U 11 = 9) (hU12 : U 12 = 9)
    (hU13 : U 13 = 9) (hU14 : U 14 = 9) :
    P 14 = 5 + 9 * carry P (W - 14) ∧
      carry P 15 = carry P (W - 14) := by
  have hPrev11 : P (11 - 1) = 5 + 9 * carry P (W - (11 - 1)) := by
    change P 10 = 5 + 9 * carry P (W - 10)
    rw [hP10,hBack10]
  have hNext11 : nextColumns P W 11 = 5 + 4 := by rw [hPU 11 (by omega),hU11]
  have h11 := matched_e_step P W 11 5 4 hP (by decide) (by omega) hg
    (by decide) (by decide) hPrev11 hLow11 hNext11
  have hNext12 : nextColumns P W 12 = 4 + 5 := by rw [hPU 12 (by omega),hU12]
  have h12 := matched_e_step P W 12 4 5 hP (by decide) (by omega) hg
    (by decide) (by decide) h11.1 h11.2 hNext12
  have hNext13 : nextColumns P W 13 = 5 + 4 := by rw [hPU 13 (by omega),hU13]
  have h13 := matched_e_step P W 13 5 4 hP (by decide) (by omega) hg
    (by decide) (by decide) h12.1 h12.2 hNext13
  have hNext14 : nextColumns P W 14 = 4 + 5 := by rw [hPU 14 (by omega),hU14]
  exact matched_e_step P W 14 4 5 hP (by decide) (by omega) hg
    (by decide) (by decide) h13.1 h13.2 hNext14

private theorem physical_entry
    (P U : Nat → Nat) (W L : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hL : 15 ≤ L)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hFourth : FourteenFourthColumn U L) (hU14 : U 14 = 9)
    (hPrevious : P 14 = 5 + 9 * carry P (W - 14))
    (hLow : carry P 15 = carry P (W - 14)) :
    ∃ d, d ≤ 1 ∧ NineFrame P U W L 15 5 d ∧
      ((Q U L 9 = 1 ∧ d = 0) ∨ (Q U L 9 = 2 ∧ d = 1)) := by
  have hi14 : 14 < L := by omega
  have hRegular :
      T U L 14 = 9 ∧ R U L 14 = 9 ∧
      carry U (L - 15) = 0 ∧ carry (T U L) (L - 15) = 0 ∧
      ((Q U L 9 = 1 ∧ Q U L 14 = 9 ∧ carry (R U L) (L - 15) = 0) ∨
       (Q U L 9 = 2 ∧ Q U L 14 = 0 ∧ carry (R U L) (L - 15) = 1)) := by
    rcases hFourth with h | h
    · exact h.2
    · have hThree := h.1
      omega
  obtain ⟨hT14,hR14,hUB,hTB,hJoin⟩ := hRegular
  have hULow14 : carry U 14 = 1 := by
    have hbit := carry_bounded U L hU.2.2.1 14 (by omega)
    have he0 : T U L 14 = (U 14 + carry U 14) % 10 +
        (U 14 + carry U (L - 15)) % 10 := by
      simpa only [T,Nat.sub_sub] using
        folded_emission_no_overflow U L 14 hi14 hU.2.2.2.1 hcU
    have he : 9 = (9 + carry U 14) % 10 + (9 + 0) % 10 := by
      simpa only [hU14,hT14,hUB] using he0
    omega
  have hTLow14 : carry (T U L) 14 = 1 := by
    have hbit := carry_bounded (T U L) L hT.2.2.1 14 (by omega)
    have he0 : R U L 14 = (T U L 14 + carry (T U L) 14) % 10 +
        (T U L 14 + carry (T U L) (L - 15)) % 10 := by
      simpa only [R,Nat.sub_sub] using
        folded_emission_no_overflow (T U L) L 14 hi14 hT.2.2.2.1 hcT
    have he : 9 = (9 + carry (T U L) 14) % 10 + (9 + 0) % 10 := by
      simpa only [hT14,hR14,hTB] using he0
    omega
  have hRLow14 : carry (R U L) 14 = 1 := by
    have hbit := carry_bounded (R U L) L hR.2.2.1 14 (by omega)
    have he : Q U L 14 = (R U L 14 + carry (R U L) 14) % 10 +
        (R U L 14 + carry (R U L) (L - 15)) % 10 := by
      simpa only [Q,Nat.sub_sub] using
        folded_emission_no_overflow (R U L) L 14 hi14 hR.2.2.2.1 hcR
    rcases hJoin with ⟨_hq9,hq14,hc14⟩ | ⟨_hq9,hq14,hc14⟩
    · have he' : 9 = (9 + carry (R U L) 14) % 10 + (9 + 0) % 10 := by
        simpa only [hR14,hq14,hc14] using he
      omega
    · have he' : 0 = (9 + carry (R U L) 14) % 10 + (9 + 1) % 10 := by
        simpa only [hR14,hq14,hc14] using he
      omega
  have hULow15 : carry U 15 = 1 := by
    change (U 14 + carry U 14) / 10 = 1
    rw [hU14,hULow14]
  have hTLow15 : carry (T U L) 15 = 1 := by
    change (T U L 14 + carry (T U L) 14) / 10 = 1
    rw [hT14,hTLow14]
  have hRLow15 : carry (R U L) 15 = 1 := by
    change (R U L 14 + carry (R U L) 14) / 10 = 1
    rw [hR14,hRLow14]
  refine ⟨carry (R U L) (L - 15),
    carry_bounded (R U L) L hR.2.2.1 (L - 15) (Nat.sub_le _ _),?_,?_⟩
  · exact ⟨hPrevious,hLow,hULow15,hTLow15,hRLow15,hUB,hTB,rfl⟩
  · rcases hJoin with h | h
    · exact Or.inl ⟨h.1,h.2.2⟩
    · exact Or.inr ⟨h.1,h.2.2⟩

private theorem actual_first_departure
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hQ : Q (columnSum d L) L 0 = 11)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hQone : Q (columnSum d L) L 1 = 2)
    (hUthree : columnSum d L 3 = 10) :
    columnSum d L 4 = 9 → columnSum d L 5 = 8 →
    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →
    FourteenTwoColumnPlateau (columnSum d L) L →
    FourteenThirdColumn (columnSum d L) L →
    FourteenFourthColumn (columnSum d L) L →
    columnSum d L 10 = 14 → columnSum d L 14 = 9 →
    NineFirstDeparture t (columnSum d L) L := by
  intro hUfour hUfive hUseven hUeight hUnine hTwo hThird hFourth hUten hU14
  have hResidual :=
    OuterElevenActual196Residual.actual196_0001000_residual
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal
  have hUone : columnSum d L 1 = 7 := by
    rcases hResidual with h | h | h
    · have hq0 := h.1
      omega
    · exact h.2.2.2.1
    · omega
  have hContinuation :=
    OuterElevenTenNinthEightContinuation.actual196_0001000_ten_ninth_eight_continuation
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
  rcases hContinuation with hsmall | ⟨_hUfour,_hLeight,_hUsixBound,hCases⟩
  · exact False.elim ((by decide : ¬ (9 : Nat) ≤ 8)
      (by simpa only [hUfour] using hsmall))
  · rcases hCases with hEight | hNine
    · obtain ⟨_hUfive,_hUsix,_hAzero,_hBzero,_hCone,_hDone,
        _hQthree,_hQfour,_hQfive,_hQlarge,_hLten,_hNextCases,
        a,p,V,W,ha,hp,hVeight,hWV,hLW,hGrowA,hGrowP,
        hAP,hPU,hGrand,hPred,_hPcut⟩ := hEight
      have hAad : Admissible V (columnSum a V) :=
        NormalizationBridge.canonical_admissible (orbit 196 (t - 2)) a V ha
      have hPad : Admissible W (columnSum p W) :=
        NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp
      have hGrand' : [columnSum a V 0,columnSum a V 1,columnSum a V 2,columnSum a V 3,
          columnSum a V 4,columnSum a V 5,columnSum a V 6,columnSum a V 7] =
          [9,16,11,9,7,2,9,11] := by
        simpa only [hUseven] using hGrand
      have hPred' : [columnSum p W 0,columnSum p W 1,columnSum p W 2,columnSum p W 3,
          columnSum p W 4,columnSum p W 5,columnSum p W 6,columnSum p W 7] =
          [10,6,9,1,17,9,12,1] := by
        simpa only [hUseven] using hPred
      obtain ⟨hA0,hA1,hA2,hA3,hA4,hA5,hA6,hA7⟩ :=
        first_eight_coordinates (columnSum a V) 9 16 11 9 7 2 9 11 hGrand'
      obtain ⟨hP0,hP1,hP2,hP3,hP4,hP5,hP6,hP7⟩ :=
        first_eight_coordinates (columnSum p W) 10 6 9 1 17 9 12 1 hPred'
      have hV15 : 15 ≤ V := grand_width_fifteen (columnSum a V) V 4 hAad hVeight
        (by decide) hA1 hA2 hA4 hA5 hA6 hA7
      have hW16 : 16 ≤ W := by omega
      have hL17 : 17 ≤ L := by omega
      have hIncoming := incoming_four_nine
        (columnSum a V) (columnSum p W) (columnSum d L) V W
        hAad hPad hV15 hWV hGrowA hGrowP
        hA0 hA1 hA2 hA3 hA4 hA5 hA6 hA7 hP0 hP1 hP2 hP3 hP4 hP5 hP6 hP7
        hAP hPU hUeight
      obtain ⟨_hA8,hP8,_hP9lo,_hP9hi,_h9,_h14,_h16,h17,_h18⟩ := hIncoming
      obtain ⟨hP9,hPHigh10⟩ := h17 hUnine
      have hPLow8 : carry (columnSum p W) 8 = 0 := by
        simp only [carry,hP0,hP1,hP2,hP3,hP4,hP5,hP6,hP7]
      obtain ⟨hP10,hLow11⟩ := incoming_base_five (columnSum p W) (columnSum d L) W
        hPad hW16 hGrowP hPU hP8 hPLow8 hP9 hPHigh10 hUten
      obtain ⟨hPrevious,hLow15⟩ :=
        incoming_to_fourteen (columnSum p W) (columnSum d L) W
          hPad hW16 hGrowP hPU hP10 hLow11 hPHigh10
          hTwo.1 hTwo.2.1 hThird.1 hU14
      have hUad : Admissible L (columnSum d L) :=
        NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
      have hTad : Admissible L (T (columnSum d L) L) := by
        simpa only [T,nextWidth,hcU,if_true] using
          NormalizationBridge.admissible_next (columnSum d L) L hUad
      have hRad : Admissible L (R (columnSum d L) L) := by
        simpa only [R,nextWidth,hcT,if_true] using
          NormalizationBridge.admissible_next (T (columnSum d L) L) L hTad
      obtain ⟨z,hz,hEntry,hJoin⟩ := physical_entry (columnSum p W) (columnSum d L) W L
        hUad hTad hRad (by omega) hcU hcT hcR hFourth hU14 hPrevious hLow15
      have hSelected : columnSum d L (W - 1) = 7 := by
        have hs := hUad.2.2.2.1 1 (by omega)
        have hind : L - 1 - 1 = W - 1 := by omega
        rw [hind] at hs
        exact hs.symm.trans hUone
      obtain ⟨j,base,hStart,hStrict,hBase,hFrame,hPrefix,hValues,hFive,hPj,hRows⟩ :=
        first_departure (columnSum p W) (columnSum d L) W L 15 (W - 1) z
          hPad hUad hTad hRad hLW hGrowP hPU (by decide) (by omega) (by omega)
          hcU hcT hcR hEntry hSelected
      exact ⟨a,p,V,W,j,base,z,ha,hp,hV15,hWV,hLW,hGrowA,hGrowP,hAP,hPU,
        hStart,hStrict,hBase,hz,hFrame,hJoin,hPrefix,hValues,hFive,hPj,hRows⟩
    · have hcontr : (8 : Nat) = 9 := hUfive.symm.trans hNine.1
      exact False.elim ((by decide : (8 : Nat) ≠ 9) hcontr)

theorem actual196_0001000_ten_eight_seventeen_fourteen_nine_first_departure
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hQ : Q (columnSum d L) L 0 = 11)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hQone : Q (columnSum d L) L 1 = 2)
    (hUthree : columnSum d L 3 = 10) :
    columnSum d L 4 = 9 → columnSum d L 5 = 8 →
    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →
    (
    (
    (
    (
    (
    ((OuterElevenTenEightSeventeenNineteenSupport.NineteenSupport (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10)) ∧
    (Q (columnSum d L) L 9 = 4 →
      OuterElevenTenEightSeventeenTwentySupport.NinePlateau
        (nextColumns (Q (columnSum d L) L) L) (L + 1) ∧
      QFourTwelfthSupport (columnSum d L 10) (columnSum d L 11)
        (Q (columnSum d L) L 11)
        (carry (columnSum d L) (L - 12))
        (carry (T (columnSum d L) L) (L - 12))
        (carry (R (columnSum d L) L) (L - 12)))) ∧
    SeventeenSupport (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10)) ∧
    (Q (columnSum d L) L 9 = 1 ∨ Q (columnSum d L) L 9 = 2) ∧
    Q (columnSum d L) L 9 ≠ 4 ∧
    columnSum d L 10 ≤ columnSum d L 11 + 9) ∧
    TwelveSupport (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10)) ∧
    (columnSum d L 10 ≤ columnSum d L 11 + 9 ∧
      columnSum d L 11 ≤ columnSum d L 10 + 1)
    ) ∧
    (columnSum d L 10 = 14 → FourteenTwoColumnPlateau (columnSum d L) L)
    ) ∧
    (columnSum d L 10 = 14 → FourteenThirdColumn (columnSum d L) L)
    ) ∧
    (columnSum d L 10 = 14 → FourteenFourthColumn (columnSum d L) L)
    ) ∧
    (columnSum d L 10 = 14 →
      Q (columnSum d L) L 14 ≠ 12 ∧ Q (columnSum d L) L 14 ≠ 17)
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 9 →
      NineFirstDeparture t (columnSum d L) L) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hOld :=
    OuterElevenTenEightSeventeenFourteenFourthColumnPruning.actual196_0001000_ten_eight_seventeen_fourteen_fourth_column_pruning
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  refine ⟨hOld,?_⟩
  intro hUten hU14
  exact actual_first_departure t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
    hUfour hUfive hUseven hUeight hUnine
    (hOld.1.1.1.2 hUten) (hOld.1.1.2 hUten) (hOld.1.2 hUten) hUten hU14

#print axioms actual196_0001000_ten_eight_seventeen_fourteen_nine_first_departure

end P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenNineFirstDeparture
