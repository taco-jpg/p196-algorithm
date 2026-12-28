import UpperTenSuccessor
namespace P196.Research.UpperTenRefinements
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NineMatchedAncestorPorts
open P196.Research.UniformOneBoundary P196.Research.NormalOneFourteenExit
open P196.Research.NormalOneFourteenCompletePorts P196.Research.FrameHighExitNext
open P196.Research.NormalOneFourteenFiltered
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

open P196.Research.NormalOneFourteenNextAncestor

open P196.Research.NormalOneFourteenWrapFilter

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

open P196.Research.UpperTenSuccessor

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc


def UpperFiveRows (t r q a b c : Nat) : Prop :=
  (t = 11 ∧ r = 2 ∧ q = 5 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
  (t = 11 ∧ r = 2 ∧ q = 6 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
  (t = 11 ∧ r = 3 ∧ q = 7 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
  (t = 12 ∧ r = 4 ∧ q = 9 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
  (t = 12 ∧ r = 4 ∧ q = 10 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
  (t = 12 ∧ r = 5 ∧ q = 11 ∧ a = 1 ∧ b = 1 ∧ c = 0)

def UpperFiveHighProfiles (q t r z a b c : Nat) : Prop :=
  (q = 9 ∧ t = 9 ∧ r = 9 ∧ z = 18 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
  (q = 10 ∧ t = 9 ∧ r = 9 ∧ z = 9 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
  (q = 11 ∧ t = 9 ∧ r = 0 ∧ (z = 0 ∨ z = 1) ∧ a = 1 ∧ b = 1 ∧ c = z)

private theorem upper_five_rows_scalar (t r q a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (ht : t = 6 + (5 + a) % 10)
    (hr : r = t % 10 + (t + b) % 10)
    (hq : q = (r + 1) % 10 + (r + c) % 10)
    (hfilter : ¬ HighExitBad 14 q) : UpperFiveRows t r q a b c := by
  have ac : a = 0 ∨ a = 1 := by omega
  have bc : b = 0 ∨ b = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> simp_all [UpperFiveRows,HighExitBad]

private theorem small_next_zero_cuts_scalar (u t r x y z a b c : Nat)
    (hu : u ≤ 1) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (ha : a = (u + x) / 10) (hb : b = (t + y) / 10) (hc : c = (r + z) / 10)
    (ht : t = u % 10 + (u + x) % 10)
    (hr : r = (t + 1) % 10 + (t + y) % 10) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have ut : u % 10 = u := Nat.mod_eq_of_lt (by omega)
  have ux : (u + x) % 10 = u + x := Nat.mod_eq_of_lt (by omega)
  rw [ut,ux] at ht
  have tBound : t ≤ 3 := by omega
  have t1 : (t + 1) % 10 = t + 1 := Nat.mod_eq_of_lt (by omega)
  have ty : (t + y) % 10 = t + y := Nat.mod_eq_of_lt (by omega)
  rw [t1,ty] at hr
  omega

private theorem nine_reflected_bit (k b : Nat) (hb : b ≤ 1) (hk : k = (9 + b) / 10) : b = k := by omega

private theorem exact_bit_cases (b : Nat) (hb : b ≤ 1) : b = 0 ∨ b = 1 := by omega

private theorem upper_high_next_scalar (t r q a b c u v w z x y d : Nat)
    (rows : UpperFiveRows t r q a b c) (hqh : 9 ≤ q) (hu : u ≤ 9)
    (hx : x ≤ 1) (hy : y ≤ 1) (hd : d ≤ 1)
    (ha : a = (u + x) / 10) (hb : b = (v + y) / 10) (hc : c = (w + d) / 10)
    (hv : v = u % 10 + (u + x) % 10)
    (hw : w = (v + 1) % 10 + (v + y) % 10)
    (hz : z = w % 10 + (w + d) % 10) :
    u = 9 ∧ x = 1 ∧ UpperFiveHighProfiles q v w z x y d := by
  have aOne : a = 1 := by
    clear hu hx hy hd ha hb hc hv hw hz
    rcases rows with h | h | h | h | h | h <;> omega
  have uNine : u = 9 := by
    clear rows hqh hy hd hb hc hv hw hz
    omega
  have xOne : x = 1 := by
    clear rows hqh hy hd hb hc hv hw hz
    omega
  subst u x
  simp only [Nat.reduceAdd,Nat.reduceMod] at hv
  subst v
  have current : (q = 9 ∧ b = 0 ∧ c = 0) ∨ (q = 10 ∧ b = 0 ∧ c = 1) ∨
      (q = 11 ∧ b = 1 ∧ c = 0) := by
    clear hu hx hy hd ha hb hc hw hz aOne
    rcases rows with h | h | h | h | h | h <;> omega
  have yEq : y = b := nine_reflected_bit b y hy hb
  rcases current with ⟨q9,b0,c0⟩ | ⟨q10,b0,c1⟩ | ⟨q11,b1,_c0⟩
  · have y0 : y = 0 := yEq.trans b0
    have w9 : w = 9 := by simpa only [y0,Nat.reduceAdd,Nat.reduceMod] using hw
    have dEq : d = c := nine_reflected_bit c d hd (by simpa only [w9] using hc)
    have d0 : d = 0 := dEq.trans c0
    have z18 : z = 18 := by simpa only [w9,d0,Nat.reduceAdd,Nat.reduceMod] using hz
    exact ⟨rfl,rfl,Or.inl ⟨q9,rfl,w9,z18,rfl,y0,d0⟩⟩
  · have y0 : y = 0 := yEq.trans b0
    have w9 : w = 9 := by simpa only [y0,Nat.reduceAdd,Nat.reduceMod] using hw
    have dEq : d = c := nine_reflected_bit c d hd (by simpa only [w9] using hc)
    have d1 : d = 1 := dEq.trans c1
    have z9 : z = 9 := by simpa only [w9,d1,Nat.reduceAdd,Nat.reduceMod] using hz
    exact ⟨rfl,rfl,Or.inr (Or.inl ⟨q10,rfl,w9,z9,rfl,y0,d1⟩)⟩
  · have y1 : y = 1 := yEq.trans b1
    have w0 : w = 0 := by simpa only [y1,Nat.reduceAdd,Nat.reduceMod] using hw
    have zEq : z = d := by
      simpa only [w0,Nat.zero_mod,Nat.zero_add,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hd (by decide : 1 < 10))] using hz
    have zCases : z = 0 ∨ z = 1 := by
      rcases exact_bit_cases d hd with d0 | d1
      · exact Or.inl (zEq.trans d0)
      · exact Or.inr (zEq.trans d1)
    exact ⟨rfl,rfl,Or.inr (Or.inr ⟨q11,rfl,w0,zCases,rfl,y1,zEq.symm⟩)⟩

private theorem upper_five_row_bounds (t r q a b c : Nat) (rows : UpperFiveRows t r q a b c) :
    11 ≤ t ∧ t ≤ 12 ∧ r ≤ 5 := by
  rcases rows with h | h | h | h | h | h <;> omega

private theorem upper_five_div_t (t : Nat) (hlo : 11 ≤ t) (hhi : t ≤ 12) : t / 10 = 1 := by omega

private theorem upper_five_div_r (r : Nat) (hhi : r ≤ 5) : (r + 1) / 10 = 0 := by omega

private theorem upper_five_zero_cuts (t r q a b c : Nat) (rows : UpperFiveRows t r q a b c)
    (cuts : a = 0 ∧ b = 0 ∧ c = 0) :
    t = 11 ∧ r = 2 ∧ q = 5 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  rcases rows with h | h | h | h | h | h <;> omega

theorem same_upper_five_next_profiles
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hi : i + 1 < L) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hUi : U i = 5) (hUl : carry U i = 1)
    (hTl : carry (T U L) i = 0) (hRl : carry (R U L) i = 1)
    (hfilter : ¬ HighExitBad 14 (Q U L i)) (hNext : U (i + 1) ≤ 9) :
    UpperFiveRows (T U L i) (R U L i) (Q U L i)
      (carry U (L - (i + 1))) (carry (T U L) (L - (i + 1))) (carry (R U L) (L - (i + 1))) ∧
    carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 0 ∧
    (U (i + 1) ≤ 1 → T U L i = 11 ∧ R U L i = 2 ∧ Q U L i = 5 ∧
      carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 0 ∧
      carry (R U L) (L - (i + 1)) = 0) ∧
    (9 ≤ Q U L i → U (i + 1) = 9 ∧ carry U (L - (i + 2)) = 1 ∧
      UpperFiveHighProfiles (Q U L i) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
        (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))) := by
  have bitU := row_bit U L (L - (i + 1)) hU (Nat.sub_le _ _)
  have bitT := row_bit (T U L) L (L - (i + 1)) hT (Nat.sub_le _ _)
  have bitR := row_bit (R U L) L (L - (i + 1)) hR (Nat.sub_le _ _)
  have et : T U L i = 6 + (5 + carry U (L - (i + 1))) % 10 := by
    simpa only [T,hUi,hUl,Nat.reduceAdd,Nat.reduceMod] using row_ng U L i hU (Nat.lt_of_succ_lt hi) hcU
  have er : R U L i = T U L i % 10 + (T U L i + carry (T U L) (L - (i + 1))) % 10 := by
    simpa only [R,hTl,Nat.add_zero] using row_ng (T U L) L i hT (Nat.lt_of_succ_lt hi) hcT
  have eq : Q U L i = (R U L i + 1) % 10 + (R U L i + carry (R U L) (L - (i + 1))) % 10 := by
    simpa only [Q,hRl] using row_ng (R U L) L i hR (Nat.lt_of_succ_lt hi) hcR
  have rows := upper_five_rows_scalar (T U L i) (R U L i) (Q U L i)
    (carry U (L - (i + 1))) (carry (T U L) (L - (i + 1))) (carry (R U L) (L - (i + 1)))
    bitU bitT bitR et er eq hfilter
  have bounds := upper_five_row_bounds (T U L i) (R U L i) (Q U L i)
    (carry U (L - (i + 1))) (carry (T U L) (L - (i + 1))) (carry (R U L) (L - (i + 1))) rows
  have ul : carry U (i + 1) = 0 := by rw [row_low U i,hUi,hUl]
  have tl : carry (T U L) (i + 1) = 1 := by
    rw [row_low (T U L) i,hTl,Nat.add_zero]
    exact upper_five_div_t (T U L i) bounds.1 bounds.2.1
  have rl : carry (R U L) (i + 1) = 0 := by
    rw [row_low (R U L) i,hRl]
    exact upper_five_div_r (R U L i) bounds.2.2
  have eu : carry U (L - (i + 1)) =
      (U (i + 1) + carry U (L - (i + 2))) / 10 := row_high U L (i + 1) hU hi
  have eut : carry (T U L) (L - (i + 1)) =
      (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 := row_high (T U L) L (i + 1) hT hi
  have eur : carry (R U L) (L - (i + 1)) =
      (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 := row_high (R U L) L (i + 1) hR hi
  have emitT : T U L (i + 1) = U (i + 1) % 10 +
      (U (i + 1) + carry U (L - (i + 2))) % 10 := by
    simpa only [T,ul,Nat.add_zero] using row_ng U L (i + 1) hU hi hcU
  have emitR : R U L (i + 1) = (T U L (i + 1) + 1) % 10 +
      (T U L (i + 1) + carry (T U L) (L - (i + 2))) % 10 := by
    simpa only [R,tl] using row_ng (T U L) L (i + 1) hT hi hcT
  have emitQ : Q U L (i + 1) = R U L (i + 1) % 10 +
      (R U L (i + 1) + carry (R U L) (L - (i + 2))) % 10 := by
    simpa only [Q,rl,Nat.add_zero] using row_ng (R U L) L (i + 1) hR hi hcR
  have bu := row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _)
  have bt := row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _)
  have br := row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)
  refine ⟨rows,ul,tl,rl,?_,?_⟩
  · intro small
    have cuts := small_next_zero_cuts_scalar (U (i + 1)) (T U L (i + 1)) (R U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))
      (carry U (L - (i + 1))) (carry (T U L) (L - (i + 1))) (carry (R U L) (L - (i + 1)))
      small bu bt br eu eut eur emitT emitR
    exact upper_five_zero_cuts (T U L i) (R U L i) (Q U L i)
      (carry U (L - (i + 1))) (carry (T U L) (L - (i + 1))) (carry (R U L) (L - (i + 1))) rows cuts
  · intro qHigh
    exact upper_high_next_scalar (T U L i) (R U L i) (Q U L i)
      (carry U (L - (i + 1))) (carry (T U L) (L - (i + 1))) (carry (R U L) (L - (i + 1)))
      (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))
      rows qHigh hNext bu bt br eu eut eur emitT emitR emitQ

theorem same_u26_nine_one_fourteen_upper_ten_refinements
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24))
    (hAl25 : carry A 25 = carry A (V - 24))
    (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17)
    (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9)
    (hU24 : U 24 = 17) (hT24 : T U L 24 = 14)
    (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9)
    (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9)
    (hUh26 : carry U (L - 26) = 0)
    (hTh26 : carry (T U L) (L - 26) = 0)
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hFourteen : U 29 = 14) :
    (((((((P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ Matched A V 29 0 ∧
    carry U 30 = 1 ∧ carry (T U L) 30 = 0 ∧ carry (R U L) 30 = 1 ∧
    FourteenNextValues (Q U L 29) (U 30) ∧
    ((32 ≤ V ∧ 34 ≤ L ∧ P 30 ≤ 7 ∧ U 30 = P 30 + 4 ∧
      carry P (W - 30) = 0 ∧ Matched A V 30 (P 30)) ∨
     (Q U L 29 = 14 ∧ P 30 = 10 ∧ U 30 = 5 ∧ A 30 = 9 ∧
      carry A (V - 29) = 0 ∧ carry A (V - 30) = 1 ∧ carry A (V - 31) = 1 ∧
      carry A 31 = 0 ∧ carry P (W - 30) = 1))) ∧
    32 ≤ V ∧ 34 ≤ L ∧ FourteenAncestorRows (Q U L 29) (P 30)) ∧
    ¬ HighExitBad (Q U L 29) (Q U L 30)) ∧
    FourteenFilteredRows (Q U L 29) (U 30) (T U L 30) (R U L 30) (Q U L 30) (carry U (L - 31)) (carry (T U L) (L - 31)) (carry (R U L) (L - 31)) ∧
    (P 30 = 10 → 33 ≤ V ∧ 35 ≤ L)) ∧
    (P 30 ≤ 7 → P 30 ≤ P (30 + 1) + 1 ∧ P (30 + 1) ≤ P 30 + 10 ∧
    P 30 ≤ U (30 + 1) ∧ U (30 + 1) ≤ P 30 + 10 ∧
    ((P 30 ≤ P (30 + 1) ∧ P (30 + 1) ≤ P 30 + 9 ∧
      Matched A V (30 + 1) (P (30 + 1) - P 30) ∧ 30 + 2 < V ∧ 30 + 4 < L) ∨
     (0 < P 30 ∧ P (30 + 1) + 1 = P 30 ∧ U (30 + 1) + 1 = 2 * P 30 ∧
      A (30 + 1) = 9 ∧ carry A (V - 30) = 1 ∧ carry A (V - (30 + 1)) = 0 ∧
      carry A (V - (30 + 2)) = 0 ∧ carry A (30 + 2) = 1 ∧
      carry P (W - (30 + 1)) = 0) ∨
     (P (30 + 1) = P 30 + 10 ∧ U (30 + 1) = 2 * P 30 + 1 ∧
      A (30 + 1) = 9 ∧ carry A (V - 30) = 0 ∧ carry A (V - (30 + 1)) = 1 ∧
      carry A (V - (30 + 2)) = 1 ∧ carry A (30 + 2) = 0 ∧
      carry P (W - (30 + 1)) = 1 ∧ 30 + 4 ≤ V ∧ 30 + 6 ≤ L)))) ∧
    (P 30 ≤ 7 →
      (P 31 = P 30 + 10 → FourteenWrapRows 7 (Q U L 29) (U 30) (T U L 30) (R U L 30) (Q U L 30) (carry U (L - 31)) (carry (T U L) (L - 31)) (carry (R U L) (L - 31))) ∧
      (P 31 + 1 = P 30 → FourteenWrapRows 9 (Q U L 29) (U 30) (T U L 30) (R U L 30) (Q U L 30) (carry U (L - 31)) (carry (T U L) (L - 31)) (carry (R U L) (L - 31))))) ∧
    (P 30 = 10 →
    9 ≤ A 31 ∧ P 31 ≤ 9 ∧ U 31 ≤ 9 ∧
    ((A 31 = 9 ∧ P 31 = 9 ∧ U 31 ≤ 1 ∧
      carry A (V - 32) = 1 ∧ carry A 32 = 0 ∧
      carry P (W - 31) = U 31 ∧ carry P 32 = 1 ∧
      34 ≤ V ∧ 36 ≤ L) ∨
     (10 ≤ A 31 ∧ P 31 + 10 = A 31 ∧
      U 31 + 9 = A 31 ∧ carry P (W - 31) = 0 ∧
      Matched A V 31 (A 31 - 9) ∧ carry P 32 = 0 ∧
      32 < V ∧ 34 < L)))) ∧
    (P 30 = 10 → Q U L 29 = 14 ∧ U 30 = 5 ∧
    UpperFiveRows (T U L 30) (R U L 30) (Q U L 30)
      (carry U (L - 31)) (carry (T U L) (L - 31)) (carry (R U L) (L - 31)) ∧
    carry U 31 = 0 ∧ carry (T U L) 31 = 1 ∧ carry (R U L) 31 = 0 ∧
    (A 31 = 9 → U 31 ≤ 1 ∧ T U L 30 = 11 ∧ R U L 30 = 2 ∧ Q U L 30 = 5 ∧
      carry U (L - 31) = 0 ∧ carry (T U L) (L - 31) = 0 ∧ carry (R U L) (L - 31) = 0) ∧
    (9 ≤ Q U L 30 → U 31 = 9 ∧ A 31 = 18 ∧ P 31 = 8 ∧
      Matched A V 31 9 ∧ carry P 32 = 0 ∧ carry U (L - 32) = 1 ∧
      UpperFiveHighProfiles (Q U L 30) (T U L 31) (R U L 31) (Q U L 31)
        (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32)))) := by
  have previous := same_u26_nine_one_fourteen_upper_ten_successor A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen
  refine ⟨previous,?_⟩
  intro pTen
  have wrap := previous.1
  obtain ⟨⟨⟨older,_v32,_l34,_ancestor⟩,filter⟩,_rows,room⟩ := wrap.1.1
  obtain ⟨_p25,_v31,_l33,_p28,_p29,_match29,ul30,tl30,rl30,_values,ports⟩ := older
  have current : Q U L 29 = 14 ∧ U 30 = 5 := by
    rcases ports with normal | upper
    · have bound : P 30 ≤ 7 := normal.2.2.1
      exact False.elim ((by decide : ¬ (10 ≤ 7)) (pTen ▸ bound))
    · exact ⟨upper.1,upper.2.2.1⟩
  have width := room pTen
  have upperNext := previous.2 pTen
  have sameFilter : ¬ HighExitBad 14 (Q U L 30) := by simpa only [current.1] using filter
  have profiles := same_upper_five_next_profiles U L 30 hU hT hR (Nat.lt_of_lt_of_le (by decide : 31 < 35) width.2) hcU hcT hcR
    current.2 ul30 tl30 rl30 sameFilter upperNext.2.2.1
  simp only [Nat.reduceAdd] at profiles
  obtain ⟨rows,ul31,tl31,rl31,small,next⟩ := profiles
  refine ⟨current.1,current.2,rows,ul31,tl31,rl31,?_,?_⟩
  · intro aNine
    have uSmall : U 31 ≤ 1 := by
      rcases upperNext.2.2.2 with lower | higher
      · exact lower.2.2.1
      · have aTen : 10 ≤ A 31 := higher.1
        exact False.elim ((by decide : ¬ (10 ≤ 9)) (aNine ▸ aTen))
    exact ⟨uSmall,small uSmall⟩
  · intro qHigh
    obtain ⟨uNine,uBack,highProfiles⟩ := next qHigh
    rcases upperNext.2.2.2 with lower | higher
    · have bound : U 31 ≤ 1 := lower.2.2.1
      exact False.elim ((by decide : ¬ (9 ≤ 1)) (uNine ▸ bound))
    · obtain ⟨_aTen,pRelation,uRelation,_pBack,matched,lowP32,_v,_l⟩ := higher
      have aEighteen : A 31 = 18 := by
        rw [uNine] at uRelation
        exact uRelation.symm
      have pEight : P 31 = 8 := Nat.add_right_cancel (show P 31 + 10 = 8 + 10 from pRelation.trans aEighteen)
      have matchNine : Matched A V 31 9 := by simpa only [aEighteen,Nat.reduceSub] using matched
      exact ⟨uNine,aEighteen,pEight,matchNine,lowP32,uBack,highProfiles⟩

#print axioms same_upper_five_next_profiles
#print axioms same_u26_nine_one_fourteen_upper_ten_refinements
end P196.Research.UpperTenRefinements
