import UpperTenElevenColumn34Restrictions
import P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineMirrorTailForcesHighCut
namespace P196.Research.UpperTenElevenZeroOneRefinement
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

open P196.Research.UpperTenSuccessor
open P196.Research.UpperTenRefinements P196.Research.ActualAncestorPhaseClosure

open P196.Research.UpperTenElevenAncestorFilter
open P196.Research.UpperTenNextAncestor P196.Research.UpperTenNineReduction P196.Research.UpperTenElevenReduction P196.Research.UpperTenElevenProfile

open P196.Research.UpperTenElevenNextProfiles

open P196.Research.UpperTenElevenColumn34Restrictions
open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineMirrorTailForcesHighCut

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

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h

private theorem modulo_below_twenty (n : Nat) (bound : n < 20) :
    (n < 10 ∧ n % 10 = n) ∨ (10 ≤ n ∧ n % 10 = n - 10) := by
  by_cases small : n < 10
  · exact Or.inl ⟨small,Nat.mod_eq_of_lt small⟩
  · have lower : 10 ≤ n := by omega
    have residual : n - 10 < 10 := by omega
    exact Or.inr ⟨lower,by rw [Nat.mod_eq_sub_mod lower,Nat.mod_eq_of_lt residual]⟩

private theorem profile_sixteen_fields (u t r q a b c : Nat)
    (h : ElevenZeroProfiles u t r q a b c) (u16 : u = 16) :
    t = 12 ∧ r = 5 ∧ (q = 10 ∨ q = 11) ∧ a = 0 ∧ b = 0 ∧ c = q - 10 := by
  rcases h with h | h | h <;> omega

private theorem actual_row_equations (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hi : i < L) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0) :
    carry U (L - (i + 1)) ≤ 1 ∧ carry (T U L) (L - (i + 1)) ≤ 1 ∧ carry (R U L) (L - (i + 1)) ≤ 1 ∧
    carry U (L - i) = (U i + carry U (L - (i + 1))) / 10 ∧
    carry (T U L) (L - i) = (T U L i + carry (T U L) (L - (i + 1))) / 10 ∧
    carry (R U L) (L - i) = (R U L i + carry (R U L) (L - (i + 1))) / 10 ∧
    T U L i = (U i + carry U i) % 10 + (U i + carry U (L - (i + 1))) % 10 ∧
    R U L i = (T U L i + carry (T U L) i) % 10 + (T U L i + carry (T U L) (L - (i + 1))) % 10 ∧
    Q U L i = (R U L i + carry (R U L) i) % 10 + (R U L i + carry (R U L) (L - (i + 1))) % 10 := by
  exact ⟨row_bit U L (L - (i + 1)) hU (Nat.sub_le _ _),
    row_bit (T U L) L (L - (i + 1)) hT (Nat.sub_le _ _),
    row_bit (R U L) L (L - (i + 1)) hR (Nat.sub_le _ _),
    row_high U L i hU hi,row_high (T U L) L i hT hi,row_high (R U L) L i hR hi,
    row_ng U L i hU hi hcU,row_ng (T U L) L i hT hi hcT,row_ng (R U L) L i hR hi hcR⟩

private theorem offset_value (p offset base : Nat) (sum : p = offset + base) :
    base = p - offset := by omega

private theorem matched_next_from_numeric_value (A P : Nat → Nat) (V i base value : Nat)
    (hA : Admissible V A) (room : i + 1 < V) (grow : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hBase : base ≤ 9) (matched : Matched A V i base)
    (hp : P (i + 1) = value) (notLower : value + 1 ≠ base) (notUpper : value ≠ base + 10) :
    Matched A V (i + 1) (value - base) := by
  have phase := (same_matched_ancestor_phase_step A P V i base hA room grow hAP hBase matched).2
  rcases phase with ⟨next,_bound,nextMatched,sum⟩ | ⟨_lower,sum⟩ | ⟨_upper,sum⟩
  · have val := offset_value value base next (hp.symm.trans sum)
    simpa only [val] using nextMatched
  · exact False.elim (notLower (by simpa only [hp] using sum))
  · exact False.elim (notUpper (hp.symm.trans sum))


private theorem eighteen_bad_after_ten (q e b : Nat)
    (bad : q = 8 ∨ q = 12 ∨ q = 17) (he : e ≤ 1)
    (emit : b = (q + 1) % 10 + (18 + (q + e) / 10) % 10) :
    b = 12 ∨ b = 17 := by
  have cases : e = 0 ∨ e = 1 := by omega
  rcases bad with rfl | rfl | rfl <;> rcases cases with rfl | rfl <;> subst b <;> decide

private theorem ten_zero_predecessor (p k e : Nat)
    (hp : p ≤ 18) (hk : k ≤ 1) (he : e ≤ 1)
    (back : k = (p + e) / 10)
    (emit : 0 = (p + 1) % 10 + (10 + k) % 10) :
    p = 9 ∧ k = 0 ∧ e = 0 := by
  have norm : (10 + k) % 10 = k := by omega
  rw [norm] at emit
  have k0 : k = 0 := by omega
  have rem0 : (p + 1) % 10 = 0 := by omega
  have p9 : p = 9 := by omega
  exact ⟨p9,k0,by omega⟩

private theorem growing_outer_ten (A P : Nat → Nat) (V : Nat)
    (hA : Admissible V A) (hA0 : A 0 = 9) (hGrowA : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j) : P 0 = 10 := by
  have lowA1 : carry A 1 = 0 := by simp only [carry,hA0,Nat.add_zero]
  have outer := next_column_overflow_outer A V hA.1 hGrowA
  simpa only [hAP 0 (Nat.zero_lt_succ V),lowA1,hA0,Nat.mul_zero,Nat.add_zero] using outer

private theorem zero_one_five_rows (u t r q a b c : Nat)
    (values : u = 0 ∨ u = 1) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (backR : 0 = (r + c) / 10)
    (emitT : t = (u + 1) % 10 + (u + a) % 10)
    (emitR : r = (t + 1) % 10 + (t + b) % 10)
    (emitQ : q = r % 10 + (r + c) % 10)
    (zeroCut : u = 0 → a = 1)
    (not12 : q ≠ 12) (not13 : q ≠ 13) (not17 : q ≠ 17) (not18 : q ≠ 18) :
    (u = 0 ∧ t = 2 ∧ r = 5 ∧ q = 10 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
    (u = 0 ∧ t = 2 ∧ r = 5 ∧ q = 11 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
    (u = 1 ∧ t = 3 ∧ r = 7 ∧ q = 14 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
    (u = 1 ∧ t = 3 ∧ r = 7 ∧ q = 15 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
    (u = 1 ∧ t = 3 ∧ r = 8 ∧ q = 16 ∧ a = 0 ∧ b = 1 ∧ c = 0) := by
  rcases values with u0 | u1
  · have a1 := zeroCut u0
    have t2 : t = 2 := by omega
    have rf : r = 5 + b := by omega
    have qf : q = 10 + 2 * b + c := by omega
    have b0 : b = 0 := by omega
    by_cases c0 : c = 0
    · exact Or.inl ⟨u0,t2,by omega,by omega,a1,b0,c0⟩
    · exact Or.inr (Or.inl ⟨u0,t2,by omega,by omega,a1,b0,by omega⟩)
  · have tf : t = 3 + a := by omega
    have rf : r = 7 + 2 * a + b := by omega
    have a0 : a = 0 := by omega
    have qf : q = 14 + 2 * b + c := by omega
    by_cases b0 : b = 0
    · by_cases c0 : c = 0
      · exact Or.inr (Or.inr (Or.inl ⟨u1,by omega,by omega,by omega,a0,b0,c0⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u1,by omega,by omega,by omega,a0,b0,by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u1,by omega,by omega,by omega,a0,by omega,by omega⟩)))

private theorem room_after_zero (V : Nat) (h : 32 < V)
    (u : Nat) (zero : u = 0) (boundary : 33 = V → u = 1) : 33 < V := by
  by_cases edge : 33 = V
  · have one := boundary edge
    omega
  · omega


theorem future_ten_eighteen_excludes_eight_twelve_seventeen
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L))
    (hi : i + 2 < L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (hTen : q i = 10) (hEighteen : q (i + 1) = 18) :
    q (i + 2) ≠ 8 ∧ q (i + 2) ≠ 12 ∧ q (i + 2) ≠ 17 := by
  let B := nextColumns q L
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  change carry (nextColumns B (L + 1)) (L + 1) = 0 at hC0
  change ∀ j, j < L + 1 → nextColumns (nextColumns B (L + 1)) (L + 1) j ≤ 9 at hsmall
  have low1 : carry q (i + 1) = 1 := by
    have bit := row_bit q L i hq (by omega)
    rw [row_low q i,hTen]
    omega
  have low2 : carry q (i + 2) = 1 := by
    have step := row_low q (i + 1)
    simpa only [Nat.add_assoc,Nat.reduceAdd,hEighteen,low1] using step
  have back1 : carry q (L - (i + 1)) = 1 := by
    have bit := row_bit q L (L - (i + 2)) hq (Nat.sub_le _ _)
    have step := row_high q L (i + 1) hq (by omega)
    simp only [Nat.add_assoc,Nat.reduceAdd,hEighteen] at step
    omega
  have Bten : B (i + 1) = 10 := by
    simpa only [B,hEighteen,hTen,low1,back1] using row_grow q L i hq (by omega) hg
  have compatible := P196.Actual196NongrowthAdjacency.two_nongrowth_profile_adjacent B (L + 1)
    hB.2.2.1 hB.2.2.2.1 hB0 hC0 hsmall (i + 1) (by omega)
  have current : P196.Actual196NongrowthAdjacency.Compatible 10 (B (i + 2)) := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,Bten] using compatible
  have impossible (bad : q (i + 2) = 8 ∨ q (i + 2) = 12 ∨ q (i + 2) = 17) : False := by
    have back := row_high q L (i + 2) hq hi
    have emit : B (i + 2) = (q (i + 2) + 1) % 10 +
        (18 + (q (i + 2) + carry q (L - (i + 3))) / 10) % 10 := by
      have step := row_grow q L (i + 1) hq (by omega) hg
      simp only [Nat.add_assoc,Nat.reduceAdd] at step back
      simpa only [B,low2,hEighteen,back] using step
    have bCases := eighteen_bad_after_ten (q (i + 2)) (carry q (L - (i + 3))) (B (i + 2))
      bad (row_bit q L (L - (i + 3)) hq (Nat.sub_le _ _)) emit
    rcases bCases with b12 | b17
    · exact (by decide : ¬ P196.Actual196NongrowthAdjacency.Compatible 10 12)
        (by simpa only [b12] using current)
    · exact (by decide : ¬ P196.Actual196NongrowthAdjacency.Compatible 10 17)
        (by simpa only [b17] using current)
  exact ⟨fun h => impossible (Or.inl h),fun h => impossible (Or.inr (Or.inl h)),
    fun h => impossible (Or.inr (Or.inr h))⟩

private theorem same_ten_zero_mirror_cut (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U) (hLW : L = W + 1)
    (hGrowP : carry P W = 1) (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hHead : P 0 ≠ 9) (room : i + 1 < W) (pTen : P i = 10) (uZero : U (i + 1) = 0) :
    P (i + 1) = 9 ∧ carry P (i + 2) = 1 ∧
    carry P (W - (i + 1)) = 0 ∧ carry P (W - (i + 2)) = 0 ∧
    carry U (L - (i + 2)) = 1 := by
  have low1 : carry P (i + 1) = 1 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i,pTen]
    omega
  have back := row_high P W (i + 1) hP room
  simp only [Nat.add_assoc,Nat.reduceAdd] at back
  have emit : 0 = (P (i + 1) + 1) % 10 + (10 + carry P (W - (i + 1))) % 10 := by
    simpa only [hPU (i + 1) (by omega),uZero,pTen,low1] using row_grow P W i hP room hGrowP
  obtain ⟨pNine,back0,after0⟩ := ten_zero_predecessor (P (i + 1))
    (carry P (W - (i + 1))) (carry P (W - (i + 2))) (hP.2.2.1 _ room)
    (row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _))
    (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) back emit
  have low2 : carry P (i + 2) = 1 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,pNine,low1] using row_low P (i + 1)
  have high := growing_nine_mirror_boundary_forces_high_output_cut P U W L (i + 2)
    hP hU hGrowP hLW.symm (fun j hj => hPU j (by omega)) (by omega) (by omega) hHead
    (by simpa only [show i + 2 - 1 = i + 1 by omega] using pNine) low2 after0
  exact ⟨pNine,low2,back0,after0,high⟩


theorem same_u26_nine_one_fourteen_upper_ten_eleven_zero_one_refinement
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
    (((((((((((((((P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ Matched A V 29 0 ∧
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
        (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32))))) ∧
    (P 30 = 10 → 9 ≤ Q U L 30 →
    8 ≤ P 32 ∧ P 32 ≤ 18 ∧ 9 ≤ U 32 ∧ U 32 ≤ 18 ∧
    carry U 32 = 0 ∧ carry (T U L) 32 = 1 ∧ carry (R U L) 32 = 0 ∧
    EightMatchedPorts A P U V W L 31 ∧ UpperTenNextValues (Q U L 30) (Q U L 31) (U 32) ∧
    ((Q U L 30 = 9 ∨ Q U L 30 = 10) →
      P 32 = U 32 + 1 ∧ Matched A V 32 (U 32 - 8) ∧
      carry P (W - 32) = 1 ∧ carry P 33 = 1 ∧ 34 ≤ V ∧ 36 ≤ L) ∧
    (P 32 = 8 → Q U L 30 = 11 ∧ Q U L 31 = 0))) ∧
    (P 30 = 10 → Q U L 30 = 9 →
    Q U L 32 ≠ 4 ∧ Q U L 32 ≠ 13 ∧ Q U L 32 ≠ 18 ∧
    ((U 32 = 10 ∧ P 32 = 11 ∧ Matched A V 32 2) ∨
     (U 32 = 11 ∧ P 32 = 12 ∧ Matched A V 32 3)))) ∧
    (P 30 = 10 → Q U L 30 = 11 →
    Q U L 31 = 0 ∧ U 32 ≠ 17 ∧ U 32 ≠ 18 ∧
    Q U L 32 ≠ 3 ∧ Q U L 32 ≠ 8 ∧ Q U L 32 ≠ 9 ∧
    Q U L 32 ≠ 12 ∧ Q U L 32 ≠ 17 ∧ Q U L 32 ≠ 18 ∧
    ((U 32 = 9 ∧ P 32 = 10 ∧ Matched A V 32 1 ∧ carry P 33 = 1) ∨
     (U 32 = 14 ∧ P 32 = 15 ∧ Matched A V 32 6 ∧ carry P 33 = 1) ∨
     (U 32 = 15 ∧ P 32 = 16 ∧ Matched A V 32 7 ∧ carry P 33 = 1) ∨
     (U 32 = 16 ∧ P 32 = 8 ∧ LowerMismatch A V 32 ∧
       carry P (W - 32) = 0 ∧ carry P 33 = 0) ∨
     (U 32 = 16 ∧ P 32 = 17 ∧ Matched A V 32 8 ∧ carry P 33 = 1)))) ∧
    (P 30 = 10 → Q U L 30 = 11 →
    nextColumns (Q U L) L 32 ≤ 2 ∧
    carry (nextColumns (Q U L) L) 32 = 0 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 32 = 0 ∧
    carry (nextColumns (Q U L) L) ((L + 1) - 32) = 0 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 32) = 0 ∧
    (Q U L 32 = 0 ∨ Q U L 32 = 1 ∨ Q U L 32 = 2 ∨ Q U L 32 = 10 ∨ Q U L 32 = 11) ∧
    ElevenZeroProfiles (U 32) (T U L 32) (R U L 32) (Q U L 32)
      (carry U (L - 33)) (carry (T U L) (L - 33)) (carry (R U L) (L - 33)))) ∧
    (P 30 = 10 → Q U L 30 = 11 →
    U 32 ≠ 15 ∧ Q U L 32 ≠ 2 ∧ (U 32 = 9 → Q U L 32 = 0) ∧
    ((U 32 = 9 ∧ Q U L 32 = 0) ∨
     (U 32 = 14 ∧ (Q U L 32 = 0 ∨ Q U L 32 = 1)) ∨
     (U 32 = 16 ∧ (Q U L 32 = 10 ∨ Q U L 32 = 11))))) ∧
    (P 30 = 10 → Q U L 30 = 11 →
    Q U L 32 ≠ 1 ∧
    (U 32 = 9 → U 33 = 9 ∧ T U L 33 = 9 ∧ R U L 33 = 0 ∧
      (Q U L 33 = 0 ∨ Q U L 33 = 1) ∧ P 33 = 8 ∧ Matched A V 33 7 ∧ carry P 34 = 0 ∧
      carry U (L - 34) = 1 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) = Q U L 33) ∧
    (U 32 = 14 → Q U L 32 = 0 ∧ U 33 = 14 ∧ P 33 = 8 ∧ Matched A V 33 2 ∧ carry P 34 = 0 ∧
      Q U L 33 ≠ 3 ∧
      ((T U L 33 = 9 ∧ R U L 33 = 0 ∧ (Q U L 33 = 0 ∨ Q U L 33 = 1) ∧
        carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) = Q U L 33) ∨
       (T U L 33 = 10 ∧ R U L 33 = 1 ∧ Q U L 33 = 2 ∧
        carry U (L - 34) = 1 ∧ carry (T U L) (L - 34) = 0 ∧ carry (R U L) (L - 34) = 0) ∨
       (T U L 33 = 10 ∧ R U L 33 = 2 ∧ (Q U L 33 = 4 ∨ Q U L 33 = 5) ∧
        carry U (L - 34) = 1 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) + 4 = Q U L 33))) ∧
    (U 32 = 16 → U 33 = 9 ∧ T U L 33 = 9 ∧ R U L 33 = 9 ∧ P 33 = 10 ∧ carry P 34 = 1 ∧
      carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 0 ∧
      carry (R U L) (L - 34) = Q U L 32 - 10 ∧
      (Q U L 32 = 10 → Q U L 33 = 18) ∧ (Q U L 32 = 11 → Q U L 33 = 9) ∧
      (P 32 = 17 → 33 < V ∧ Matched A V 33 2) ∧
      (P 32 = 8 → ((33 < V ∧ Matched A V 33 0) ∨ 33 = V))))) ∧
    ((P 30 = 10 → Q U L 30 = 11 →
  (U 32 = 9 → Q U L 33 = 1 →
    34 < V ∧ (U 34 = 17 ∨ U 34 = 18) ∧ P 34 = 9 ∧ Matched A V 34 2 ∧ carry P 35 = 0) ∧
  (U 32 = 14 → Q U L 33 ≠ 1 ∧
    (Q U L 33 = 0 →
      U 34 = 9 ∧ T U L 34 = 9 ∧ R U L 34 = 0 ∧ (Q U L 34 = 0 ∨ Q U L 34 = 1) ∧
      carry U (L - 35) = 0 ∧ carry (T U L) (L - 35) = 1 ∧
      carry (R U L) (L - 35) = Q U L 34 ∧
      ((P 34 = 1 ∧ LowerMismatch A V 34 ∧ carry P 35 = 0) ∨
       (P 34 = 10 ∧ Matched A V 34 8 ∧ carry P 35 = 1)))) ∧
  (U 32 = 16 → U 34 ≤ 9 ∧
    (33 = V → U 34 = 1) ∧
    (Q U L 32 = 10 → U 34 = 0 ∨ U 34 = 1) ∧
    (Q U L 32 = 11 → U 34 = 1 ∨ U 34 = 2 ∨ U 34 = 3 ∨ U 34 = 4 ∨ U 34 = 9))))) ∧
    (P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 →
  Q U L 33 = 18 ∧
  Q U L 34 ≠ 4 ∧ Q U L 34 ≠ 8 ∧ Q U L 34 ≠ 12 ∧
  Q U L 34 ≠ 13 ∧ Q U L 34 ≠ 17 ∧ Q U L 34 ≠ 18 ∧
  (((U 34 = 0 ∧ T U L 34 = 2 ∧ R U L 34 = 5 ∧ Q U L 34 = 10 ∧
      carry U (L - 35) = 1 ∧ carry (T U L) (L - 35) = 0 ∧ carry (R U L) (L - 35) = 0) ∨
    (U 34 = 0 ∧ T U L 34 = 2 ∧ R U L 34 = 5 ∧ Q U L 34 = 11 ∧
      carry U (L - 35) = 1 ∧ carry (T U L) (L - 35) = 0 ∧ carry (R U L) (L - 35) = 1) ∨
    (U 34 = 1 ∧ T U L 34 = 3 ∧ R U L 34 = 7 ∧ Q U L 34 = 14 ∧
      carry U (L - 35) = 0 ∧ carry (T U L) (L - 35) = 0 ∧ carry (R U L) (L - 35) = 0) ∨
    (U 34 = 1 ∧ T U L 34 = 3 ∧ R U L 34 = 7 ∧ Q U L 34 = 15 ∧
      carry U (L - 35) = 0 ∧ carry (T U L) (L - 35) = 0 ∧ carry (R U L) (L - 35) = 1) ∨
    (U 34 = 1 ∧ T U L 34 = 3 ∧ R U L 34 = 8 ∧ Q U L 34 = 16 ∧
      carry U (L - 35) = 0 ∧ carry (T U L) (L - 35) = 1 ∧ carry (R U L) (L - 35) = 0)) ∧
   (U 34 = 0 → 35 < V ∧ P 34 = 9 ∧ carry P 35 = 1 ∧
     carry P (W - 34) = 0 ∧ carry P (W - 35) = 0 ∧
     (Matched A V 34 7 ∨ Matched A V 34 9)))) := by
  have previous := same_u26_nine_one_fourteen_upper_ten_eleven_column34_restrictions A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen
  refine ⟨previous,?_⟩
  intro pTen qEleven u16 qTen
  have current := previous.2 pTen qEleven
  have oldNext := previous.1
  have keptFilter := oldNext.1
  have keptProfile := keptFilter.1
  have keptEleven := keptProfile.1
  have keptNext := keptEleven.1.1
  have keptUpper := keptNext.1.1
  have qHigh : 9 ≤ Q U L 30 := by simpa only [qEleven] using (by decide : 9 ≤ 11)
  obtain ⟨_pl,_pu,_ul,_uu,lowU32,lowT32,lowR32,_ports,_values,_positive,_lower⟩ := keptNext.2 pTen qHigh
  obtain ⟨_q31,_not17,_not18,_n3,_n8,_n9,_n12,_n17,_n18,ancestorCases⟩ := keptEleven.2 pTen qEleven
  obtain ⟨_bBound,_lowB,_lowC,_backB,_backC,_qValues,profile⟩ := keptProfile.2 pTen qEleven
  obtain ⟨t32,r32,_q32Cases,_uh32,_th32,_rh32⟩ := profile_sixteen_fields _ _ _ _ _ _ _ profile u16
  obtain ⟨u33,t33,r33,p33,lowP34,uh34,th34,rh34,tenEighteen,_elevenNine,normalNext,lowerNext⟩ :=
    (oldNext.2 pTen qEleven).2.2.2 u16
  obtain ⟨_upper,boundary,tenValues,_elevenValues⟩ := current.2.2 u16
  have values := tenValues qTen
  have q18 := tenEighteen qTen
  have ports32 : P 32 = 8 ∨ P 32 = 17 := by
    rcases ancestorCases with h | h | h | h | h
    · exact False.elim ((by decide : (16 : Nat) ≠ 9) (u16.symm.trans h.1))
    · exact False.elim ((by decide : (16 : Nat) ≠ 14) (u16.symm.trans h.1))
    · exact False.elim ((by decide : (16 : Nat) ≠ 15) (u16.symm.trans h.1))
    · exact Or.inl h.2.1
    · exact Or.inr h.2.1
  have rooms : 32 < V ∧ 34 < L := by
    rcases (keptUpper.2 pTen).2.2.2 with
      ⟨_a,_p,_u,_backA,_lowA,_backP,_lowP,v34,l36⟩ |
      ⟨_a,_eq,_eq2,_backP,_match,_lowP,vRoom,lRoom⟩
    · exact ⟨Nat.lt_of_lt_of_le (by decide : 32 < 34) v34,
        Nat.lt_of_lt_of_le (by decide : 34 < 36) l36⟩
    · exact ⟨vRoom,lRoom⟩
  clear previous current oldNext keptFilter keptProfile keptEleven keptNext keptUpper
  clear _pl _pu _ul _uu _ports _values _positive _lower _q31 _not17 _not18
    _n3 _n8 _n9 _n12 _n17 _n18 _bBound _lowB _lowC _backB _backC _qValues
    _q32Cases _uh32 _th32 _rh32 _elevenNine _upper _elevenValues tenValues
    ancestorCases profile tenEighteen
  clear hV hA24 hAl25 hP25 hPl25 hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24
    hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen qHigh pTen qEleven
  have lowU33 : carry U 33 = 1 := by rw [row_low U 32,u16,lowU32]
  have lowT33 : carry (T U L) 33 = 1 := by rw [row_low (T U L) 32,t32,lowT32]
  have lowR33 : carry (R U L) 33 = 0 := by rw [row_low (R U L) 32,r32,lowR32]
  have lowU34 : carry U 34 = 1 := by rw [row_low U 33,u33,lowU33]
  have lowT34 : carry (T U L) 34 = 1 := by rw [row_low (T U L) 33,t33,lowT33]
  have lowR34 : carry (R U L) 34 = 0 := by rw [row_low (R U L) 33,r33,lowR33]
  have earlier := future_eighteen_excludes_four_thirteen_eighteen (Q U L) L 33
    hQ hB rooms.2 hcQ hcB hcC hsmall q18
  have newer := future_ten_eighteen_excludes_eight_twelve_seventeen (Q U L) L 32
    hQ hB rooms.2 hcQ hcB hcC hsmall qTen q18
  have zeroJoin : U 34 = 0 →
      35 < V ∧ P 34 = 9 ∧ carry P 35 = 1 ∧ carry P (W - 34) = 0 ∧
      carry P (W - 35) = 0 ∧ carry U (L - 35) = 1 ∧
      (Matched A V 34 7 ∨ Matched A V 34 9) := by
    intro zero
    have room33 := room_after_zero V rooms.1 (U 34) zero boundary
    have pRoom34 : 34 < W := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt room33)
      (by rw [hWV]; exact Nat.lt_succ_self V)
    have head : P 0 ≠ 9 := by
      rw [growing_outer_ten A P V hA hA0 hGrowA hAP]
      decide
    obtain ⟨p9,low35,back34,back35,high35⟩ := same_ten_zero_mirror_cut P U W L 33
      hP hU hLW hGrowP hPU head pRoom34 p33 zero
    have matched : (35 < V ∧ Matched A V 34 7) ∨ (35 < V ∧ Matched A V 34 9) := by
      rcases ports32 with p8 | p17
      · rcases lowerNext p8 with ⟨_room,matched0⟩ | edge
        · have room34 := matched_terminal_room A V 33 0 room33 (Nat.le_of_eq hA0) hGrowA matched0
          have matched9 : Matched A V 34 9 := by
            simpa only [Nat.reduceAdd,Nat.reduceSub] using
              matched_next_from_numeric_value A P V 33 0 9 hA room34 hGrowA hAP
                (by decide) matched0 p9 (by decide) (by decide)
          exact Or.inr ⟨matched_terminal_room A V 34 9 room34 (Nat.le_of_eq hA0) hGrowA matched9,matched9⟩
        · exact False.elim ((Nat.ne_of_lt room33) edge)
      · obtain ⟨_room,matched2⟩ := normalNext p17
        have room34 := matched_terminal_room A V 33 2 room33 (Nat.le_of_eq hA0) hGrowA matched2
        have matched7 : Matched A V 34 7 := by
          simpa only [Nat.reduceAdd,Nat.reduceSub] using
            matched_next_from_numeric_value A P V 33 2 9 hA room34 hGrowA hAP
              (by decide) matched2 p9 (by decide) (by decide)
        exact Or.inl ⟨matched_terminal_room A V 34 7 room34 (Nat.le_of_eq hA0) hGrowA matched7,matched7⟩
    rcases matched with h7 | h9
    · exact ⟨h7.1,p9,low35,back34,back35,high35,Or.inl h7.2⟩
    · exact ⟨h9.1,p9,low35,back34,back35,high35,Or.inr h9.2⟩
  have row := actual_row_equations U L 34 hU hT hR rooms.2 hcU hcT hcR
  simp only [Nat.reduceAdd] at row
  obtain ⟨aBit,bBit,cBit,_backU,_backT,backR,emitT,emitR,emitQ⟩ := row
  have rows := zero_one_five_rows (U 34) (T U L 34) (R U L 34) (Q U L 34)
    (carry U (L - 35)) (carry (T U L) (L - 35)) (carry (R U L) (L - 35))
    values aBit bBit cBit (by simpa only [rh34,qTen,Nat.reduceSub] using backR)
    (by simpa only [lowU34] using emitT) (by simpa only [lowT34] using emitR)
    (by simpa only [lowR34,Nat.add_zero] using emitQ)
    (fun zero => (zeroJoin zero).2.2.2.2.2.1) newer.2.1 earlier.2.1 newer.2.2 earlier.2.2
  refine ⟨q18,earlier.1,newer.1,newer.2.1,earlier.2.1,newer.2.2,earlier.2.2,rows,?_⟩
  intro zero
  obtain ⟨room,p9,low35,back34,back35,_cut,matched⟩ := zeroJoin zero
  exact ⟨room,p9,low35,back34,back35,matched⟩


#print axioms future_ten_eighteen_excludes_eight_twelve_seventeen
#print axioms same_u26_nine_one_fourteen_upper_ten_eleven_zero_one_refinement
end P196.Research.UpperTenElevenZeroOneRefinement
