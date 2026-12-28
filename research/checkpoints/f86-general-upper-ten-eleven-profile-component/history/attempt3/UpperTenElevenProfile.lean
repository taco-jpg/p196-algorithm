import UpperTenElevenReduction
namespace P196.Research.UpperTenElevenProfile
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

open P196.Research.UpperTenNextAncestor P196.Research.UpperTenNineReduction P196.Research.UpperTenElevenReduction

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

#eval do
  let handle ← IO.FS.Handle.mk "/dev/stdout" .append
  handle.putStr "UPPER_ELEVEN_PROGRESS 1\n"
  handle.flush

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

#eval do
  let handle ← IO.FS.Handle.mk "/dev/stdout" .append
  handle.putStr "UPPER_ELEVEN_PROGRESS 2\n"
  handle.flush

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl


#eval do
  let handle ← IO.FS.Handle.mk "/dev/stdout" .append
  handle.putStr "UPPER_ELEVEN_PROGRESS 3\n"
  handle.flush

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc


#eval do
  let handle ← IO.FS.Handle.mk "/dev/stdout" .append
  handle.putStr "UPPER_ELEVEN_PROGRESS 4\n"
  handle.flush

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


#eval do
  let handle ← IO.FS.Handle.mk "/dev/stdout" .append
  handle.putStr "UPPER_ELEVEN_PROGRESS 5\n"
  handle.flush

private theorem four_small_bits (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (small : (4 + a + 1) % 10 + (4 + a + b) % 10 ≤ 9) : a = 0 ∧ b = 0 := by
  omega

#eval do
  let handle ← IO.FS.Handle.mk "/dev/stdout" .append
  handle.putStr "UPPER_ELEVEN_PROGRESS 6\n"
  handle.flush

private theorem small_after_zero_growth (q e b : Nat) (hq : q ≤ 18) (he : e ≤ 1)
    (hb : b ≤ 2) (emit : b = q % 10 + (q + e) / 10) :
    q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 10 ∨ q = 11 := by
  omega

#eval do
  let handle ← IO.FS.Handle.mk "/dev/stdout" .append
  handle.putStr "UPPER_ELEVEN_PROGRESS 7\n"
  handle.flush

def ElevenZeroProfiles (u t r q a b c : Nat) : Prop :=
  ((u = 9 ∨ u = 14) ∧ t = 9 ∧ r = 0 ∧ (q = 0 ∨ q = 1) ∧ a = 1 ∧ b = 1 ∧ c = q) ∨
  (u = 15 ∧ t = 10 ∧ r = 1 ∧ q = 2 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
  (u = 16 ∧ t = 12 ∧ r = 5 ∧ (q = 10 ∨ q = 11) ∧ a = 0 ∧ b = 0 ∧ c = q - 10)

#eval do
  let handle ← IO.FS.Handle.mk "/dev/stdout" .append
  handle.putStr "UPPER_ELEVEN_PROGRESS 8\n"
  handle.flush

private theorem eleven_zero_profile_scalar (u t r q a b c : Nat)
    (values : u = 9 ∨ u = 14 ∨ u = 15 ∨ u = 16)
    (qValues : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 10 ∨ q = 11)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (backU : 1 = (u + a) / 10) (backT : 1 = (t + b) / 10) (backR : 0 = (r + c) / 10)
    (emitT : t = u % 10 + (u + a) % 10)
    (emitR : r = (t + 1) % 10 + (t + b) % 10)
    (emitQ : q = r % 10 + (r + c) % 10) : ElevenZeroProfiles u t r q a b c := by
  have ac : a = 0 ∨ a = 1 := by omega
  have bc : b = 0 ∨ b = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases values with rfl | rfl | rfl | rfl <;> rcases ac with rfl | rfl <;>
    rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> unfold ElevenZeroProfiles <;> first | decide | omega

#eval do
  let handle ← IO.FS.Handle.mk "/dev/stdout" .append
  handle.putStr "UPPER_ELEVEN_PROGRESS 9\n"
  handle.flush

private theorem current_eleven_bits (q t r z a b c : Nat)
    (profiles : UpperFiveHighProfiles q t r z a b c) (q11 : q = 11) (z0 : z = 0) :
    b = 1 ∧ c = 0 := by
  rcases profiles with h | h | h <;> omega


#eval do
  let handle ← IO.FS.Handle.mk "/dev/stdout" .append
  handle.putStr "UPPER_ELEVEN_PROGRESS 10\n"
  handle.flush

theorem two_nongrowth_seven_two_successor_bound
    (B : Nat → Nat) (N i : Nat) (hB : Admissible N B) (hi : i + 2 < N)
    (hB0 : carry B N = 0) (hC0 : carry (nextColumns B N) N = 0)
    (hsmall : ∀ j, j < N → nextColumns (nextColumns B N) N j ≤ 9)
    (h7 : B i = 7) (h2 : B (i + 1) = 2) :
    B (i + 2) ≤ 2 ∧ carry B (i + 2) = 0 ∧ carry (nextColumns B N) (i + 2) = 0 ∧
    carry B (N - (i + 2)) = 0 ∧ carry (nextColumns B N) (N - (i + 2)) = 0 := by
  let C := nextColumns B N
  change carry C N = 0 at hC0
  change ∀ j, j < N → nextColumns C N j ≤ 9 at hsmall
  have hC : Admissible N C := by
    simpa only [C,nextWidth,hB0,if_true] using NormalizationBridge.admissible_next B N hB
  have lowBbit := row_bit B N i hB (by omega)
  have lowCbit := row_bit C N i hC (by omega)
  have backBbit := row_bit B N (N - (i + 2)) hB (Nat.sub_le _ _)
  have backCbit := row_bit C N (N - (i + 2)) hC (Nat.sub_le _ _)
  have lowB1 : carry B (i + 1) = 0 := by
    rw [row_low B i,h7]
    omega
  have backB1 : carry B (N - (i + 1)) = 0 := by
    have he := row_high B N (i + 1) hB (by omega)
    simp only [h2,Nat.add_assoc,Nat.reduceAdd] at he
    omega
  have cCurrent : C i = 14 + carry B i := by
    have he := row_ng B N i hB (by omega) hB0
    change C i = (B i + carry B i) % 10 + (B i + carry B (N - (i + 1))) % 10 at he
    rw [h7,backB1] at he
    omega
  have lowC1 : carry C (i + 1) = 1 := by
    rw [row_low C i,cCurrent]
    omega
  have cNext : C (i + 1) = 4 + carry B (N - (i + 2)) := by
    have he := row_ng B N (i + 1) hB (by omega) hB0
    change C (i + 1) = (B (i + 1) + carry B (i + 1)) % 10 +
      (B (i + 1) + carry B (N - (i + 2))) % 10 at he
    rw [h2,lowB1] at he
    omega
  have smallNext : (4 + carry B (N - (i + 2)) + 1) % 10 +
      (4 + carry B (N - (i + 2)) + carry C (N - (i + 2))) % 10 ≤ 9 := by
    have hs := hsmall (i + 1) (by omega)
    rw [row_ng C N (i + 1) hC (by omega) hC0] at hs
    simpa only [cNext,lowC1,Nat.add_assoc,Nat.reduceAdd] using hs
  obtain ⟨backB2,backC2⟩ := four_small_bits (carry B (N - (i + 2)))
    (carry C (N - (i + 2))) backBbit backCbit smallNext
  have cFour : C (i + 1) = 4 := by omega
  have lowB2 : carry B (i + 2) = 0 := by
    have he := row_low B (i + 1)
    simpa only [Nat.add_assoc,Nat.reduceAdd,h2,lowB1,Nat.add_zero,Nat.reduceDiv] using he
  have lowC2 : carry C (i + 2) = 0 := by
    have he := row_low C (i + 1)
    simpa only [Nat.add_assoc,Nat.reduceAdd,cFour,lowC1,Nat.reduceDiv] using he
  have bEq : 0 = (B (i + 2) + carry B (N - (i + 3))) / 10 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,backB2] using row_high B N (i + 2) hB hi
  have bSmall : B (i + 2) < 10 := by omega
  have bAddSmall : B (i + 2) + carry B (N - (i + 3)) < 10 := by omega
  have cAfter : C (i + 2) = 2 * B (i + 2) + carry B (N - (i + 3)) := by
    have he := row_ng B N (i + 2) hB hi hB0
    change C (i + 2) = (B (i + 2) + carry B (i + 2)) % 10 +
      (B (i + 2) + carry B (N - (i + 3))) % 10 at he
    simp only [lowB2,Nat.add_zero,Nat.mod_eq_of_lt bSmall,Nat.mod_eq_of_lt bAddSmall] at he
    omega
  have cEq : 0 = (C (i + 2) + carry C (N - (i + 3))) / 10 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,backC2] using row_high C N (i + 2) hC hi
  have cSmall : C (i + 2) < 10 := by omega
  have cAddSmall : C (i + 2) + carry C (N - (i + 3)) < 10 := by omega
  have lastSmall : 2 * C (i + 2) + carry C (N - (i + 3)) ≤ 9 := by
    have hs := hsmall (i + 2) hi
    rw [row_ng C N (i + 2) hC hi hC0] at hs
    change (C (i + 2) + carry C (i + 2)) % 10 +
      (C (i + 2) + carry C (N - (i + 3))) % 10 ≤ 9 at hs
    simp only [lowC2,Nat.add_zero,Nat.mod_eq_of_lt cSmall,Nat.mod_eq_of_lt cAddSmall] at hs
    omega
  exact ⟨by omega,lowB2,lowC2,backB2,backC2⟩

#eval do
  let handle ← IO.FS.Handle.mk "/dev/stdout" .append
  handle.putStr "UPPER_ELEVEN_PROGRESS 11\n"
  handle.flush

private theorem same_fourteen_eleven_zero_future_bound
    (q : Nat → Nat) (L i : Nat) (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L)) (hi : i + 3 < L)
    (hg : carry q L = 1) (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h14 : q i = 14) (h11 : q (i + 1) = 11) (h0 : q (i + 2) = 0) :
    nextColumns q L (i + 3) ≤ 2 ∧
    carry (nextColumns q L) (i + 3) = 0 ∧
    carry (nextColumns (nextColumns q L) (L + 1)) (i + 3) = 0 ∧
    carry (nextColumns q L) ((L + 1) - (i + 3)) = 0 ∧
    carry (nextColumns (nextColumns q L) (L + 1)) ((L + 1) - (i + 3)) = 0 ∧
    (q (i + 3) = 0 ∨ q (i + 3) = 1 ∨ q (i + 3) = 2 ∨ q (i + 3) = 10 ∨ q (i + 3) = 11) := by
  let B := nextColumns q L
  have low1 : carry q (i + 1) = 1 := by
    have bit := row_bit q L i hq (by omega)
    rw [row_low q i,h14]
    omega
  have low2 : carry q (i + 2) = 1 := by
    have he := row_low q (i + 1)
    simpa only [Nat.add_assoc,Nat.reduceAdd,h11,low1,Nat.reduceDiv] using he
  have back1 : carry q (L - (i + 1)) = 1 := by
    have he := row_high q L (i + 1) hq (by omega)
    simp only [Nat.add_assoc,Nat.reduceAdd,h11] at he
    have bit := row_bit q L (L - (i + 2)) hq (Nat.sub_le _ _)
    omega
  have back2 : carry q (L - (i + 2)) = 0 := by
    have he := row_high q L (i + 2) hq (by omega)
    simp only [Nat.add_assoc,Nat.reduceAdd,h0,Nat.zero_add] at he
    have bit := row_bit q L (L - (i + 3)) hq (Nat.sub_le _ _)
    omega
  have b7 : B (i + 1) = 7 := by
    simpa only [B,h14,h11,low1,back1,Nat.reduceAdd,Nat.reduceMod] using row_grow q L i hq (by omega) hg
  have b2 : B (i + 2) = 2 := by
    have he := row_grow q L (i + 1) hq (by omega) hg
    change B (i + 2) = (q (i + 2) + carry q (i + 2)) % 10 +
      (q (i + 1) + carry q (L - (i + 2))) % 10 at he
    simpa only [h0,h11,low2,back2,Nat.zero_add,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using he
  have future := two_nongrowth_seven_two_successor_bound B (L + 1) (i + 1) hB (by omega) hB0 hC0 hsmall b7 b2
  simp only [Nat.add_assoc,Nat.reduceAdd] at future
  have low3 : carry q (i + 3) = 0 := by
    have he := row_low q (i + 2)
    simpa only [Nat.add_assoc,Nat.reduceAdd,h0,low2,Nat.zero_add,Nat.reduceDiv] using he
  have kBit := row_bit q L (L - (i + 3)) hq (Nat.sub_le _ _)
  have kSmall : carry q (L - (i + 3)) < 10 := by omega
  have back3 : carry q (L - (i + 3)) =
      (q (i + 3) + carry q (L - (i + 4))) / 10 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using row_high q L (i + 3) hq hi
  have emit : B (i + 3) = q (i + 3) % 10 + (q (i + 3) + carry q (L - (i + 4))) / 10 := by
    have he := row_grow q L (i + 2) hq (by omega) hg
    change B (i + 3) = (q (i + 3) + carry q (i + 3)) % 10 +
      (q (i + 2) + carry q (L - (i + 3))) % 10 at he
    simp only [h0,low3,Nat.add_zero,Nat.zero_add] at he
    rw [Nat.mod_eq_of_lt kSmall,back3] at he
    exact he
  have values := small_after_zero_growth (q (i + 3)) (carry q (L - (i + 4))) (B (i + 3))
    (hq.2.2.1 (i + 3) hi) (row_bit q L (L - (i + 4)) hq (Nat.sub_le _ _)) future.1 emit
  exact ⟨future.1,future.2.1,future.2.2.1,future.2.2.2.1,future.2.2.2.2,values⟩

#eval do
  let handle ← IO.FS.Handle.mk "/dev/stdout" .append
  handle.putStr "UPPER_ELEVEN_PROGRESS 12\n"
  handle.flush

private theorem same_eleven_zero_profile
    (U : Nat → Nat) (L i : Nat) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hi : i < L) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0)
    (values : U i = 9 ∨ U i = 14 ∨ U i = 15 ∨ U i = 16)
    (qValues : Q U L i = 0 ∨ Q U L i = 1 ∨ Q U L i = 2 ∨ Q U L i = 10 ∨ Q U L i = 11)
    (lowU : carry U i = 0) (lowT : carry (T U L) i = 1) (lowR : carry (R U L) i = 0)
    (highU : carry U (L - i) = 1) (highT : carry (T U L) (L - i) = 1) (highR : carry (R U L) (L - i) = 0) :
    ElevenZeroProfiles (U i) (T U L i) (R U L i) (Q U L i)
      (carry U (L - (i + 1))) (carry (T U L) (L - (i + 1))) (carry (R U L) (L - (i + 1))) := by
  have backU : 1 = (U i + carry U (L - (i + 1))) / 10 := by
    simpa only [highU] using row_high U L i hU hi
  have backT : 1 = (T U L i + carry (T U L) (L - (i + 1))) / 10 := by
    simpa only [highT] using row_high (T U L) L i hT hi
  have backR : 0 = (R U L i + carry (R U L) (L - (i + 1))) / 10 := by
    simpa only [highR] using row_high (R U L) L i hR hi
  have emitT : T U L i = U i % 10 + (U i + carry U (L - (i + 1))) % 10 := by
    simpa only [T,lowU,Nat.add_zero] using row_ng U L i hU hi hcU
  have emitR : R U L i = (T U L i + 1) % 10 + (T U L i + carry (T U L) (L - (i + 1))) % 10 := by
    simpa only [R,lowT] using row_ng (T U L) L i hT hi hcT
  have emitQ : Q U L i = R U L i % 10 + (R U L i + carry (R U L) (L - (i + 1))) % 10 := by
    simpa only [Q,lowR,Nat.add_zero] using row_ng (R U L) L i hR hi hcR
  exact eleven_zero_profile_scalar (U i) (T U L i) (R U L i) (Q U L i)
    (carry U (L - (i + 1))) (carry (T U L) (L - (i + 1))) (carry (R U L) (L - (i + 1)))
    values qValues (row_bit U L (L - (i + 1)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 1)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 1)) hR (Nat.sub_le _ _)) backU backT backR emitT emitR emitQ


#eval do
  let handle ← IO.FS.Handle.mk "/dev/stdout" .append
  handle.putStr "UPPER_ELEVEN_PROGRESS 13\n"
  handle.flush

theorem same_u26_nine_one_fourteen_upper_ten_eleven_profile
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
    (((((((((((P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ Matched A V 29 0 ∧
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
      (carry U (L - 33)) (carry (T U L) (L - 33)) (carry (R U L) (L - 33))) := by
  have previous := same_u26_nine_one_fourteen_upper_ten_eleven_reduction A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen
  refine ⟨previous,?_⟩
  intro pTen qEleven
  have qHigh : 9 ≤ Q U L 30 := by simpa only [qEleven] using (by decide : 9 ≤ 11)
  obtain ⟨_pl,_pu,_ul,_uu,lowU32,lowT32,lowR32,_ports,_values,_positive,_lower⟩ := previous.1.1.2 pTen qHigh
  obtain ⟨q29,_u30,_rows,_lowU31,_lowT31,_lowR31,_small,high⟩ := previous.1.1.1.2 pTen
  obtain ⟨_u31,_a31,_p31,_match31,_lowP32,highU32,profiles⟩ := high qHigh
  obtain ⟨q31,_not17,_not18,_n3,_n8,_n9,_n12,_n17,_n18,ancestorCases⟩ := previous.2 pTen qEleven
  obtain ⟨highT32,highR32⟩ := current_eleven_bits (Q U L 30) (T U L 31) (R U L 31)
    (Q U L 31) (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32)) profiles qEleven q31
  have widthL : 34 < L := by
    rcases (previous.1.1.1.1.2 pTen).2.2.2 with
      ⟨_a,_p,_u,_backA,_lowA,_backP,_lowP,_v34,l36⟩ |
      ⟨_a,_eq,_eq2,_backP,_match,_lowP,_room,lRoom⟩
    · exact Nat.lt_of_lt_of_le (by decide : 34 < 36) l36
    · exact lRoom
  have room : 32 < L := Nat.lt_trans (by decide : 32 < 34) widthL
  have future := same_fourteen_eleven_zero_future_bound (Q U L) L 29 hQ hB room
    hcQ hcB hcC hsmall q29 qEleven q31
  simp only [Nat.reduceAdd] at future
  have uValues : U 32 = 9 ∨ U 32 = 14 ∨ U 32 = 15 ∨ U 32 = 16 := by
    rcases ancestorCases with h | h | h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr (Or.inl h.1))
    · exact Or.inr (Or.inr (Or.inr h.1))
    · exact Or.inr (Or.inr (Or.inr h.1))
  have correlated := same_eleven_zero_profile U L 32 hU hT hR room hcU hcT hcR
    uValues future.2.2.2.2.2 lowU32 lowT32 lowR32 highU32 highT32 highR32
  exact ⟨future.1,future.2.1,future.2.2.1,future.2.2.2.1,future.2.2.2.2.1,future.2.2.2.2.2,correlated⟩


#print axioms two_nongrowth_seven_two_successor_bound
#print axioms same_u26_nine_one_fourteen_upper_ten_eleven_profile
end P196.Research.UpperTenElevenProfile
