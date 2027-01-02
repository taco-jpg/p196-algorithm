import P196.OriginalCountObserver.HistoryTenBadSafeAncestry

/-!
One arbitrary ordinary seed: 89.
The endpoint is the coefficient word immediately preceding its first
palindrome. Every retained predecessor is the SAME original word used
by the next step. No literal196 membership is asserted.
-/
namespace P196.OriginalCountObserver.FirstHit89

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard (V)
open P196.OriginalCountObserver.ThirdModElevenAliasExclusion
open P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine
open P196.OriginalCountObserver.HistoryTenBadSafeAncestry (SafePredecessors)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def hitTarget : Word := ⟨[8, 8, 1, 3, 2, 0], some 0⟩

private def word13 : Word := ⟨[6, 5, 13, 11], some 16⟩
private def word14 : Word := ⟨[12, 11, 7, 4], some 14⟩
private def word15 : Word := ⟨[3, 5, 9, 11, 9], none⟩
private def word16 : Word := ⟨[6, 11, 9, 3, 0], none⟩
private def word17 : Word := ⟨[13, 2, 9, 7, 0], none⟩
private def word18 : Word := ⟨[4, 6, 11, 16, 7], some 0⟩
private def word19 : Word := ⟨[8, 13, 3, 13, 15], some 0⟩
private def word20 : Word := ⟨[17, 6, 8, 7, 11], some 2⟩
private def word21 : Word := ⟨[8, 14, 14, 15, 9, 4], none⟩
private def word22 : Word := ⟨[17, 9, 10, 11, 9, 9], none⟩

theorem numeric_clocks :
    Lychrel196.orbit 89 13 = 159487405 ∧
    Lychrel196.orbit 89 23 = 1801200002107 ∧
    Lychrel196.orbit 89 24 = 8813200023188 := by
  have h0 : Lychrel196.orbit 89 0 = 89 := rfl
  have h1 : Lychrel196.orbit 89 1 = 187 := by
    change Lychrel196.step (Lychrel196.orbit 89 0) = 187
    rw [h0]
    decide
  have h2 : Lychrel196.orbit 89 2 = 968 := by
    change Lychrel196.step (Lychrel196.orbit 89 1) = 968
    rw [h1]
    decide
  have h3 : Lychrel196.orbit 89 3 = 1837 := by
    change Lychrel196.step (Lychrel196.orbit 89 2) = 1837
    rw [h2]
    decide
  have h4 : Lychrel196.orbit 89 4 = 9218 := by
    change Lychrel196.step (Lychrel196.orbit 89 3) = 9218
    rw [h3]
    decide
  have h5 : Lychrel196.orbit 89 5 = 17347 := by
    change Lychrel196.step (Lychrel196.orbit 89 4) = 17347
    rw [h4]
    decide
  have h6 : Lychrel196.orbit 89 6 = 91718 := by
    change Lychrel196.step (Lychrel196.orbit 89 5) = 91718
    rw [h5]
    decide
  have h7 : Lychrel196.orbit 89 7 = 173437 := by
    change Lychrel196.step (Lychrel196.orbit 89 6) = 173437
    rw [h6]
    decide
  have h8 : Lychrel196.orbit 89 8 = 907808 := by
    change Lychrel196.step (Lychrel196.orbit 89 7) = 907808
    rw [h7]
    decide
  have h9 : Lychrel196.orbit 89 9 = 1716517 := by
    change Lychrel196.step (Lychrel196.orbit 89 8) = 1716517
    rw [h8]
    decide
  have h10 : Lychrel196.orbit 89 10 = 8872688 := by
    change Lychrel196.step (Lychrel196.orbit 89 9) = 8872688
    rw [h9]
    decide
  have h11 : Lychrel196.orbit 89 11 = 17735476 := by
    change Lychrel196.step (Lychrel196.orbit 89 10) = 17735476
    rw [h10]
    decide
  have h12 : Lychrel196.orbit 89 12 = 85189247 := by
    change Lychrel196.step (Lychrel196.orbit 89 11) = 85189247
    rw [h11]
    decide
  have h13 : Lychrel196.orbit 89 13 = 159487405 := by
    change Lychrel196.step (Lychrel196.orbit 89 12) = 159487405
    rw [h12]
    decide
  have h14 : Lychrel196.orbit 89 14 = 664272356 := by
    change Lychrel196.step (Lychrel196.orbit 89 13) = 664272356
    rw [h13]
    decide
  have h15 : Lychrel196.orbit 89 15 = 1317544822 := by
    change Lychrel196.step (Lychrel196.orbit 89 14) = 1317544822
    rw [h14]
    decide
  have h16 : Lychrel196.orbit 89 16 = 3602001953 := by
    change Lychrel196.step (Lychrel196.orbit 89 15) = 3602001953
    rw [h15]
    decide
  have h17 : Lychrel196.orbit 89 17 = 7193004016 := by
    change Lychrel196.step (Lychrel196.orbit 89 16) = 7193004016
    rw [h16]
    decide
  have h18 : Lychrel196.orbit 89 18 = 13297007933 := by
    change Lychrel196.step (Lychrel196.orbit 89 17) = 13297007933
    rw [h17]
    decide
  have h19 : Lychrel196.orbit 89 19 = 47267087164 := by
    change Lychrel196.step (Lychrel196.orbit 89 18) = 47267087164
    rw [h18]
    decide
  have h20 : Lychrel196.orbit 89 20 = 93445163438 := by
    change Lychrel196.step (Lychrel196.orbit 89 19) = 93445163438
    rw [h19]
    decide
  have h21 : Lychrel196.orbit 89 21 = 176881317877 := by
    change Lychrel196.step (Lychrel196.orbit 89 20) = 176881317877
    rw [h20]
    decide
  have h22 : Lychrel196.orbit 89 22 = 955594506548 := by
    change Lychrel196.step (Lychrel196.orbit 89 21) = 955594506548
    rw [h21]
    decide
  have h23 : Lychrel196.orbit 89 23 = 1801200002107 := by
    change Lychrel196.step (Lychrel196.orbit 89 22) = 1801200002107
    rw [h22]
    decide
  have h24 : Lychrel196.orbit 89 24 = 8813200023188 := by
    change Lychrel196.step (Lychrel196.orbit 89 23) = 8813200023188
    rw [h23]
    decide
  exact ⟨h13, h23, h24⟩

theorem first_palindrome_at_24 :
    Lychrel196.Palindrome (Lychrel196.orbit 89 24) ∧
    ∀ k : Nat, k < 24 → ¬ Lychrel196.Palindrome (Lychrel196.orbit 89 k) := by
  have hcheck : Lychrel196.noPalindromeFor 24 89 = true := by decide
  refine ⟨?_, Lychrel196.noPalindromeFor_sound 24 89 hcheck⟩
  rw [numeric_clocks.2.2]
  decide

theorem hit_target_ready : ModElevenReady hitTarget := by decide

theorem hit_target_shape :
    hitTarget.pairs.length = 6 ∧ hitTarget.center = some 0 ∧
    width hitTarget = 13 ∧ V hitTarget = 8813200023188 := by decide

theorem hit_target_bad :
    BadWord (width hitTarget) (columns hitTarget) :=
  finiteBad_sound (by decide : FiniteBad hitTarget)

private theorem ready13 : ModElevenReady word13 := by decide
private theorem ready14 : ModElevenReady word14 := by decide
private theorem ready15 : ModElevenReady word15 := by decide
private theorem ready16 : ModElevenReady word16 := by decide
private theorem ready17 : ModElevenReady word17 := by decide
private theorem ready18 : ModElevenReady word18 := by decide
private theorem ready19 : ModElevenReady word19 := by decide
private theorem ready20 : ModElevenReady word20 := by decide
private theorem ready21 : ModElevenReady word21 := by decide
private theorem ready22 : ModElevenReady word22 := by decide

private theorem step13 : stepWord word13 = word14 := by decide
private theorem step14 : stepWord word14 = word15 := by decide
private theorem step15 : stepWord word15 = word16 := by decide
private theorem step16 : stepWord word16 = word17 := by decide
private theorem step17 : stepWord word17 = word18 := by decide
private theorem step18 : stepWord word18 = word19 := by decide
private theorem step19 : stepWord word19 = word20 := by decide
private theorem step20 : stepWord word20 = word21 := by decide
private theorem step21 : stepWord word21 = word22 := by decide
private theorem step22 : stepWord word22 = hitTarget := by decide

private theorem history0 : ModElevenHistory 0 word13 := ready13
private theorem history1 : ModElevenHistory 1 word14 :=
  ⟨word13, ready13, step13, history0⟩
private theorem history2 : ModElevenHistory 2 word15 :=
  ⟨word14, ready14, step14, history1⟩
private theorem history3 : ModElevenHistory 3 word16 :=
  ⟨word15, ready15, step15, history2⟩
private theorem history4 : ModElevenHistory 4 word17 :=
  ⟨word16, ready16, step16, history3⟩
private theorem history5 : ModElevenHistory 5 word18 :=
  ⟨word17, ready17, step17, history4⟩
private theorem history6 : ModElevenHistory 6 word19 :=
  ⟨word18, ready18, step18, history5⟩
private theorem history7 : ModElevenHistory 7 word20 :=
  ⟨word19, ready19, step19, history6⟩
private theorem history8 : ModElevenHistory 8 word21 :=
  ⟨word20, ready20, step20, history7⟩
private theorem history9 : ModElevenHistory 9 word22 :=
  ⟨word21, ready21, step21, history8⟩
private theorem history10 : ModElevenHistory 10 hitTarget :=
  ⟨word22, ready22, step22, history9⟩

theorem hit_target_H10 : ModElevenHistory 10 hitTarget := history10

private theorem nonbad18 :
    ¬ BadWord (width word18) (columns word18) := by
  rintro (hlow | hspecial)
  · have hn : ¬ columns word18 2 ≤ 9 := by decide
    exact hn (hlow 2 (by decide))
  · have hn : columns word18 0 ≠ 11 := by decide
    exact hn hspecial.1

private theorem nonbad19 :
    ¬ BadWord (width word19) (columns word19) := by
  rintro (hlow | hspecial)
  · have hn : ¬ columns word19 1 ≤ 9 := by decide
    exact hn (hlow 1 (by decide))
  · have hn : columns word19 0 ≠ 11 := by decide
    exact hn hspecial.1

private theorem nonbad20 :
    ¬ BadWord (width word20) (columns word20) := by
  rintro (hlow | hspecial)
  · have hn : ¬ columns word20 0 ≤ 9 := by decide
    exact hn (hlow 0 (by decide))
  · have hn : columns word20 0 ≠ 11 := by decide
    exact hn hspecial.1

private theorem nonbad21 :
    ¬ BadWord (width word21) (columns word21) := by
  rintro (hlow | hspecial)
  · have hn : ¬ columns word21 1 ≤ 9 := by decide
    exact hn (hlow 1 (by decide))
  · have hn : columns word21 0 ≠ 11 := by decide
    exact hn hspecial.1

private theorem nonbad22 :
    ¬ BadWord (width word22) (columns word22) := by
  rintro (hlow | hspecial)
  · have hn : ¬ columns word22 0 ≤ 9 := by decide
    exact hn (hlow 0 (by decide))
  · have hn : columns word22 0 ≠ 11 := by decide
    exact hn hspecial.1

theorem hit_target_safe5 : SafePredecessors 5 hitTarget :=
  ⟨word22, ready22, nonbad22, step22,
    word21, ready21, nonbad21, step21,
    word20, ready20, nonbad20, step20,
    word19, ready19, nonbad19, step19,
    word18, ready18, nonbad18, step18, True.intro⟩

private def predecessorDigits (i : Nat) : Nat :=
  [7, 0, 1, 2, 0, 0, 0, 0, 2, 1, 0, 8, 1].getD i 0

private theorem predecessor_canonical :
    Canonical 1801200002107 predecessorDigits 13 := by
  have hd : ∀ i : Fin 13, predecessorDigits i.val ≤ 9 := by decide
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  exact hd ⟨i, hi⟩

/-- The Bad endpoint belongs to the original seed89 trajectory, for
every canonical representation of that seed. -/
theorem canonical_hit_target
    (d q : Nat → Nat) (L : Nat)
    (hCan : Canonical 89 d L)
    (hRep : ∀ i, i < L → columnSum d L i = q i) :
    foldPrefix (iterPairs q L 23).1 (iterPairs q L 23).2 = hitTarget := by
  obtain ⟨e, he, hr⟩ := iterPairs_representation 89 d q L 23 hCan hRep
  rw [numeric_clocks.2.1] at he
  generalize hstate : iterPairs q L 23 = st at he hr ⊢
  have hw : st.1 = 13 :=
    (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ he).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ predecessor_canonical)
  have he13 : Canonical 1801200002107 e 13 := by
    rw [← hw]
    exact he
  have hd : ∀ i, i < 13 → e i = predecessorDigits i :=
    value_injective e predecessorDigits 13 he13.2.1 predecessor_canonical.2.1
      (he13.2.2.2.trans predecessor_canonical.2.2.2.symm)
  have hq : ∀ i, i < 13 → st.2 i = columnSum predecessorDigits 13 i := by
    intro i hi
    have hiw : i < st.1 := by rw [hw]; exact hi
    have h := (hr i hiw).symm
    rw [hw] at h
    calc
      st.2 i = columnSum e 13 i := h
      _ = columnSum predecessorDigits 13 i := by
        unfold columnSum reflected
        rw [hd i hi, hd (13 - 1 - i) (by omega)]
  have hf : foldPrefix st.1 st.2 = foldPrefix 13 (columnSum predecessorDigits 13) := by
    unfold foldPrefix
    rw [hw]
    congr 1
    · apply congrArg (fun f : Fin (13 / 2) → Nat => List.ofFn f)
      funext i
      exact hq i.val (Nat.lt_trans i.isLt (by decide))
    · change some (st.2 6) = some (columnSum predecessorDigits 13 6)
      exact congrArg some (hq 6 (by decide))
  exact hf.trans (by decide : foldPrefix 13 (columnSum predecessorDigits 13) = hitTarget)

#print axioms numeric_clocks
#print axioms first_palindrome_at_24
#print axioms hit_target_ready
#print axioms hit_target_shape
#print axioms hit_target_bad
#print axioms hit_target_H10
#print axioms hit_target_safe5
#print axioms canonical_hit_target

end P196.OriginalCountObserver.FirstHit89
