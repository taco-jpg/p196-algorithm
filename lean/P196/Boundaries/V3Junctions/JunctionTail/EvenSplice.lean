import P196.Boundaries.V3Junctions.JunctionTail.OddSplice

/-! Exact construction algebra for the original even-phase splice.
No new checker, query, or returned junction is supplied. -/
namespace V3JunctionTail
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def evenLeftPort (t hi : Nat) : List Nat :=
  List.zipWith (· + ·) (mwYU 10 (B t) (U t))
    (((norm 10 (U t).reverse (norm 10 (U t).reverse hi).2).1.take 1).reverse ++
      (norm 10 (U t).reverse hi).1.tail.reverse)

def evenMiddle (t : Nat) (A : List Nat) (x : Nat) : List Nat :=
  List.zipWith (· + ·) (norm 10 (A ++ [x]) (mwcU 10 (B t) (U t))).1
    ((norm 10 (U t).reverse
      (mweJb 10 (B t) (U t) (A ++ [x]) (V t) (C t))).1.headD 0 ::
      (norm 10 A.reverse ((x + rightCarry t) / 10)).1.reverse)

def evenRightPort (t x c : Nat) : List Nat :=
  List.zipWith (· + ·) (norm 10 (V t) ((x + c) / 10)).1
    ((x + rightCarry t) % 10 ::
      ((norm 10 (V t).reverse (rightCarry t)).1.drop 1).reverse)

theorem even_raw (t : Nat) (A : List Nat) (x : Nat)
    (ht : t % 2 = 0) (hJ : ∀ v ∈ A ++ [x], v ≤ 18) :
    mwNextJ 10 (B t) (U t) (A ++ [x]) (V t) (C t) =
      evenLeftPort t (mweJb 10 (B t) (U t) (A ++ [x]) (V t) (C t)) ++
        (evenMiddle t A x ++
          evenRightPort t x (norm 10 A (mwcU 10 (B t) (U t))).2) := by
  let hi := mweJb 10 (B t) (U t) (A ++ [x]) (V t) (C t)
  have hg := (nonjunction_checks t (A ++ [x]) hJ).1
  have hg1 : growth t = 1 := by simp [growth, ht]
  have hr := right_carry t (A ++ [x]) hJ
  have hDJ : mwDJb 10 (B t) (U t) (A ++ [x]) (V t) (C t) =
      (x + rightCarry t) % 10 ::
        (norm 10 A.reverse ((x + rightCarry t) / 10)).1 := by
    unfold mwDJb
    rw [hr]
    simp [norm_cons]
  have hX : mwXUb1 10 (B t) (U t) (A ++ [x]) (V t) (C t) =
      (norm 10 (U t).reverse hi).1 := rfl
  have hY : mwYUb 10 (B t) (U t) (A ++ [x]) (V t) (C t) =
      (norm 10 (U t).reverse (norm 10 (U t).reverse hi).2).1 := rfl
  have hV : mwYVb 10 (B t) (U t) (A ++ [x]) (V t) (C t) =
      (norm 10 (V t).reverse (rightCarry t)).1 := by
    unfold mwYVb
    rw [hr]
  have hout : mweJ 10 (B t) (U t) (A ++ [x]) =
      (x + (norm 10 A (mwcU 10 (B t) (U t))).2) / 10 := by
    simp [mweJ, norm_append, norm_cons]
  have huLen : (norm 10 (U t).reverse hi).1.length = 20 := by
    simp [norm_length, (background_sizes t).1]
  cases hdu : (norm 10 (U t).reverse hi).1 with
  | nil => simp [hdu] at huLen
  | cons u us =>
    have hus : us.length = 19 := by simp [hdu] at huLen; omega
    have hplen : (mwYU 10 (B t) (U t)).length =
        (((norm 10 (U t).reverse (norm 10 (U t).reverse hi).2).1.take 1).reverse ++
          us.reverse).length := by
      simp [length_mwYU, norm_length, (background_sizes t).1, hus]
      decide
    have hmlen : (norm 10 (A ++ [x]) (mwcU 10 (B t) (U t))).1.length =
        (u :: (norm 10 A.reverse ((x + rightCarry t) / 10)).1.reverse).length := by
      simp [norm_length]
    have hs := List.zipWith_append (f := fun a b : Nat => a + b)
      (l₁' := (norm 10 (A ++ [x]) (mwcU 10 (B t) (U t))).1 ++
        (norm 10 (V t) ((x + (norm 10 A (mwcU 10 (B t) (U t))).2) / 10)).1)
      (l₂' := (u :: (norm 10 A.reverse ((x + rightCarry t) / 10)).1.reverse) ++
        ((x + rightCarry t) % 10 ::
          ((norm 10 (V t).reverse (rightCarry t)).1.drop 1).reverse)) hplen
    rw [List.zipWith_append hmlen] at hs
    unfold mwNextJ
    rw [hg, hg1]
    simp only [mwMlo, mwMhi, List.reverse_append, hDJ, hX, hY, hV, hdu,
      List.reverse_cons, mwDJ, mwXV1, hout]
    change _ = evenLeftPort t hi ++ (evenMiddle t A x ++ _)
    unfold evenLeftPort evenMiddle evenRightPort
    change _ = _ ++ (List.zipWith _ _ ((norm 10 (U t).reverse hi).1.headD 0 :: _) ++ _)
    rw [hdu]
    simpa only [List.headD_cons, List.tail_cons, List.append_assoc, List.singleton_append,
      List.cons_append] using hs

theorem even_left_port (t hi : Nat) (ht : t % 2 = 0) (hhi : hi ≤ 1) :
    evenLeftPort t hi = U (t + 1) := by
  have hf : ∀ s : Fin 24, ∀ e : Fin 2, s.val % 2 = 0 →
      evenLeftPort s.val e.val = U (s.val + 1) := by decide +kernel
  have hb0 := background_reduce t 0
  simp only [Nat.add_zero] at hb0
  have hb1 := background_reduce t 1
  unfold evenLeftPort
  rw [hb0.1, hb0.2.1, hb1.2.1]
  have htm : (t % 24) % 2 = 0 := by omega
  exact hf ⟨t % 24, Nat.mod_lt _ (by decide)⟩ ⟨hi, Nat.lt_succ_of_le hhi⟩ htm

theorem even_right_reverse (t x c : Nat) (ht : t % 2 = 0) :
    (evenRightPort t x c).reverse = portSuffix t x c := by
  have hg : growth t = 1 := by simp [growth, ht]
  have hs := (background_sizes t).2
  have he : (norm 10 (V t) ((x + c) / 10)).1.length =
      ((x + rightCarry t) % 10 ::
        ((norm 10 (V t).reverse (rightCarry t)).1.drop 1).reverse).length := by
    simp [norm_length, hs]
  unfold evenRightPort portSuffix
  rw [List.reverse_zipWith he, hg]
  simp only [List.reverse_cons, List.reverse_reverse]
  rw [List.take_of_length_le (by simp [norm_length, hs])]

theorem even_right_port (t x c : Nat) (ht : t % 2 = 0) (hx : x ≤ 18) (hc : c ≤ 1) :
    evenRightPort t x c = V (t + 1) ↔ tailAllowed t x c := by
  constructor
  · intro h
    apply (suffix_arithmetic t x c hx hc).mp
    rw [← even_right_reverse t x c ht, h]
  · intro h
    apply List.reverse_inj.mp
    rw [even_right_reverse t x c ht]
    exact (suffix_arithmetic t x c hx hc).mpr h

theorem even_splice_iff (t : Nat) (A K : List Nat) (x : Nat)
    (ht : t % 2 = 0) (hJ : ∀ v ∈ A ++ [x], v ≤ 18) :
    mwNextJ 10 (B t) (U t) (A ++ [x]) (V t) (C t) =
        U (t + 1) ++ (K ++ V (t + 1)) ↔
      tailAllowed t x (norm 10 A (mwcU 10 (B t) (U t))).2 ∧ evenMiddle t A x = K := by
  have hyp := background_hyp t (A ++ [x]) hJ
  have hx : x ≤ 18 := hJ x (by simp)
  have hA : ∀ v ∈ A, v ≤ 18 := by
    intro v hv
    exact hJ v (by simp [hv])
  have hc : (norm 10 A (mwcU 10 (B t) (U t))).2 ≤ 1 :=
    norm_carry_le_one 10 (by decide) A _ hA hyp.cU_le
  have hl := even_left_port t (mweJb 10 (B t) (U t) (A ++ [x]) (V t) (C t)) ht hyp.eJb_le
  have hr := even_right_port t x (norm 10 A (mwcU 10 (B t) (U t))).2 ht hx hc
  constructor
  · intro h
    have ha := tail_constraint t A K x hJ h
    rw [even_raw t A x ht hJ, hl, hr.mpr ha] at h
    have hm := (List.append_right_inj (U (t + 1))).mp h
    exact ⟨ha, (List.append_left_inj (V (t + 1))).mp hm⟩
  · rintro ⟨ha, hm⟩
    rw [even_raw t A x ht hJ, hl, hr.mpr ha, hm]

#print axioms even_raw
#print axioms even_left_port
#print axioms even_right_reverse
#print axioms even_right_port
#print axioms even_splice_iff
end V3JunctionTail
