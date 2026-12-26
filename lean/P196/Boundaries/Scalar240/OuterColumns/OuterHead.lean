import P196.Boundaries.Scalar240.Suffixes.Tail

/-! Exact actual-carry outer-head projection of the original W20 checker.
Moving edges constrain the consumed head, not the next row's head.
No cap deletion, shorter trajectory period, or accepted cycle is asserted. -/
namespace W20ScalarT240
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def headDigit (src : List Nat) : Nat := src.getD 0 0

def headHigh (t : Nat) (src : List Nat) : Nat :=
  (norm src.tail.reverse (scalarCarry t)).2

theorem headHigh_singleton (t x : Nat) :
    headHigh t [x] = scalarCarry t := by
  rfl

structure HeadData (width t : Nat) (src dst : List Nat) : Prop where
  width_pos : 0 < width
  source_length : src.length = width
  target_length : dst.length = width
  source_head_le : headDigit src ≤ 18
  target_head_le : headDigit dst ≤ 18
  carry_le : headHigh t src ≤ 1
  low_exit : (norm src (leftLow t (cut t))).2 = scalarCarry t
  high_exit : (headDigit src + headHigh t src) / 10 = leftHigh t (cut t)
  nonmoving : advance t = 0 →
    headDigit dst =
      (headDigit src + leftLow t (cut t)) % 10 +
        (if clock t = 0 then
           (headDigit src + headHigh t src) % 10
         else leftHighDigit t (cut t + 19))
  moving : advance t = 1 →
    (headDigit src + leftLow t (cut t)) % 10 +
        leftHighDigit t (cut t + 19) =
      (leftRow ((t + 1) % 240)).getD (cut t % 20) 0

private theorem reverse_norm_head (x : Nat) (xs : List Nat) (c : Nat) :
    ((norm (x :: xs).reverse c).1.reverse).getD 0 0 =
      (x + (norm xs.reverse c).2) % 10 := by
  rw [List.reverse_cons, norm_append_eq]
  simp [norm, List.reverse_append, List.reverse_cons]

private theorem raw_head (width t x : Nat) (xs : List Nat)
    (hw : 0 < width) :
    (rawWindow width t (x :: xs)).getD 0 0 =
      (x + leftLow t (cut t)) % 10 +
        (if clock t = 0 then
           (x + headHigh t (x :: xs)) % 10
         else leftHighDigit t (cut t + 19)) := by
  have h := rawWindow_getD width t 0 (x :: xs) hw
  rw [reverse_norm_head] at h
  simpa [norm, headHigh] using h

/-- Both original exits and the actual source-suffix carry are retained.
At width one the suffix is empty, so the carry is the scalar-side inlet. -/
theorem edge_head_data (width t : Nat) (src dst : List Nat)
    (h : edgeB width t src dst = true) :
    HeadData width t src dst := by
  simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hw, hs⟩, hd⟩, hb⟩, hdb⟩, hlo⟩, hhi⟩, hout⟩
  have hb' : ∀ x ∈ src, x ≤ 18 := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using hb
  have hdb' : ∀ x ∈ dst, x ≤ 18 := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using hdb
  have hdst : headDigit dst ≤ 18 := by
    cases dst with
    | nil =>
        simp only [List.length_nil] at hd
        omega
    | cons y ys =>
        exact hdb' y (by simp)
  cases src with
  | nil =>
      simp only [List.length_nil] at hs
      omega
  | cons x xs =>
      have hx : x ≤ 18 := hb' x (by simp)
      have hxs : ∀ y ∈ xs.reverse, y ≤ 18 := by
        intro y hy
        exact hb' y (by simp [List.mem_reverse.mp hy])
      have hc : (norm xs.reverse (scalarCarry t)).2 ≤ 1 :=
        norm_carry_le_one xs.reverse (scalarCarry t) hxs
          (scalarCarry_le_one t)
      have hquot :
          (x + (norm xs.reverse (scalarCarry t)).2) / 10 =
            leftHigh t (cut t) := by
        simpa only [List.reverse_cons, norm_append_eq, norm] using hhi
      refine ⟨hw, hs, hd, hx, hdst, hc, hlo, hquot, ?_, ?_⟩
      · intro hm
        have hm' : ¬ advance t = 1 := by omega
        simp only [hm', ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq] at hout
        have hh := congrArg (fun A : List Nat => A.getD 0 0) hout.1
        have hh' :
            headDigit dst = (rawWindow width t (x :: xs)).getD 0 0 := by
          simpa only [headDigit, List.getD_eq_getElem?_getD,
            List.getElem?_take, hw, ↓reduceIte] using hh.symm
        exact hh'.trans (raw_head width t x xs hw)
      · intro hm
        have ht4 : t % 4 = 0 := by
          by_cases hn : t % 4 = 0
          · exact hn
          · simp [advance, hn] at hm
        have hg : clock t = 1 := by
          simp [clock, show t % 2 = 0 by omega]
        simp only [hm, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq] at hout
        have hh := raw_head width t x xs hw
        rw [hg] at hh
        simp only [Nat.one_ne_zero, ↓reduceIte] at hh
        exact hh.symm.trans hout.1

/-- Original capsB indexing retains the actual 239-to-0 closing edge. -/
theorem caps_head_data (width : Nat) (rows : List (List Nat))
    (h : capsB width rows = true) (t : Nat) (ht : t < 240) :
    HeadData width t (rows.getD t []) (rows.getD ((t + 1) % 240) []) := by
  apply edge_head_data
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (List.all_eq_true.mp h.2) t (List.mem_range.mpr ht)

#print axioms headHigh_singleton
#print axioms edge_head_data
#print axioms caps_head_data
end W20ScalarT240
