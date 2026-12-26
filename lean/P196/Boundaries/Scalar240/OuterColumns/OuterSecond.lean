import P196.Boundaries.Scalar240.OuterColumns.OuterHead

/-! Actual first-two-coefficient consequences of the original W20 checker.
The deeper carry is computed from the source after both coefficients.
Width two uses the empty suffix with the original scalar-side inlet. -/
namespace W20ScalarT240
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def secondDigit (src : List Nat) : Nat := src.getD 1 0

def secondHigh (t : Nat) (src : List Nat) : Nat := headHigh t src.tail

theorem secondHigh_pair (t x y : Nat) :
    secondHigh t [x, y] = scalarCarry t := by
  rfl

structure SecondData (width t : Nat) (src dst : List Nat) : Prop where
  width_two : 2 ≤ width
  head_data : HeadData width t src dst
  source_second_le : secondDigit src ≤ 18
  target_second_le : secondDigit dst ≤ 18
  carry_le : secondHigh t src ≤ 1
  inward_link : headHigh t src =
    (secondDigit src + secondHigh t src) / 10
  nonmoving : advance t = 0 →
    secondDigit dst =
      (secondDigit src + (headDigit src + leftLow t (cut t)) / 10) % 10 +
        (if clock t = 0 then
           (secondDigit src + secondHigh t src) % 10
         else (headDigit src + headHigh t src) % 10)
  moving : advance t = 1 →
    headDigit dst =
      (secondDigit src + (headDigit src + leftLow t (cut t)) / 10) % 10 +
        (headDigit src + headHigh t src) % 10

private theorem second_bound (width : Nat) (src : List Nat)
    (hwidth : 2 ≤ width) (hlen : src.length = width)
    (hb : ∀ x ∈ src, x ≤ 18) :
    secondDigit src ≤ 18 := by
  cases src with
  | nil =>
      simp only [List.length_nil] at hlen
      omega
  | cons x xs =>
      cases xs with
      | nil =>
          simp only [List.length_cons, List.length_nil] at hlen
          omega
      | cons y zs =>
          exact hb y (by simp)

private theorem reverse_norm_pair (x y : Nat) (zs : List Nat) (c : Nat) :
    (norm (x :: y :: zs).reverse c).1.reverse =
      (x + (y + (norm zs.reverse c).2) / 10) % 10 ::
        (y + (norm zs.reverse c).2) % 10 ::
        (norm zs.reverse c).1.reverse := by
  simp [List.reverse_cons, norm_append_eq, norm, List.reverse_append]

private theorem inward_link_pair (t x y : Nat) (zs : List Nat) :
    headHigh t (x :: y :: zs) =
      (y + secondHigh t (x :: y :: zs)) / 10 := by
  simp [headHigh, secondHigh, List.reverse_cons, norm_append_eq, norm]

private theorem raw_second (width t x y : Nat) (zs : List Nat)
    (hw : 2 ≤ width) :
    (rawWindow width t (x :: y :: zs)).getD 1 0 =
      (y + (x + leftLow t (cut t)) / 10) % 10 +
        (if clock t = 0 then
           (y + secondHigh t (x :: y :: zs)) % 10
         else (x + headHigh t (x :: y :: zs)) % 10) := by
  have h := rawWindow_getD width t 1 (x :: y :: zs) (by omega)
  rw [reverse_norm_pair] at h
  simpa [norm, headHigh, secondHigh, List.reverse_cons, norm_append_eq] using h

/-- Both successive inward carries refer to the same actual source suffix.
The original low exit remains available through head_data.low_exit. -/
theorem edge_second_data (width t : Nat) (src dst : List Nat)
    (hw2 : 2 ≤ width) (h : edgeB width t src dst = true) :
    SecondData width t src dst := by
  have hhead := edge_head_data width t src dst h
  simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_, hs⟩, hd⟩, hb⟩, hdb⟩, _⟩, _⟩, hout⟩
  have hb' : ∀ x ∈ src, x ≤ 18 := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using hb
  have hdb' : ∀ x ∈ dst, x ≤ 18 := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using hdb
  have hdst := second_bound width dst hw2 hd hdb'
  cases src with
  | nil =>
      simp only [List.length_nil] at hs
      omega
  | cons x xs =>
      cases xs with
      | nil =>
          simp only [List.length_cons, List.length_nil] at hs
          omega
      | cons y zs =>
          have hy : y ≤ 18 := hb' y (by simp)
          have hzs : ∀ z ∈ zs.reverse, z ≤ 18 := by
            intro z hz
            exact hb' z (by simp [List.mem_reverse.mp hz])
          have hc : (norm zs.reverse (scalarCarry t)).2 ≤ 1 :=
            norm_carry_le_one zs.reverse (scalarCarry t) hzs
              (scalarCarry_le_one t)
          refine ⟨hw2, hhead, hy, hdst, hc, inward_link_pair t x y zs, ?_, ?_⟩
          · intro hm
            have hm' : ¬ advance t = 1 := by omega
            simp only [hm', ↓reduceIte, Bool.and_eq_true,
              decide_eq_true_eq] at hout
            have hh := congrArg (fun A : List Nat => A.getD 1 0) hout.1
            have hi : 1 < width := by omega
            have hh' :
                secondDigit dst =
                  (rawWindow width t (x :: y :: zs)).getD 1 0 := by
              simpa only [secondDigit, List.getD_eq_getElem?_getD,
                List.getElem?_take, hi, ↓reduceIte] using hh.symm
            exact hh'.trans (raw_second width t x y zs hw2)
          · intro hm
            have ht4 : t % 4 = 0 := by
              by_cases hn : t % 4 = 0
              · exact hn
              · simp [advance, hn] at hm
            have hg : clock t = 1 := by
              simp [clock, show t % 2 = 0 by omega]
            simp only [hm, ↓reduceIte, Bool.and_eq_true,
              decide_eq_true_eq] at hout
            have hh := congrArg (fun A : List Nat => A.getD 0 0) hout.2
            have hh' :
                headDigit dst =
                  (rawWindow width t (x :: y :: zs)).getD 1 0 := by
              simpa only [headDigit, List.getD_eq_getElem?_getD,
                List.getElem?_drop, Nat.add_zero] using hh.symm
            have hr := raw_second width t x y zs hw2
            rw [hg] at hr
            simp only [Nat.one_ne_zero, ↓reduceIte] at hr
            exact hh'.trans hr

theorem caps_second_data (width : Nat) (rows : List (List Nat))
    (hw2 : 2 ≤ width) (h : capsB width rows = true)
    (t : Nat) (ht : t < 240) :
    SecondData width t (rows.getD t []) (rows.getD ((t + 1) % 240) []) := by
  apply edge_second_data width t _ _ hw2
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (List.all_eq_true.mp h.2) t (List.mem_range.mpr ht)

#print axioms secondHigh_pair
#print axioms edge_second_data
#print axioms caps_second_data
end W20ScalarT240
