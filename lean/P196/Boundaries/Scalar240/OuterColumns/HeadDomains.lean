import P196.Boundaries.Scalar240.OuterColumns.OuterHead

/-! Necessary outer-head domains for the original 240-row checker.
Only known ports are periodic: the three 80-step laps of unknown rows and
actual inward carries are never identified. -/
namespace W20ScalarT240
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def headDomain (t : Nat) : List Nat :=
  if t % 80 = 25 then [6, 8]
  else if t % 80 = 26 then [12, 17]
  else if t % 80 = 27 then [9, 14]
  else if t % 80 = 45 then [4, 9]
  else [(leftRow t).getD (cut t % 20) 0]

def headDomainCheck (t : Nat) : Bool :=
  (List.range 19).all fun x =>
    (List.range 2).all fun c =>
      if advance t = 1 then
        decide (((x + c) / 10 = leftHigh t (cut t) ∧
          (x + leftLow t (cut t)) % 10 + leftHighDigit t (cut t + 19) =
            (leftRow ((t + 1) % 240)).getD (cut t % 20) 0) →
          x ∈ headDomain t)
      else
        (List.range 19).all fun y =>
          decide (((x + c) / 10 = leftHigh t (cut t) ∧
            y = (x + leftLow t (cut t)) % 10 +
              (if clock t = 0 then (x + c) % 10
               else leftHighDigit t (cut t + 19))) →
            y ∈ headDomain ((t + 1) % 240) → x ∈ headDomain t)

/-- Finite kernel evaluation with the original physical ports. -/
theorem headDomainCheck_all :
    (List.range 240).all headDomainCheck = true := by decide

theorem head_domain_of_next (width t : Nat) (src dst : List Nat)
    (ht : t < 240) (h : HeadData width t src dst)
    (hnext : advance t = 0 →
      headDigit dst ∈ headDomain ((t + 1) % 240)) :
    headDigit src ∈ headDomain t := by
  have htcheck := (List.all_eq_true.mp headDomainCheck_all) t
    (List.mem_range.mpr ht)
  simp only [headDomainCheck] at htcheck
  have hx := (List.all_eq_true.mp htcheck) (headDigit src)
    (List.mem_range.mpr (by have := h.source_head_le; omega))
  have hc := (List.all_eq_true.mp hx) (headHigh t src)
    (List.mem_range.mpr (by have := h.carry_le; omega))
  by_cases hm : advance t = 1
  · simp only [hm, ↓reduceIte, decide_eq_true_eq] at hc
    exact hc ⟨h.high_exit, h.moving hm⟩
  · have hz : advance t = 0 := by
      unfold advance at hm ⊢
      split <;> simp_all
    simp only [hm, ↓reduceIte] at hc
    have hy := (List.all_eq_true.mp hc) (headDigit dst)
      (List.mem_range.mpr (by have := h.target_head_le; omega))
    simp only [decide_eq_true_eq] at hy
    exact hy ⟨h.high_exit, h.nonmoving hz⟩ (hnext hz)

private def headAnchorDistance (t : Nat) : Nat := (4 - t % 4) % 4

/-- Three backwards steps reach a moving-edge anchor, with true 239-to-0. -/
theorem caps_head_domain (width : Nat) (rows : List (List Nat))
    (h : capsB width rows = true) (t : Nat) (ht : t < 240) :
    headDigit (rows.getD t []) ∈ headDomain t := by
  have aux : ∀ n t, headAnchorDistance t = n → t < 240 →
      headDigit (rows.getD t []) ∈ headDomain t := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro t hn ht
        apply head_domain_of_next width t (rows.getD t [])
          (rows.getD ((t + 1) % 240) []) ht (caps_head_data width rows h t ht)
        intro hz
        have hmod : t % 4 ≠ 0 := by
          intro hzero
          simp [advance, hzero] at hz
        have hlt : headAnchorDistance ((t + 1) % 240) < n := by
          unfold headAnchorDistance at hn ⊢
          omega
        exact ih _ hlt _ rfl (Nat.mod_lt _ (by decide))
  exact aux (headAnchorDistance t) t rfl ht

theorem caps_head_eq_bulk_outside_exceptions
    (width : Nat) (rows : List (List Nat)) (h : capsB width rows = true)
    (t : Nat) (ht : t < 240)
    (h25 : t % 80 ≠ 25) (h26 : t % 80 ≠ 26)
    (h27 : t % 80 ≠ 27) (h45 : t % 80 ≠ 45) :
    headDigit (rows.getD t []) = (leftRow t).getD (cut t % 20) 0 := by
  have hd := caps_head_domain width rows h t ht
  simpa only [headDomain, h25, h26, h27, h45, ↓reduceIte,
    List.mem_singleton] using hd

#print axioms headDomainCheck_all
#print axioms head_domain_of_next
#print axioms caps_head_domain
#print axioms caps_head_eq_bulk_outside_exceptions
end W20ScalarT240
