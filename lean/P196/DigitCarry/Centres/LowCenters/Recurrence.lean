import P196.DigitCarry.Centres.LowCenters.CentralAncestry

/-! REPORT_206 §7: recurrent low centers in every ordinary positive decimal
reverse-and-add orbit. No palindrome-avoidance assumption is made. -/

namespace PaperLowCenters

open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory Lychrel196

theorem iterPairs_add (q : Nat → Nat) (L s t : Nat) :
    iterPairs (iterPairs q L s).2 (iterPairs q L s).1 t = iterPairs q L (s+t) := by
  induction t with
  | zero => simp [iterPairs]
  | succ t ih =>
      have h := congrArg
        (fun p : Nat × (Nat → Nat) => (nextWidth p.2 p.1, nextColumns p.2 p.1)) ih
      simpa only [iterPairs, Nat.add_assoc] using h

private theorem below_eighteen_low (v : Nat) :
    ∀ (q : Nat → Nat) (L : Nat), center q L = v → Admissible L q → v < 18 →
      ∃ t, center (iterPairs q L t).2 (iterPairs q L t).1 ≤ 9 := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
      intro q L he ha htop
      by_cases hlo : v ≤ 9
      · exact ⟨0, by simpa only [iterPairs, he] using hlo⟩
      · have hx : 10 ≤ center q L := by omega
        let q1 := nextColumns q L
        let L1 := nextWidth q L
        have ha1 : Admissible L1 q1 := NormalizationBridge.admissible_next q L ha
        have hstep := high_center_step q L ha hx
        have hmono : center q1 L1 ≤ v := by simpa only [he] using hstep.1
        by_cases hlt : center q1 L1 < v
        · obtain ⟨t,ht⟩ := ih (center q1 L1) hlt q1 L1 rfl ha1 (by omega)
          have hi : iterPairs q1 L1 t = iterPairs q L (1+t) :=
            iterPairs_add q L 1 t
          exact ⟨1+t, by simpa only [hi] using ht⟩
        · have hv1 : center q1 L1 = v := by omega
          have heven : L1 % 2 = 0 := high_nondecrease_forces_even q L ha hx
            (by omega) (by change center q L ≤ center q1 L1; omega)
          let q2 := nextColumns q1 L1
          let L2 := nextWidth q1 L1
          have ha2 : Admissible L2 q2 := NormalizationBridge.admissible_next q1 L1 ha1
          have hstep2 := high_center_step q1 L1 ha1 (by omega)
          have hdef := hstep2.2 (Or.inl heven)
          have hlt2 : center q2 L2 < v := by change center q2 L2+18 ≤ 2*center q1 L1 at hdef; omega
          obtain ⟨t,ht⟩ := ih (center q2 L2) hlt2 q2 L2 rfl ha2 (by omega)
          have hi : iterPairs q2 L2 t = iterPairs q L (2+t) :=
            iterPairs_add q L 2 t
          exact ⟨2+t, by simpa only [hi] using ht⟩

theorem low_eventually_below_eighteen (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hx : center q L < 18) :
    ∃ t, center (iterPairs q L t).2 (iterPairs q L t).1 ≤ 9 :=
  below_eighteen_low (center q L) q L rfl ha hx

/-- Every admissible ordinary pair word eventually has a low center. -/
theorem low_eventually (q : Nat → Nat) (L : Nat) (ha : Admissible L q) :
    ∃ t, center (iterPairs q L t).2 (iterPairs q L t).1 ≤ 9 := by
  have hb := center_bound q L ha
  by_cases ht : center q L < 18
  · exact low_eventually_below_eighteen q L ha ht
  · have he : center q L = 18 := by omega
    obtain ⟨s,hs⟩ := center_eighteen_exits q L ha he
    obtain ⟨t,ht⟩ := low_eventually_below_eighteen (iterPairs q L s).2
      (iterPairs q L s).1 (iterPairs_admissible q L s ha) hs
    rw [iterPairs_add] at ht
    exact ⟨s+t,ht⟩

/-- Exact all-time recurrence on the unchanged pair-word dynamics. -/
theorem low_centers_recur (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (t0 : Nat) :
    ∃ t, t0 ≤ t ∧ center (iterPairs q L t).2 (iterPairs q L t).1 ≤ 9 := by
  obtain ⟨s,hs⟩ := low_eventually (iterPairs q L t0).2 (iterPairs q L t0).1
    (iterPairs_admissible q L t0 ha)
  rw [iterPairs_add] at hs
  exact ⟨t0+s, by omega, hs⟩

/-- The source statement for ordinary positive integers, without any supplied
carry schedule, invariant, or infinite-orbit premise. -/
theorem ordinary_low_centers_recur (n : Nat) (hn : 0 < n) (t0 : Nat) :
    ∃ t, t0 ≤ t ∧ ∃ d L, Canonical (orbit n t) d L ∧ center (columnSum d L) L ≤ 9 := by
  obtain ⟨d,L,hcan⟩ := canonical_exists n hn
  have ha := NormalizationBridge.canonical_admissible n d L hcan
  obtain ⟨t,htt,hlo⟩ := low_centers_recur (columnSum d L) L ha t0
  obtain ⟨e,he,hr⟩ := iterPairs_representation n d (columnSum d L) L t hcan
    (fun _ _ => rfl)
  refine ⟨t,htt,e,(iterPairs (columnSum d L) L t).1,he,?_⟩
  unfold center at *
  rw [hr _ (center_index _ he.1)]
  exact hlo

/-- Thus no positive ordinary orbit can keep its physical center high at every
phase after any finite starting time. -/
theorem not_permanently_high_center (n : Nat) (hn : 0 < n) (t0 : Nat) :
    ¬ ∀ t, t0 ≤ t → ∀ d L, Canonical (orbit n t) d L →
      10 ≤ center (columnSum d L) L := by
  intro h
  obtain ⟨t,htt,d,L,hcan,hlo⟩ := ordinary_low_centers_recur n hn t0
  have hhi := h t htt d L hcan
  omega

/-- At an odd-width low-center state the middle decimal digit is at most four. -/
theorem odd_low_middle_digit (d : Nat → Nat) (L : Nat) (hL : 0 < L)
    (hodd : L % 2 = 1) (hlo : center (columnSum d L) L ≤ 9) :
    d ((L-1)/2) ≤ 4 := by
  have hm : L-1-(L-1)/2 = (L-1)/2 := by omega
  simp only [center, columnSum, reflected, hm] at hlo
  omega

end PaperLowCenters
