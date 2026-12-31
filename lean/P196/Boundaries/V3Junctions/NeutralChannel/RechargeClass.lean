import P196.Boundaries.V3Junctions.NeutralChannel.Recharge

/-! Deeper LEFT recharge-class preservation with the complete upstream
normalization carry retained.  No finite cap return or full edge is claimed. -/
namespace V3NeutralChannel.Recharge
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem prefix_append_cell (t : Nat) (P : List Nat) (v w : Nat)
    (hhi : (v + w / 10) / 10 = v / 10) :
    leftPrefix t (P ++ [v]) w = leftPrefix t P v ++
      [(w + (v + lowCarry t P) / 10) % 10 + (v + w / 10) % 10] := by
  have hlen :
      ((norm 10 P (mwcU 10 (B t) (U t))).1 ++
        [(v + (norm 10 P (mwcU 10 (B t) (U t))).2) % 10]).length =
      ((norm 10 (U t).reverse (norm 10 P.reverse (v / 10)).2).1.headD 0 ::
        (norm 10 P.reverse (v / 10)).1.reverse).length := by
    simp [norm_length, Nat.add_comm]
  have hz := List.zipWith_append (f := fun a b : Nat => a + b)
    (l₁' := [(w + (v + lowCarry t P) / 10) % 10])
    (l₂' := [(v + w / 10) % 10]) hlen
  simpa [leftPrefix, lowCarry, norm_append, norm_cons, norm_nil,
    List.reverse_append, List.reverse_cons, List.append_assoc, hhi] using hz

private theorem prefix_low_le (t : Nat) (P : List Nat)
    (hP : ∀ x ∈ P, x ≤ 18) : lowCarry t P ≤ 1 :=
  norm_carry_le_one 10 (by decide) P _ hP (background_hyp t P hP).cU_le

private theorem prefix_finite (t : Nat) (P : List Nat) (v w : Nat)
    (_hP : ∀ x ∈ P, x ≤ 18) (hv : v ≤ 18) (hn : v ≠ 9) (hw : w ≤ 18) :
    leftPrefix t (P ++ [v]) w = leftPrefix t P v ++
      [(w + (v + lowCarry t P) / 10) % 10 + (v + w / 10) % 10] := by
  apply prefix_append_cell
  omega

theorem prefix_cell11 (t : Nat) (P : List Nat) (v w : Nat)
    (hP : ∀ x ∈ P, x ≤ 18) (hv : v = 8 ∨ v = 17) (hw : w = 3 ∨ w = 12) :
    leftPrefix t (P ++ [v]) w = leftPrefix t P v ++ [11] := by
  have hc := prefix_low_le t P hP
  rw [prefix_finite t P v w hP (by omega) (by omega) (by omega)]
  congr 2
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> omega

theorem prefix_cell13 (t : Nat) (P : List Nat) (u v : Nat)
    (hP : ∀ x ∈ P, x ≤ 18) (hu : u = 5 ∨ u = 14) (hv : v = 8 ∨ v = 17) :
    leftPrefix t (P ++ [u]) v = leftPrefix t P u ++ [13] := by
  have hc := prefix_low_le t P hP
  rw [prefix_finite t P u v hP (by omega) (by omega) (by omega)]
  congr 2
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega

theorem prefix_cell12 (t : Nat) (P : List Nat) (a u : Nat)
    (hP : ∀ x ∈ P, x ≤ 18) (ha : a = 7 ∨ a = 16) (hu : u = 5 ∨ u = 14) :
    leftPrefix t (P ++ [a]) u = leftPrefix t P a ++ [12] := by
  have hc := prefix_low_le t P hP
  rw [prefix_finite t P a u hP (by omega) (by omega) (by omega)]
  congr 2
  rcases ha with rfl | rfl <;> rcases hu with rfl | rfl <;> omega

private theorem odd_tail1311 (t : Nat) (H : List Nat) (hH : ∀ x ∈ H, x ≤ 18) :
    lowCarry t (H ++ [13,11]) = 1 ∧
      leftOdd t (H ++ [13,11]) 0 = leftOdd t H 1 ++ [7 + lowCarry t H,3] := by
  have hc := prefix_low_le t H hH
  have hz := List.zipWith_append (f := fun a b : Nat => a + b)
    (l₁ := (norm 10 H (mwcU 10 (B t) (U t))).1)
    (l₂ := (norm 10 H.reverse 1).1.reverse)
    (l₁' := [3 + lowCarry t H,2]) (l₂' := [4,1]) (by simp [norm_length])
  rcases (by omega : lowCarry t H = 0 ∨ lowCarry t H = 1) with hc | hc
  all_goals
    change (norm 10 H (mwcU 10 (B t) (U t))).2 = _ at hc
    constructor
    · simp [lowCarry, norm_append, norm_cons, norm_nil, hc]
    · simpa [leftOdd, lowCarry, norm_append, norm_cons, norm_nil,
        List.reverse_append, List.reverse_cons, hc] using hz

private theorem odd_tail121311 (t : Nat) (H : List Nat) (hH : ∀ x ∈ H, x ≤ 18) :
    lowCarry t (H ++ [12,13,11]) = 1 ∧
      leftOdd t (H ++ [12,13,11]) 0 = leftOdd t H 1 ++ [5 + lowCarry t H,8,3] := by
  have hc := prefix_low_le t H hH
  have hz := List.zipWith_append (f := fun a b : Nat => a + b)
    (l₁ := (norm 10 H (mwcU 10 (B t) (U t))).1)
    (l₂ := (norm 10 H.reverse 1).1.reverse)
    (l₁' := [2 + lowCarry t H,4,2]) (l₂' := [3,4,1]) (by simp [norm_length])
  rcases (by omega : lowCarry t H = 0 ∨ lowCarry t H = 1) with hc | hc
  all_goals
    change (norm 10 H (mwcU 10 (B t) (U t))).2 = _ at hc
    constructor
    · simp [lowCarry, norm_append, norm_cons, norm_nil, hc]
    · simpa [leftOdd, lowCarry, norm_append, norm_cons, norm_nil,
        List.reverse_append, List.reverse_cons, hc] using hz

/-- The final3 coefficients return to the source recharge class for every
bounded upstream prefix.  Its next fourth coefficient is7/8, fixed by an
actual carry; the whole5-coefficient class is not asserted invariant. -/
theorem paired_class_five (t : Nat) (P : List Nat) (u v w y : Nat)
    (hP : ∀ x ∈ P, x ≤ 18) (hu : u = 5 ∨ u = 14) (hv : v = 8 ∨ v = 17)
    (hw : w = 3 ∨ w = 12) (hy : y = 2 ∨ y = 11) :
    leftOdd (t + 1) (leftEven t (P ++ [u,v,w,y,14]) 1 0) 1 =
      leftOdd (t + 1) (leftPrefix t P u) 1 ++
        [7 + lowCarry (t + 1) (leftPrefix t P u),3,11,14,9] := by
  have hPu : ∀ x ∈ P ++ [u], x ≤ 18 := by
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hP x hx
    · omega
  have hPuv : ∀ x ∈ P ++ [u,v], x ≤ 18 := by
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact hP x hx
    all_goals omega
  have he := (paired_left_recharge t (P ++ [u,v]) w y hPuv hw hy).2.2
  have hm : leftPrefix t (P ++ [u,v]) w = leftPrefix t P u ++ [13,11] := by
    rw [show P ++ [u,v] = (P ++ [u]) ++ [v] by simp [List.append_assoc]]
    rw [prefix_cell11 t (P ++ [u]) v w hPu hv hw, prefix_cell13 t P u v hP hu hv]
    simp only [List.append_assoc, List.singleton_append]
  rw [hm] at he
  have ho := odd_tail1311 (t + 1) (leftPrefix t P u) (leftPrefix_bounded t P u)
  rw [ho.1, ho.2] at he
  simpa only [List.append_assoc, List.cons_append, List.nil_append, Nat.reduceAdd] using he

/-- A sixth source coefficient makes the next fourth8 automatic.  The
remaining5/6 branch is still the actual carry of the complete prefix. -/
theorem paired_class_six (t : Nat) (P : List Nat) (a u v w y : Nat)
    (hP : ∀ x ∈ P, x ≤ 18) (ha : a = 7 ∨ a = 16) (hu : u = 5 ∨ u = 14)
    (hv : v = 8 ∨ v = 17) (hw : w = 3 ∨ w = 12) (hy : y = 2 ∨ y = 11) :
    leftOdd (t + 1) (leftEven t (P ++ [a,u,v,w,y,14]) 1 0) 1 =
      leftOdd (t + 1) (leftPrefix t P a) 1 ++
        [5 + lowCarry (t + 1) (leftPrefix t P a),8,3,11,14,9] := by
  have hPa : ∀ x ∈ P ++ [a], x ≤ 18 := by
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hP x hx
    · omega
  have hf := paired_class_five t (P ++ [a]) u v w y hPa hu hv hw hy
  rw [prefix_cell12 t P a u hP ha hu] at hf
  have hc := prefix_low_le (t + 1) (leftPrefix t P a) (leftPrefix_bounded t P a)
  have hz := List.zipWith_append (f := fun a b : Nat => a + b)
    (l₁ := (norm 10 (leftPrefix t P a) (mwcU 10 (B (t + 1)) (U (t + 1)))).1)
    (l₂ := (norm 10 (leftPrefix t P a).reverse 1).1.reverse)
    (l₁' := [2 + lowCarry (t + 1) (leftPrefix t P a)]) (l₂' := [3])
    (by simp [norm_length])
  have hcarry : lowCarry (t + 1) (leftPrefix t P a ++ [12]) = 1 := by
    simp [lowCarry, norm_append, norm_cons, norm_nil]
    change (12 + lowCarry (t + 1) (leftPrefix t P a)) / 10 = 1
    omega
  have hodd : leftOdd (t + 1) (leftPrefix t P a ++ [12]) 1 =
      leftOdd (t + 1) (leftPrefix t P a) 1 ++
        [5 + lowCarry (t + 1) (leftPrefix t P a)] := by
    rcases (by omega : lowCarry (t + 1) (leftPrefix t P a) = 0 ∨
        lowCarry (t + 1) (leftPrefix t P a) = 1) with hc | hc
    all_goals
      change (norm 10 (leftPrefix t P a) (mwcU 10 (B (t + 1)) (U (t + 1)))).2 = _ at hc
      simpa [leftOdd, lowCarry, norm_append, norm_cons, norm_nil,
        List.reverse_append, List.reverse_cons, hc] using hz
  rw [hcarry, hodd] at hf
  simpa only [List.append_assoc, List.cons_append, List.nil_append, Nat.reduceAdd] using hf

#print axioms prefix_cell11
#print axioms prefix_cell13
#print axioms prefix_cell12
#print axioms paired_class_five
#print axioms paired_class_six
end V3NeutralChannel.Recharge
