import P196.Boundaries.V3Junctions.JunctionTail.EvenSplice

/-! Complete paired three-coefficient dynamics.  The two inlet carries are
computed from the same finite remainder and its literal even successor.
No closed domain, returning junction, or new temporal path is asserted. -/
namespace V3NeutralChannel.PairedPrefix
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def lowOut3 (t x y z : Nat) : Nat :=
  (z + (y + (x + mwcU 10 (B t) (U t)) / 10) / 10) / 10

def evenThree (t x y z e : Nat) : List Nat :=
  let c := mwcU 10 (B t) (U t)
  let r₂ := (z + e) / 10
  let r₁ := (y + r₂) / 10
  let r₀ := (x + r₁) / 10
  [(x + c) % 10 + (norm 10 (U t).reverse r₀).1.headD 0,
   (y + (x + c) / 10) % 10 + (x + r₁) % 10,
   (z + (y + (x + c) / 10) / 10) % 10 + (y + r₂) % 10]

def oddThree (t x y z e : Nat) : List Nat :=
  let c := mwcU 10 (B t) (U t)
  let r₂ := (z + e) / 10
  let r₁ := (y + r₂) / 10
  [(x + c) % 10 + (x + r₁) % 10,
   (y + (x + c) / 10) % 10 + (y + r₂) % 10,
   (z + (y + (x + c) / 10) / 10) % 10 + (z + e) % 10]

def firstInlet (t : Nat) (A : List Nat) : Nat :=
  (norm 10 A.reverse (rightCarry t)).2

def evenRest (t x y z : Nat) (A : List Nat) : List Nat :=
  List.zipWith (· + ·) (norm 10 A (lowOut3 t x y z)).1
    ((z + firstInlet t A) % 10 :: (norm 10 A.reverse (rightCarry t)).1.reverse)

def oddRest (t x y z : Nat) (A : List Nat) : List Nat :=
  List.zipWith (· + ·) (norm 10 A (lowOut3 t x y z)).1
    (norm 10 A.reverse (rightCarry t)).1.reverse

def evenWhole (t : Nat) (J : List Nat) : List Nat :=
  List.zipWith (· + ·) (norm 10 J (mwcU 10 (B t) (U t))).1
    ((norm 10 (U t).reverse (norm 10 J.reverse (rightCarry t)).2).1.headD 0 ::
      (norm 10 J.reverse (rightCarry t)).1.reverse)

def oddWhole (t : Nat) (J : List Nat) : List Nat := oddMiddle t J

theorem even_factor (t x y z : Nat) (A : List Nat) :
    evenWhole t (x :: y :: z :: A) =
      evenThree t x y z (firstInlet t A) ++ evenRest t x y z A := by
  simp [evenWhole, evenThree, evenRest, firstInlet, lowOut3, norm_cons,
    norm_append, norm_nil, List.reverse_cons, List.reverse_append]

theorem odd_factor (t x y z : Nat) (A : List Nat) :
    oddWhole t (x :: y :: z :: A) =
      oddThree t x y z (firstInlet t A) ++ oddRest t x y z A := by
  simp [oddWhole, oddMiddle, oddThree, oddRest, firstInlet, lowOut3, norm_cons,
    norm_append, norm_nil, List.reverse_cons, List.reverse_append]

theorem evenWhole_eq_middle (t : Nat) (A : List Nat) (z : Nat)
    (hJ : ∀ v ∈ A ++ [z], v ≤ 18) :
    evenWhole t (A ++ [z]) = evenMiddle t A z := by
  have hr := right_carry t (A ++ [z]) hJ
  have he : mweJb 10 (B t) (U t) (A ++ [z]) (V t) (C t) =
      (norm 10 (A ++ [z]).reverse (rightCarry t)).2 := by
    unfold mweJb
    rw [hr]
  unfold evenWhole evenMiddle
  rw [he]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, norm_cons, List.reverse_cons]
  have hl : (norm 10 (A ++ [z]) (mwcU 10 (B t) (U t))).1.length =
      ((norm 10 (U t).reverse
        (norm 10 A.reverse ((z + rightCarry t) / 10)).2).1.headD 0 ::
        (norm 10 A.reverse ((z + rightCarry t) / 10)).1.reverse).length := by
    simp [norm_length, Nat.add_comm]
  have hz := List.zipWith_append (f := fun a b : Nat => a + b)
    (l₁' := []) (l₂' := [(z + rightCarry t) % 10]) hl
  simpa only [List.append_nil, List.zipWith_nil_left, List.cons_append] using hz

private theorem norm_head_le (T : List Nat) (c : Nat) :
    (norm 10 T c).1.headD 0 ≤ 9 := by
  cases h : (norm 10 T c).1 with
  | nil => simp [h]
  | cons x A =>
    have hx := norm_digit_lt 10 (by decide) T c x (by simp [h])
    simpa [h] using (show x ≤ 9 by omega)

theorem evenWhole_bounded (t : Nat) (J : List Nat) :
    ∀ v ∈ evenWhole t J, v ≤ 18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro v hv
    have h := norm_digit_lt 10 (by decide) J (mwcU 10 (B t) (U t)) v hv
    omega
  · intro v hv
    simp only [List.mem_cons, List.mem_reverse] at hv
    rcases hv with rfl | hv
    · exact norm_head_le _ _
    · have h := norm_digit_lt 10 (by decide) J.reverse (rightCarry t) v hv
      omega

theorem whole_lengths (t : Nat) (J : List Nat) :
    (evenWhole t J).length = J.length ∧ (oddWhole t J).length = J.length := by
  simp [evenWhole, oddWhole, oddMiddle, norm_length]

theorem rest_lengths (t x y z : Nat) (A : List Nat) :
    (evenRest t x y z A).length = A.length ∧
      (oddRest t x y z A).length = A.length := by
  simp [evenRest, oddRest, norm_length]

/-- Complete original pair of splices.  The even right port and both actual
odd ports remain on the right-hand side, so this is also sufficient. -/
theorem paired_splice_iff (t : Nat) (A K L : List Nat) (z : Nat)
    (ht : t % 2 = 0) (hJ : ∀ v ∈ A ++ [z], v ≤ 18) :
    (mwNextJ 10 (B t) (U t) (A ++ [z]) (V t) (C t) =
        U (t + 1) ++ (K ++ V (t + 1)) ∧
      mwNextJ 10 (B (t + 1)) (U (t + 1)) K (V (t + 1)) (C (t + 1)) =
        U (t + 2) ++ (L ++ V (t + 2))) ↔
    tailAllowed t z (norm 10 A (mwcU 10 (B t) (U t))).2 ∧
      evenWhole t (A ++ [z]) = K ∧
      mweJb 10 (B (t + 1)) (U (t + 1)) (evenWhole t (A ++ [z]))
        (V (t + 1)) (C (t + 1)) = P8UniversalPump.highCarry (phase (t + 1)) ∧
      mweJ 10 (B (t + 1)) (U (t + 1)) (evenWhole t (A ++ [z])) = 0 ∧
      oddWhole (t + 1) (evenWhole t (A ++ [z])) = L := by
  have heven := even_splice_iff t A K z ht hJ
  have heq := evenWhole_eq_middle t A z hJ
  have ht1 : (t + 1) % 2 = 1 := by omega
  have hodd := odd_splice_iff (t + 1) (evenWhole t (A ++ [z])) L ht1
    (evenWhole_bounded t (A ++ [z]))
  constructor
  · rintro ⟨h₀, h₁⟩
    obtain ⟨hr, hm⟩ := heven.mp h₀
    have hk := heq.trans hm
    rw [← hk] at h₁
    exact ⟨hr, hk, hodd.mp h₁⟩
  · rintro ⟨hr, hk, hoddPorts⟩
    refine ⟨heven.mpr ⟨hr, heq.symm.trans hk⟩, ?_⟩
    rw [← hk]
    exact hodd.mpr hoddPorts

def secondInlet (t x y z : Nat) (A : List Nat) : Nat :=
  firstInlet (t + 1) (evenRest t x y z A)

def pairedThree (t x y z : Nat) (A : List Nat) : List Nat :=
  let P := evenThree t x y z (firstInlet t A)
  oddThree (t + 1) (P.headD 0) (P.tail.headD 0) ((P.drop 2).headD 0)
    (secondInlet t x y z A)

def pairedRest (t x y z : Nat) (A : List Nat) : List Nat :=
  let P := evenThree t x y z (firstInlet t A)
  oddRest (t + 1) (P.headD 0) (P.tail.headD 0) ((P.drop 2).headD 0)
    (evenRest t x y z A)

/-- In particular the second inlet is computed after the complete even
remainder update.  No independent temporal carry word is postulated. -/
theorem paired_factor (t x y z : Nat) (A : List Nat) :
    oddWhole (t + 1) (evenWhole t (x :: y :: z :: A)) =
      pairedThree t x y z A ++ pairedRest t x y z A := by
  rw [even_factor]
  unfold pairedThree pairedRest secondInlet
  simp only [evenThree, List.cons_append, List.nil_append, List.headD_cons,
    List.tail_cons, List.drop_succ_cons, List.drop_zero]
  exact odd_factor _ _ _ _ _

private theorem actual_evenWhole (t : Nat) (J K : List Nat)
    (ht : t % 2 = 0) (hJ : ∀ v ∈ J, v ≤ 18) (hne : J ≠ [])
    (hs : mwNextJ 10 (B t) (U t) J (V t) (C t) =
      U (t + 1) ++ (K ++ V (t + 1))) : evenWhole t J = K := by
  rcases List.eq_nil_or_concat J with h | ⟨A,z,h⟩
  · exact False.elim (hne h)
  · simp only [List.concat_eq_append] at h
    subst J
    exact (evenWhole_eq_middle t A z hJ).trans
      ((even_splice_iff t A K z ht hJ).mp hs).2

/-- The literal successor remainder and both original carry inlets.  This
connects the functional two-step history to one actual full even splice. -/
theorem actual_remainder_history (t x y z : Nat) (A K : List Nat)
    (ht : t % 2 = 0) (hJ : ∀ v ∈ x :: y :: z :: A, v ≤ 18)
    (hs : mwNextJ 10 (B t) (U t) (x :: y :: z :: A) (V t) (C t) =
      U (t + 1) ++ (K ++ V (t + 1))) :
    K.drop 3 = evenRest t x y z A ∧
      (norm 10 A.reverse
        (mwcVb 10 (B t) (U t) (x :: y :: z :: A) (V t) (C t))).2 = firstInlet t A ∧
      (norm 10 (K.drop 3).reverse
        (mwcVb 10 (B (t + 1)) (U (t + 1)) K (V (t + 1)) (C (t + 1)))).2 =
          secondInlet t x y z A := by
  have hk := actual_evenWhole t (x :: y :: z :: A) K ht hJ (by simp) hs
  have hK : ∀ v ∈ K, v ≤ 18 := by
    rw [← hk]
    exact evenWhole_bounded t _
  have hrest : K.drop 3 = evenRest t x y z A := by
    rw [← hk, even_factor]
    simp [evenThree]
  refine ⟨hrest, ?_, ?_⟩
  · rw [right_carry t (x :: y :: z :: A) hJ]
    rfl
  · rw [right_carry (t + 1) K hK, hrest]
    rfl

#print axioms even_factor
#print axioms odd_factor
#print axioms evenWhole_eq_middle
#print axioms evenWhole_bounded
#print axioms whole_lengths
#print axioms rest_lengths
#print axioms paired_splice_iff
#print axioms paired_factor
#print axioms actual_remainder_history
end V3NeutralChannel.PairedPrefix
