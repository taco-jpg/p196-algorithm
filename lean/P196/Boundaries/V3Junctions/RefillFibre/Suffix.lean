import P196.Boundaries.V3Junctions.ComplementBuffer.Boundary

/-! Exact outside-prefix suffix dynamics for the complementary V buffer.
All boundary carries are computed from the full remaining finite prefix. -/
namespace V3RefillFibre.Suffix
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3ComplementBuffer.Boundary
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def stem (t : Nat) (P : List Nat) (z : Nat) : List Nat :=
  List.zipWith (· + ·)
    ((norm 10 P (mwcU 10 (B t) (U t))).1 ++ [(z+lowCarry t P)%10])
    ((norm 10 (U t).reverse
      (norm 10 P.reverse ((z+(buffer t).headD 0/10)/10)).2).1.headD 0 ::
      (norm 10 P.reverse ((z+(buffer t).headD 0/10)/10)).1.reverse)

def lastMiddle (t : Nat) (P : List Nat) (z : Nat) : Nat :=
  ((buffer t).headD 0+lowCarry t (P++[z]))%10 +
    (z+(buffer t).headD 0/10)%10

def nextLast (t : Nat) (P : List Nat) (z : Nat) : Nat :=
  (lastMiddle t P z+lowCarry (t+1) (stem t P z))%10 +
    (lastMiddle t P z+1)%10

private theorem norm_head_bound (P : List Nat) (c : Nat) :
    (norm 10 P c).1.headD 0≤9 := by
  cases h : (norm 10 P c).1 with
  | nil => simp [h]
  | cons x A =>
    have hx := norm_digit_lt 10 (by decide) P c x (by simp [h])
    simpa [h] using (show x≤9 by omega)

private theorem stem_bounded (t : Nat) (P : List Nat) (z : Nat) :
    ∀ v ∈ stem t P z, v≤18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro v hv
    simp only [List.mem_append,List.mem_singleton] at hv
    rcases hv with hv | rfl
    · have h := norm_digit_lt 10 (by decide) P (mwcU 10 (B t) (U t)) v hv
      omega
    · have h := Nat.mod_lt (z+lowCarry t P) (by decide : 0<10)
      omega
  · intro v hv
    simp only [List.mem_cons,List.mem_reverse] at hv
    rcases hv with rfl | hv
    · exact norm_head_bound _ _
    · have h := norm_digit_lt 10 (by decide) P.reverse
        ((z+(buffer t).headD 0/10)/10) v hv
      omega

/-- Full finite-word factorization, so the displayed final coefficient is
not obtained by dropping an unknown carry at the cut. -/
theorem middle_suffix (t : Nat) (P : List Nat) (z : Nat) :
    middle t (P++[z])=stem t P z++[lastMiddle t P z] := by
  have hlen :
      ((norm 10 P (mwcU 10 (B t) (U t))).1 ++ [(z+lowCarry t P)%10]).length =
      ((norm 10 (U t).reverse
        (norm 10 P.reverse ((z+(buffer t).headD 0/10)/10)).2).1.headD 0 ::
        (norm 10 P.reverse ((z+(buffer t).headD 0/10)/10)).1.reverse).length := by
    simp [norm_length,Nat.add_comm]
  unfold middle V3NeutralChannel.Recharge.leftPrefix
  simp only [norm_append,norm_cons,norm_nil,List.reverse_append,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.singleton_append,List.reverse_reverse,
    List.reverse_cons,List.cons_append,List.nil_append]
  change List.zipWith (· + ·)
    (((norm 10 P (mwcU 10 (B t) (U t))).1 ++ [(z+lowCarry t P)%10]) ++
      [((buffer t).headD 0+(z+lowCarry t P)/10)%10])
    (((norm 10 (U t).reverse
      (norm 10 P.reverse ((z+(buffer t).headD 0/10)/10)).2).1.headD 0 ::
      (norm 10 P.reverse ((z+(buffer t).headD 0/10)/10)).1.reverse) ++
      [(z+(buffer t).headD 0/10)%10]) = _
  rw [List.zipWith_append hlen]
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left]
  simp only [stem,lastMiddle,lowCarry,norm_append,norm_cons,norm_nil]

theorem middle_actual_exit (t : Nat) (P : List Nat) (z : Nat) :
    lowCarry (t+1) (middle t (P++[z])) =
      (lastMiddle t P z+lowCarry (t+1) (stem t P z))/10 := by
  rw [middle_suffix]
  simp only [lowCarry,norm_append,norm_cons,norm_nil]

/-- The paired full-buffer condition is a concrete threshold involving
the actual exit of the entire computed remaining stem. -/
theorem middle_exit_one_iff (t : Nat) (P : List Nat) (z : Nat) :
    lowCarry (t+1) (middle t (P++[z]))=1 ↔
      10≤lastMiddle t P z+lowCarry (t+1) (stem t P z) := by
  have hs := stem_bounded t P z
  have hc := norm_carry_le_one 10 (by decide) (stem t P z) _ hs
    (background_hyp (t+1) (stem t P z) hs).cU_le
  change lowCarry (t+1) (stem t P z)≤1 at hc
  have hr : lastMiddle t P z≤18 := by
    unfold lastMiddle
    have h0 := Nat.mod_lt ((buffer t).headD 0+lowCarry t (P++[z])) (by decide : 0<10)
    have h1 := Nat.mod_lt (z+(buffer t).headD 0/10) (by decide : 0<10)
    omega
  rw [middle_actual_exit]
  omega

theorem advance_suffix (t : Nat) (P : List Nat) (z : Nat) :
    advance t (P++[z]) =
      leftOdd (t+1) (stem t P z) ((lastMiddle t P z+1)/10) ++
        [nextLast t P z] := by
  unfold advance
  rw [middle_suffix]
  unfold leftOdd
  simp only [norm_append,norm_cons,norm_nil,List.reverse_append,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.singleton_append,List.reverse_reverse,
    List.reverse_cons]
  rw [List.zipWith_append (by simp [norm_length])]
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left]
  rfl

#print axioms middle_suffix
#print axioms middle_actual_exit
#print axioms middle_exit_one_iff
#print axioms advance_suffix
end V3RefillFibre.Suffix
