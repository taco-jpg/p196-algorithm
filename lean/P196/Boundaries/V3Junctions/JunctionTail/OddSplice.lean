import P196.Boundaries.V3Junctions.JunctionTail.Ports

/-! Exact non-overflow junction dynamics with both actual exit carries.
These formulas characterize a full original splice, not merely its interior. -/
namespace V3JunctionTail
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def leftPort (t e : Nat) : List Nat :=
  List.zipWith (· + ·) (mwYU 10 (B t) (U t)) (norm 10 (U t).reverse e).1.reverse

def rightPort (t e : Nat) : List Nat :=
  List.zipWith (· + ·) (norm 10 (V t) e).1
    (norm 10 (V t).reverse (rightCarry t)).1.reverse

def oddMiddle (t : Nat) (J : List Nat) : List Nat :=
  List.zipWith (· + ·) (norm 10 J (mwcU 10 (B t) (U t))).1
    (norm 10 J.reverse (rightCarry t)).1.reverse

theorem odd_raw (t : Nat) (J : List Nat) (ht : t % 2 = 1)
    (hJ : ∀ x ∈ J, x ≤ 18) :
    mwNextJ 10 (B t) (U t) J (V t) (C t) =
      leftPort t (mweJb 10 (B t) (U t) J (V t) (C t)) ++
        (oddMiddle t J ++ rightPort t (mweJ 10 (B t) (U t) J)) := by
  have hg := (nonjunction_checks t J hJ).1
  have hg0 : growth t = 0 := by simp [growth, ht]
  have hr := right_carry t J hJ
  have hu : (mwYU 10 (B t) (U t)).length =
      (mwXUb1 10 (B t) (U t) J (V t) (C t)).reverse.length := by
    simp [mwXUb1, length_mwYU, norm_length]
  have hj : (mwDJ 10 (B t) (U t) J).length =
      (mwDJb 10 (B t) (U t) J (V t) (C t)).reverse.length := by
    simp [mwDJ, mwDJb, norm_length]
  unfold mwNextJ
  rw [hg, hg0]
  simp only [List.take_zero, List.reverse_nil, List.nil_append, List.drop_zero,
    mwMlo, mwMhi, List.reverse_append, List.append_assoc]
  rw [List.zipWith_append hu, List.zipWith_append hj]
  simp only [leftPort, oddMiddle, rightPort, mwXUb1, mwDJ, mwDJb, mwXV1, mwYVb, hr]

theorem odd_port_arithmetic_fin : ∀ t : Fin 24, ∀ lo hi : Fin 2,
    t.val % 2 = 1 →
      (leftPort t.val hi.val = U (t.val + 1) ↔
        hi.val = P8UniversalPump.highCarry (phase t.val)) ∧
      (rightPort t.val lo.val = V (t.val + 1) ↔ lo.val = 0) := by
  decide +kernel

theorem odd_port_arithmetic (t lo hi : Nat) (ht : t % 2 = 1)
    (hlo : lo ≤ 1) (hhi : hi ≤ 1) :
    (leftPort t hi = U (t + 1) ↔ hi = P8UniversalPump.highCarry (phase t)) ∧
    (rightPort t lo = V (t + 1) ↔ lo = 0) := by
  have hb0 := background_reduce t 0
  have hr := rightCarry_reduce t 0
  simp only [Nat.add_zero] at hb0 hr
  have hb1 := background_reduce t 1
  have hp : phase t = phase (t % 24) := by
    apply Fin.ext
    change t % 8 = (t % 24) % 8
    omega
  unfold leftPort rightPort
  rw [hb0.1, hb0.2.1, hb0.2.2.1, hb1.2.1, hb1.2.2.1, hr, hp]
  have htm : (t % 24) % 2 = 1 := by omega
  exact odd_port_arithmetic_fin ⟨t % 24, Nat.mod_lt _ (by decide)⟩
    ⟨lo, Nat.lt_succ_of_le hlo⟩ ⟨hi, Nat.lt_succ_of_le hhi⟩ htm

theorem odd_splice_iff (t : Nat) (J K : List Nat) (ht : t % 2 = 1)
    (hJ : ∀ x ∈ J, x ≤ 18) :
    mwNextJ 10 (B t) (U t) J (V t) (C t) = U (t + 1) ++ (K ++ V (t + 1)) ↔
      mweJb 10 (B t) (U t) J (V t) (C t) = P8UniversalPump.highCarry (phase t) ∧
      mweJ 10 (B t) (U t) J = 0 ∧ oddMiddle t J = K := by
  have hyp := background_hyp t J hJ
  have hp := odd_port_arithmetic t (mweJ 10 (B t) (U t) J)
    (mweJb 10 (B t) (U t) J (V t) (C t)) ht hyp.eJ_le hyp.eJb_le
  constructor
  · intro h
    have hk := splice_length t J K hJ h
    rw [odd_raw t J ht hJ] at h
    have hlen : (leftPort t (mweJb 10 (B t) (U t) J (V t) (C t))).length =
        (U (t + 1)).length := by
      simp [leftPort, length_mwYU, norm_length, (background_sizes t).1,
        (background_sizes (t + 1)).1]
    obtain ⟨hl, hs⟩ := List.append_inj h hlen
    have hm : (oddMiddle t J).length = K.length := by
      simp [oddMiddle, norm_length, hk]
    obtain ⟨hmiddle, hr⟩ := List.append_inj hs hm
    exact ⟨hp.1.mp hl, hp.2.mp hr, hmiddle⟩
  · rintro ⟨hhi, hlo, hm⟩
    rw [odd_raw t J ht hJ, hp.1.mpr hhi, hp.2.mpr hlo, hm]

#print axioms odd_raw
#print axioms odd_port_arithmetic
#print axioms odd_splice_iff
#print axioms odd_port_arithmetic_fin
end V3JunctionTail
