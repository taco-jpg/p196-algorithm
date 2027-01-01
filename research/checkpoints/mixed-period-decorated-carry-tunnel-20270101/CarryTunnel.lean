import P196.Foundations.LychrelDigitSums

/- Draft: not yet compiled. Uses the original decimal carry and nextColumns
   definitions, not a replacement reverse-and-add operation. -/
namespace MixedPeriodCarryTunnel
open DecimalDigits FoldedDecimal

private theorem low_zero (q : Nat → Nat) (L i : Nat)
    (hq : ∀ j, j < L → q j ≤ 18) (hi : i < L) (hz : q i = 0) :
    carry q (i+1) = 0 := by
  have hb := carry_bounded q L hq i (by omega)
  rw [carry, hz]
  omega

private theorem high_zero (q : Nat → Nat) (L i : Nat)
    (hq : ∀ j, j < L → q j ≤ 18)
    (hs : ∀ j, j < L → q j = q (L-1-j))
    (hi : i < L) (hz : q i = 0) : carry q (L-i) = 0 := by
  have hb := carry_bounded q L hq (L-1-i) (by omega)
  have he := (folded_carry_transition q L i hi hs).2
  rw [hz] at he
  omega

private theorem growth_from_eighteen (q : Nat → Nat) (L : Nat)
    (hL : 0 < L) (hq : ∀ j, j < L → q j ≤ 18)
    (hs : ∀ j, j < L → q j = q (L-1-j)) (hh : q 0 = 18) :
    carry q L = 1 := by
  have hb := carry_bounded q L hq (L-1-0) (by omega)
  have he := (folded_carry_transition q L 0 hL hs).2
  rw [hh] at he
  omega

private theorem decorated_pair (x : Nat) (hx : x = 9 ∨ x = 18) :
    x % 10 + (x / 10) % 10 = 9 := by
  rcases hx with h | h <;> rw [h] <;> decide

private theorem overflow_at_succ (q : Nat → Nat) (L j : Nat)
    (hj : j+1 < L) (hs : ∀ i, i < L → q i = q (L-1-i))
    (hg : carry q L = 1) :
    nextColumns q L (j+1) =
      (q (j+1) + carry q (j+1)) % 10 +
      (q j + carry q (L-1-j)) % 10 := by
  rw [folded_emission_overflow q L (j+1) hj hg,
      folded_delay_update q L j (by omega) hs]

/-- Every decorated pair (9 or 18,0) in the initial prefix is mapped
    to (9,9), with the genuine growth fixed by the first coefficient 18.
    L is the full symmetric input column width, not a padded ghost width. -/
theorem decorated_prefix_birth (q : Nat → Nat) (L k : Nat)
    (hk : 0 < k) (hL : 2*k < L)
    (hq : ∀ i, i < L → q i ≤ 18)
    (hs : ∀ i, i < L → q i = q (L-1-i))
    (hhead : q 0 = 18)
    (heven : ∀ j, j < k → q (2*j) = 9 ∨ q (2*j) = 18)
    (hodd : ∀ j, j < k → q (2*j+1) = 0) :
    carry q L = 1 ∧ ∀ i, i < 2*k → nextColumns q L i = 9 := by
  have hg := growth_from_eighteen q L (by omega) hq hs hhead
  have hl : ∀ j, j < k → carry q (2*j) = 0 := by
    intro j hj
    cases j with
    | zero => rfl
    | succ j =>
      have hz := low_zero q L (2*j+1) hq (by omega) (hodd j (by omega))
      have he : 2*(j+1) = (2*j+1)+1 := by omega
      rw [he]
      exact hz
  have hr : ∀ j, j < k → carry q (L-1-2*j) = 0 := by
    intro j hj
    have hz := high_zero q L (2*j+1) hq hs (by omega) (hodd j hj)
    have he : L-1-2*j = L-(2*j+1) := by omega
    rw [he]
    exact hz
  have evenOut : ∀ j, j < k → nextColumns q L (2*j) = 9 := by
    intro j hj
    cases j with
    | zero =>
      have h1 : carry q 1 = 1 := by
        change (q 0 + 0) / 10 = 1
        rw [hhead]
      have he := next_column_overflow_outer q L (by omega) hg
      rw [hhead, h1] at he
      change nextColumns q L 0 = 9
      omega
    | succ j =>
      have hi : 2*(j+1) < L := by omega
      have hprev : 2*(j+1) = (2*j+1)+1 := by omega
      have hz : q (2*j+1) = 0 := hodd j (by omega)
      have hh := (folded_carry_transition q L (2*(j+1)) hi hs).2
      rw [hr (j+1) hj] at hh
      have eqh : L-1-(2*j+1) = L-2*(j+1) := by omega
      have he := overflow_at_succ q L (2*j+1) (by omega) hs hg
      rw [← hprev, hl (j+1) hj, hz, eqh, hh] at he
      have hp := decorated_pair (q (2*(j+1))) (heven (j+1) hj)
      omega
  have oddOut : ∀ j, j < k → nextColumns q L (2*j+1) = 9 := by
    intro j hj
    have hi : 2*j+1 < L := by omega
    have he := overflow_at_succ q L (2*j) hi hs hg
    have hc := (folded_carry_transition q L (2*j) (by omega) hs).1
    rw [hl j hj] at hc
    rw [hodd j hj, hc, hr j hj] at he
    have hp := decorated_pair (q (2*j)) (heven j hj)
    omega
  refine ⟨hg, ?_⟩
  intro i hi
  let j := i/2
  have hj : j < k := by dsimp [j]; omega
  by_cases he : i % 2 = 0
  · have hi' : i = 2*j := by dsimp [j]; omega
    rw [hi']
    exact evenOut j hj
  · have hi' : i = 2*j+1 := by dsimp [j]; omega
    rw [hi']
    exact oddOut j hj

/-- The second-clock overflow is read through a prefix of nines, using
    the actual backward carry, regardless of the prefix length. -/
theorem nine_prefix_transmits (q : Nat → Nat) (L k : Nat)
    (hL : k < L) (hq : ∀ i, i < L → q i ≤ 18)
    (hs : ∀ i, i < L → q i = q (L-1-i))
    (hn : ∀ i, i < k → q i = 9) :
    carry q L = carry q (L-k) := by
  have hstep : ∀ i, i < k → carry q (L-i) = carry q (L-(i+1)) := by
    intro i hi
    have hc := (folded_carry_transition q L i (by omega) hs).2
    have hb := carry_bounded q L hq (L-1-i) (by omega)
    have he : L-1-i = L-(i+1) := by omega
    rw [hn i hi, he] at hc
    rw [he] at hb
    omega
  have hall : ∀ i, i ≤ k → carry q L = carry q (L-i) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      exact (ih (by omega)).trans (hstep i (by omega))
  exact hall k (by omega)

/-- The first coefficient after a decorated prefix can be 10 or 5,
    depending on the remote source phase. This is the actual full-width
    output of the original folded arithmetic. -/
theorem remote_seam (q : Nat → Nat) (L k : Nat)
    (hk : 0 < k) (hL : 2*k+1 < L)
    (hq : ∀ i, i < L → q i ≤ 18)
    (hs : ∀ i, i < L → q i = q (L-1-i))
    (hhead : q 0 = 18) (hz : q (2*k-1) = 0) :
    (q (2*k) = 9 → q (2*k+1) = 14 → nextColumns q L (2*k) = 10) ∧
    (q (2*k) = 14 → nextColumns q L (2*k) = 5) := by
  have hg := growth_from_eighteen q L (by omega) hq hs hhead
  have hindex : (2*k-1)+1 = 2*k := by omega
  have hl := low_zero q L (2*k-1) hq (by omega) hz
  rw [hindex] at hl
  have ho := overflow_at_succ q L (2*k-1) (by omega) hs hg
  have hhidx : L-1-(2*k-1) = L-2*k := by omega
  rw [hindex, hl, hz, hhidx] at ho
  have ht := (folded_carry_transition q L (2*k) (by omega) hs).2
  have hb := carry_bounded q L hq (L-1-2*k) (by omega)
  constructor
  · intro h9 h14
    have hh := (folded_carry_transition q L (2*k+1) (by omega) hs).2
    have hb' := carry_bounded q L hq (L-1-(2*k+1)) (by omega)
    have heq : L-(2*k+1) = L-1-2*k := by omega
    rw [h14, heq] at hh
    omega
  · intro h14
    omega

/-- Local erosion lemma: a homogeneous folded interval remains
    homogeneous at each strictly interior pair on an F clock. -/
theorem uniform_F_local (x a b c d : Nat)
    (hx : x ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (h1 : a = (x+b)/10) (h2 : c = (x+d)/10) :
    x ≠ 9 → (x+a)%10 + (x+c)%10 = 2*((x+x/10)%10) := by
  intro hn
  omega

/-- Carry through a homogeneous digit-sum interval is idempotent.
    This includes neutral 9, where the inherited bit is retained. -/
theorem carry_idempotent (x a : Nat) (hx : x ≤ 18) (ha : a ≤ 1) :
    (x + (x+a)/10)/10 = (x+a)/10 := by
  omega

/-- Abstract all-time consequence of erosion by at most one column at
    each end per ordinary clock. The premise is local, not a temporal
    return assumption; its application uses the physical carry rules. -/
theorem erosion_cone (q : Nat → Nat → Nat) (L x : Nat)
    (h0 : ∀ i, i < L → q 0 i = x)
    (hstep : ∀ t a b z : Nat,
      (∀ i, a ≤ i → i < b → q t i = z) →
      ∃ z', ∀ i, a+1 ≤ i → i+1 < b → q (t+1) i = z') :
    ∀ t, ∃ z, ∀ i, t ≤ i → i+t < L → q t i = z := by
  intro t
  induction t with
  | zero =>
    exact ⟨x, by intro i _ hi; apply h0; omega⟩
  | succ t ih =>
    rcases ih with ⟨z, hz⟩
    have h : ∀ i, t ≤ i → i < L-t → q t i = z := by
      intro i ha hb
      exact hz i ha (by omega)
    rcases hstep t t (L-t) z h with ⟨z', hz'⟩
    exact ⟨z', by intro i ha hb; exact hz' i (by omega) (by omega)⟩

#print axioms decorated_prefix_birth
#print axioms nine_prefix_transmits
#print axioms remote_seam
#print axioms uniform_F_local
#print axioms carry_idempotent
#print axioms erosion_cone
end MixedPeriodCarryTunnel
