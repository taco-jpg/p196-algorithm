import P196.Orbit196N228Separation.PrefixPredecessorObstruction
import P196.Agent105NumericDecoder.Agent105DecoderTarget9df76b

/-! The existing exterior-observation collision at602 has no positive
ordinary reverse-add predecessor. Its two possible source widths fail
at two explicit output-digit pairs. This does not establish a safe
invariant for196 or exclude other causally consistent palindrome
predecessors. No new orbit sample or decoder search is introduced. -/
namespace Orbit196N228Separation.CausalPastWitness
open DecimalDigits FoldedDecimal
open Agent105DecoderTarget9df76b
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Least-significant-first encoding of the already published literal. -/
private def witnessDigits : List Nat :=
  [5,0,4,0,3,4,0,6,1,1,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,9,8,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,1,2,6,0,4,2,0,4,0,6,1]

private theorem witness_canonical :
    Canonical palindromePredecessor602
      (Agent101.digitFn witnessDigits) 261 := by
  have hd : Agent101.canonicalDigits witnessDigits := by decide
  have hl : witnessDigits.length = 261 := by rfl
  have hv : Agent101.natValue witnessDigits = palindromePredecessor602 := by
    decide
  simpa only [hv, hl] using (Agent101.canonicalDigits_iff witnessDigits).mp hd

/-- Two symmetric source columns cannot emit either indicated digit pair.
Only the actual binary carries are used. -/
private theorem incompatible_pair_scalar
    (q a b c d u v : Nat)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1) (_hd : d ≤ 1)
    (hl : u + 10*b = q+a) (hr : v + 10*d = q+c)
    (hbad : (u=5 ∧ v=1) ∨ (u=7 ∧ v=9)) : False := by
  rcases hbad with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

private theorem incompatible_pair
    (q : Nat → Nat) (L i j : Nat)
    (hq : ∀ k, k<L → q k≤18)
    (hi : i<L) (hj : j<L) (hs : q i=q j)
    (hbad : (output q i=5 ∧ output q j=1) ∨
      (output q i=7 ∧ output q j=9)) : False := by
  have ha := carry_bounded q L hq i (Nat.le_of_lt hi)
  have hb := carry_bounded q L hq (i+1) (Nat.succ_le_of_lt hi)
  have hc := carry_bounded q L hq j (Nat.le_of_lt hj)
  have hd := carry_bounded q L hq (j+1) (Nat.succ_le_of_lt hj)
  have hl := column_equation q i
  have hr := column_equation q j
  rw [← hs] at hr
  exact incompatible_pair_scalar (q i) (carry q i) (carry q (i+1))
    (carry q j) (carry q (j+1)) (output q i) (output q j)
    ha hb hc hd hl hr hbad

/-- The published602 observation witness has no genuine positive past
even one reverse-add step deep. Both possible source widths are retained. -/
theorem predecessor602_has_no_positive_predecessor :
    ¬ ∃ n, 0<n ∧ Lychrel196.step n=palindromePredecessor602 := by
  rintro ⟨n,hn,hstep⟩
  obtain ⟨d,L,hsource⟩ := canonical_exists n hn
  obtain ⟨h,hw,hp⟩ := canonical_predecessor_payload
    palindromePredecessor602 n (Agent101.digitFn witnessDigits) d
    261 L witness_canonical hsource hstep
  rcases hw with ⟨hwidth,_⟩ | ⟨hwidth,_,_⟩
  · have hL : L=261 := hwidth.symm
    subst L
    have hs : columnSum d 261 0=columnSum d 261 260 :=
      hp.1.2.2.2.1 0 (by decide)
    have hl : output (columnSum d 261) 0=5 :=
      (hp.2.1 0 (by decide)).trans (by decide)
    have hr : output (columnSum d 261) 260=1 :=
      (hp.2.1 260 (by decide)).trans (by decide)
    exact incompatible_pair (columnSum d 261) 261 0 260 hp.1.2.2.1
      (by decide) (by decide) hs (Or.inl ⟨hl,hr⟩)
  · have hwidth' : L+1=260+1 := hwidth.symm
    have hL : L=260 := Nat.add_right_cancel hwidth'
    subst L
    have hs : columnSum d 260 10=columnSum d 260 249 :=
      hp.1.2.2.2.1 10 (by decide)
    have hl : output (columnSum d 260) 10=7 :=
      (hp.2.1 10 (by decide)).trans (by decide)
    have hr : output (columnSum d 260) 249=9 :=
      (hp.2.1 249 (by decide)).trans (by decide)
    exact incompatible_pair (columnSum d 260) 260 10 249 hp.1.2.2.1
      (by decide) (by decide) hs (Or.inr ⟨hl,hr⟩)

/-- The exact196 base case and every actual successor avoid this one
noncausal observation witness. This is not palindrome avoidance. -/
theorem actual196_ne_predecessor602 (k : Nat) :
    Lychrel196.orbit 196 k ≠ palindromePredecessor602 := by
  cases k with
  | zero =>
      change 196 ≠ palindromePredecessor602
      decide
  | succ k =>
      intro he
      apply predecessor602_has_no_positive_predecessor
      exact ⟨Lychrel196.orbit 196 k,
        DecimalDigits.orbit_positive 196 (by decide) k, he⟩

#print axioms predecessor602_has_no_positive_predecessor
#print axioms actual196_ne_predecessor602
end Orbit196N228Separation.CausalPastWitness
