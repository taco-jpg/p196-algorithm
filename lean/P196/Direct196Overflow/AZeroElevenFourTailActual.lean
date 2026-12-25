import P196.Direct196Overflow.AZeroElevenFourTail
import P196.Direct196Overflow.AZeroLowGUpperSixNext
import P196.Direct196Overflow.AZeroFullColumns

/-!
The original SixContinuation witness supplies the same G/F/E suffix.
All eleven admissible rows and ten complete maps remain explicit.
Three original binary columns force consecutive G16 inputs; this is
only a necessary continuation, with no centre or family exclusion.
-/
namespace Direct196Overflow.AZeroElevenFourTailActual
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGUpperSixNext
open Direct196Overflow.AZeroElevenFourTail
set_option autoImplicit false
set_option Elab.async false

theorem physical_six_continuation_sixteen
    (w : Nat → Nat) (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hj : ∀ r, r < 11 → j+2 < W r)
    (hm : ∀ r, r < 10 → ∀ x, x < W r →
      nextColumns (q r) (W r) x = q (r+1) x)
    (hp : SixContinuation w (fun r => actualState (W r) (q r) j))
    (h16 : q 7 j = 16)
    (hb : ∀ c, c < 3 → q 10 (j+c) = 0 ∨ q 10 (j+c) = 11) :
    q 8 j = 14 ∧ q 9 j = 5 ∧ q 10 j = 11 ∧
    q 7 (j+1) = 16 ∧ q 8 (j+1) = 14 ∧
    q 9 (j+1) = 10 ∧ q 10 (j+1) = 0 := by
  rcases hp with ⟨_vg,_vh,_vi,_vf,_ve,_vd,_rg,_rl,_rh,_pb,_hb,
    _l,_i,_h,g,f,e,_arms⟩
  let s : Nat → Nat → State :=
    fun c r => actualState (W (7+r)) (q (7+r)) (j+c)
  let a : Nat → Nat → Nat := fun c r => q (7+r) (j+c)
  have ht : ∀ c, c < 3 → ∀ r, r < 3 →
      Transition (s c r) (a c r) (s (c+1) r) := by
    intro c hc r hr
    have rlt : 7+r < 11 := by omega
    have hfit := hj (7+r) rlt
    have hnext : j+(c+1) = (j+c)+1 := by omega
    simpa only [s,a,hnext] using
      AZeroFullColumns.actual_transition_full (W (7+r)) (q (7+r))
        (ha (7+r) rlt) (j+c) (by omega)
  have he : ∀ c, c < 3 → ∀ r, r < 3 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1) := by
    intro c hc r hr
    have rlt : 7+r < 11 := by omega
    have hfit := hj (7+r) rlt
    have hnext : j+(c+1) = (j+c)+1 := by omega
    have hrow : (7+r)+1 = 7+(r+1) := by omega
    simpa only [s,a,hnext,hrow] using
      (AZeroFullColumns.actual_emit_full (W (7+r)) (q (7+r))
        (ha (7+r) rlt) (j+c) (by omega)).trans
          (hm (7+r) (by omega) (j+c) (by omega))
  have hG : (s 0 0).overflow = 0 ∧ (s 0 0).low = 1 ∧ (s 0 0).high = 1 :=
    ⟨g.1,g.2.1,g.2.2.1⟩
  have hF : (s 0 1).overflow = 1 ∧ (s 0 1).low = 1 ∧ (s 0 1).delay.toNat = 0 :=
    ⟨f.1,f.2.1,f.2.2.2⟩
  have hE : (s 0 2).overflow = 0 ∧ (s 0 2).low = 0 ∧ (s 0 2).high = 0 :=
    ⟨e.1,e.2.1,e.2.2.1⟩
  simpa only [s,a,Nat.add_zero,Nat.reduceAdd] using
    sixteen_then_two_binary_columns (s 0) (s 1) (s 2) (s 3)
      (a 0) (a 1) (a 2)
      (ht 0 (by decide)) (he 0 (by decide))
      (ht 1 (by decide)) (he 1 (by decide))
      (ht 2 (by decide)) (he 2 (by decide))
      hG hF hE h16 (hb 0 (by decide)) (hb 1 (by decide)) (hb 2 (by decide))

#print axioms physical_six_continuation_sixteen
end Direct196Overflow.AZeroElevenFourTailActual
