import Std

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option stderrAsMessages false

namespace EightScalarDiagnostic04

def EightNextCases (x k : Nat) : Prop :=
  (x = 4 ∧ (k = 9 ∨ k = 10)) ∨
  (x = 6 ∧ k = 9) ∨
  (x = 7 ∧ (k = 9 ∨ k = 10)) ∨
  (x = 8 ∧ k = 10) ∨
  (x = 9 ∧ (k = 10 ∨ k = 14)) ∨
  ((x = 10 ∨ x = 11) ∧ k = 11)

theorem eight_next_scalar (x u v w z a b c d y r q k : Nat)
    (hxlo : 2 ≤ x) (hxhi : x ≤ 11)
    (hu : u ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1) (hz : z ≤ 1)
    (ha : a = (x + u) / 10)
    (hy : y = x % 10 + (x + u) % 10)
    (hb : b = (y + v) / 10)
    (hr : r = y % 10 + (y + v) % 10)
    (hc : c = (r + w) / 10)
    (hq : q = (r + 1) % 10 + (r + w) % 10)
    (hd : d = (q + z) / 10)
    (hk : k = 7 + 4 * a + 2 * b + c)
    (hcut : 1 = (k + d) / 10)
    (hallowed : k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 14) :
    EightNextCases x k := by
  dbg_trace "P196_TEN_EIGHT_STAGE: eight_next_scalar:start"
  let test (xx uu vv ww zz : Nat) : Bool :=
    let aa := (xx + uu) / 10
    let yy := xx % 10 + (xx + uu) % 10
    let bb := (yy + vv) / 10
    let rr := yy % 10 + (yy + vv) % 10
    let cc := (rr + ww) / 10
    let qq := (rr + 1) % 10 + (rr + ww) % 10
    let dd := (qq + zz) / 10
    let kk := 7 + 4 * aa + 2 * bb + cc
    !decide (1 = (kk + dd) / 10) ||
      (!(decide (kk = 9) || decide (kk = 10) ||
          decide (kk = 11) || decide (kk = 14)) ||
        ((decide (xx = 4) && (decide (kk = 9) || decide (kk = 10))) ||
         (decide (xx = 6) && decide (kk = 9)) ||
         (decide (xx = 7) && (decide (kk = 9) || decide (kk = 10))) ||
         (decide (xx = 8) && decide (kk = 10)) ||
         (decide (xx = 9) && (decide (kk = 10) || decide (kk = 14))) ||
         ((decide (xx = 10) || decide (xx = 11)) && decide (kk = 11))))
  have hTable : ∀ (xx : Fin 10) (uu vv ww zz : Fin 2),
      test (xx.val + 2) uu.val vv.val ww.val zz.val = true := by
    clear hxlo hxhi hu hv hw hz ha hy hb hr hc hq hd hk hcut hallowed
    clear x u v w z a b c d y r q k
    dsimp only [test]
    decide
  dbg_trace "P196_TEN_EIGHT_STAGE: eight_next_scalar:finite_certificate"
  have hh := hTable
    ⟨x - 2, Nat.lt_succ_of_le (Nat.sub_le_sub_right hxhi 2)⟩
    ⟨u, Nat.lt_succ_of_le hu⟩ ⟨v, Nat.lt_succ_of_le hv⟩
    ⟨w, Nat.lt_succ_of_le hw⟩ ⟨z, Nat.lt_succ_of_le hz⟩
  dbg_trace "P196_TEN_EIGHT_STAGE: eight_next_scalar:applied_certificate"
  have hx : x - 2 + 2 = x := Nat.sub_add_cancel hxlo
  change test (x - 2 + 2) u v w z = true at hh
  rw [hx] at hh
  dbg_trace "P196_TEN_EIGHT_STAGE: eight_next_scalar:before_scalar_rewrite"
  simp only [test, ← ha, ← hy, ← hb, ← hr, ← hc, ← hq, ← hd, ← hk] at hh
  dbg_trace "P196_TEN_EIGHT_STAGE: eight_next_scalar:after_scalar_rewrite"
  have hct : decide (1 = (k + d) / 10) = true := decide_eq_true hcut
  have hat : (decide (k = 9) || decide (k = 10) ||
      decide (k = 11) || decide (k = 14)) = true := by
    simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using hallowed
  simp only [hct, hat, Bool.not_true, Bool.false_or] at hh
  simpa only [EightNextCases, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, or_assoc, and_assoc] using hh
  dbg_trace "P196_TEN_EIGHT_STAGE: eight_next_scalar:end"

#print axioms eight_next_scalar
end EightScalarDiagnostic04
