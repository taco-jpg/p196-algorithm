import Std

set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace P196MiddleFiniteDiagnostic01

private def PortCases (z a b c k p : Nat) : Prop :=
  (a = 0 → b = 0 → c = 0 →
    (z ≤ 2 ∨ z = 4) ∧ ((z = 2 ∨ z = 4) → p + 9 * k = 18)) ∧
  (a = 0 → b = 0 → c = 1 → 2 ≤ z ∧ z ≤ 4) ∧
  (a = 0 → b = 1 → c = 0 →
    4 ≤ z ∧ z ≤ 7 ∧ (z = 4 → k ≤ p ∧ p ≤ k + 1)) ∧
  (a = 0 → b = 1 → c = 1 → 7 ≤ z ∧ z ≤ 9) ∧
  (a = 1 → b = 0 → c = 0 →
    (z = 9 ∨ (10 ≤ z ∧ z ≤ 12) ∨ z = 14) ∧
      ((z = 9 ∨ z = 12 ∨ z = 14) → p + 9 * k = 18)) ∧
  (a = 1 → b = 0 → c = 1 →
    (z = 9 ∨ (12 ≤ z ∧ z ≤ 14)) ∧ (z = 9 → p + 9 * k = 9)) ∧
  (a = 1 → b = 1 → c = 0 →
    (z = 9 ∨ (14 ≤ z ∧ z ≤ 17)) ∧
      ((z = 9 ∨ z = 14) → k ≤ p ∧ p ≤ k + 1) ∧
      (z = 17 → p + 9 * k = 18)) ∧
  (a = 1 → b = 1 → c = 1 → 17 ≤ z ∧ z ≤ 18)

private theorem sixth_port_cases
    (z a b c u v w y v5 k p : Nat)
    (hz : z ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hu : u ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1) (hk : k ≤ 1)
    (hA : a = (z + u) / 10)
    (hY : y = z % 10 + (z + u) % 10)
    (hB : b = (y + v) / 10)
    (hV : v5 = (y + 1) % 10 + (y + v) % 10)
    (hC : c = (v5 + w) / 10)
    (hP : p = (v5 + k) % 10 + (v5 + w) % 10) :
    PortCases z a b c k p := by
  dbg_trace "P196_MIDDLE_STAGE: sixth_port_cases:start"
  subst a
  subst y
  subst b
  subst v5
  subst c
  subst p
  dbg_trace "P196_MIDDLE_STAGE: sixth_port_cases:after_substitution"
  have hTable :
      ∀ (zz : Fin 19) (uu vv ww kk : Fin 2),
        let aa := (zz.val + uu.val) / 10
        let yy := zz.val % 10 + (zz.val + uu.val) % 10
        let bb := (yy + vv.val) / 10
        let vv5 := (yy + 1) % 10 + (yy + vv.val) % 10
        let cc := (vv5 + ww.val) / 10
        let pp := (vv5 + kk.val) % 10 + (vv5 + ww.val) % 10
        aa ≤ 1 → bb ≤ 1 → cc ≤ 1 →
          PortCases zz.val aa bb cc kk.val pp := by
    dbg_trace "P196_MIDDLE_STAGE: sixth_port_cases:finite_table_start"
    dsimp only [PortCases]
    dbg_trace "P196_MIDDLE_STAGE: sixth_port_cases:finite_table_before_decide"
    clear ha hb hc hz hu hv hw hk z u v w k
    intro zz uu vv ww kk
    rcases zz with ⟨zz, hz19⟩
    rcases uu with ⟨uu, hu2⟩
    rcases vv with ⟨vv, hv2⟩
    rcases ww with ⟨ww, hw2⟩
    rcases kk with ⟨kk, hk2⟩
    have huCases : uu = 0 ∨ uu = 1 := by omega
    have hvCases : vv = 0 ∨ vv = 1 := by omega
    have hwCases : ww = 0 ∨ ww = 1 := by omega
    have hkCases : kk = 0 ∨ kk = 1 := by omega
    have hzCases : zz = 0 ∨ zz = 1 ∨ zz = 2 ∨ zz = 3 ∨ zz = 4 ∨
        zz = 5 ∨ zz = 6 ∨ zz = 7 ∨ zz = 8 ∨ zz = 9 ∨ zz = 10 ∨
        zz = 11 ∨ zz = 12 ∨ zz = 13 ∨ zz = 14 ∨ zz = 15 ∨
        zz = 16 ∨ zz = 17 ∨ zz = 18 := by omega
    rcases hzCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rcases huCases with rfl | rfl
    all_goals rcases hvCases with rfl | rfl
    all_goals rcases hwCases with rfl | rfl
    all_goals rcases hkCases with rfl | rfl
    all_goals simp
    dbg_trace "P196_MIDDLE_STAGE: sixth_port_cases:finite_table_end"
  dbg_trace "P196_MIDDLE_STAGE: sixth_port_cases:before_table_apply"
  exact hTable ⟨z, Nat.lt_succ_of_le hz⟩
    ⟨u, Nat.lt_succ_of_le hu⟩ ⟨v, Nat.lt_succ_of_le hv⟩
    ⟨w, Nat.lt_succ_of_le hw⟩ ⟨k, Nat.lt_succ_of_le hk⟩ ha hb hc
  dbg_trace "P196_MIDDLE_STAGE: sixth_port_cases:end"


#print axioms sixth_port_cases

end P196MiddleFiniteDiagnostic01
