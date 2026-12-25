import P196.Actual196NongrowthAdjacency.OuterElevenActual196Residual

/-! SOURCE_ONLY_UNCOMPILED.
SAME actual0001000 fourth-eleven row, conditional fifth5..8:
joint sixth/future support from the actual six boundary carries.
No incoming inversion, orbit enumeration, additional age premise, or sufficiency claim.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenMiddleSixthSupport

open DecimalDigits FoldedDecimal Lychrel196
open OuterElevenSupport

set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem bit_cases (a : Nat) (ha : a ≤ 1) :
    a = 0 ∨ a = 1 := by
  dbg_trace "P196_MIDDLE_STAGE: bit_cases:start"
  omega
  dbg_trace "P196_MIDDLE_STAGE: bit_cases:end"

private theorem middle_cases (r : Nat) (hlo : 5 ≤ r) (hhi : r ≤ 8) :
    r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by
  dbg_trace "P196_MIDDLE_STAGE: middle_cases:start"
  omega
  dbg_trace "P196_MIDDLE_STAGE: middle_cases:end"

private theorem middle_width (L : Nat) (hL : 5 ≤ L) :
    L = 5 ∨ 6 ≤ L := by
  dbg_trace "P196_MIDDLE_STAGE: middle_width:start"
  omega
  dbg_trace "P196_MIDDLE_STAGE: middle_width:end"

private theorem fifth_not_one (r : Nat) (hr : 5 ≤ r) (he : r = 1) : False := by
  dbg_trace "P196_MIDDLE_STAGE: fifth_not_one:start"
  omega
  dbg_trace "P196_MIDDLE_STAGE: fifth_not_one:end"

private theorem back_indices (L : Nat) (hL : 6 ≤ L) :
    (L - 3 + 1 = L - 2) ∧ (L - 4 + 1 = L - 3) ∧
      (L - 5 + 1 = L - 4) := by
  dbg_trace "P196_MIDDLE_STAGE: back_indices:start"
  omega
  dbg_trace "P196_MIDDLE_STAGE: back_indices:end"

private theorem middle_first_values (r a : Nat)
    (hr0 : 5 ≤ r) (hr1 : r ≤ 8) (ha : a ≤ 1) :
    (r + a) / 10 = 0 ∧
    (r + 1) % 10 + (r + a) % 10 = 2 * r + 1 + a ∧
    (r + 1) / 10 = 0 := by
  dbg_trace "P196_MIDDLE_STAGE: middle_first_values:start"
  have _ := hr0
  omega
  dbg_trace "P196_MIDDLE_STAGE: middle_first_values:end"

private theorem middle_second_values (r a b y : Nat)
    (hr0 : 5 ≤ r) (hr1 : r ≤ 8) (ha : a ≤ 1) (hb : b ≤ 1)
    (hy : y = 2 * r + 1 + a) :
    (y + b) / 10 = 1 ∧ y / 10 = 1 ∧
      (y % 10 + (y + b) % 10) + 18 = 4 * r + 2 * a + b := by
  dbg_trace "P196_MIDDLE_STAGE: middle_second_values:start"
  omega
  dbg_trace "P196_MIDDLE_STAGE: middle_second_values:end"

private theorem eight_emission (c : Nat) (hc : c ≤ 1) :
    8 % 10 + (8 + c) % 10 = 16 + c := by
  dbg_trace "P196_MIDDLE_STAGE: eight_emission:start"
  omega
  dbg_trace "P196_MIDDLE_STAGE: eight_emission:end"

private theorem sixteen_or_seventeen (c : Nat) (hc : c ≤ 1) :
    16 + c = 16 ∨ 16 + c = 17 := by
  dbg_trace "P196_MIDDLE_STAGE: sixteen_or_seventeen:start"
  omega
  dbg_trace "P196_MIDDLE_STAGE: sixteen_or_seventeen:end"

private theorem middle_outer_quotient (q a : Nat)
    (hq : q = 16 ∨ q = 17) (ha : a ≤ 1) :
    q / 10 = 1 ∧ (q + a) / 10 = 1 := by
  dbg_trace "P196_MIDDLE_STAGE: middle_outer_quotient:start"
  omega
  dbg_trace "P196_MIDDLE_STAGE: middle_outer_quotient:end"

private theorem growth_middle_third (q b : Nat)
    (hq : q = 16 ∨ q = 17) (he : b + 10 = q + 8) :
    b = q - 2 ∧ b / 10 = 1 := by
  dbg_trace "P196_MIDDLE_STAGE: growth_middle_third:start"
  omega
  dbg_trace "P196_MIDDLE_STAGE: growth_middle_third:end"

private theorem fourteen_emission (a : Nat) (ha : a ≤ 1) :
    14 % 10 + (14 + a) % 10 = 8 + a := by
  dbg_trace "P196_MIDDLE_STAGE: fourteen_emission:start"
  omega
  dbg_trace "P196_MIDDLE_STAGE: fourteen_emission:end"

private theorem fifteen_emission (a : Nat) (ha : a ≤ 1) :
    15 % 10 + (15 + a) % 10 = 10 + a := by
  dbg_trace "P196_MIDDLE_STAGE: fifteen_emission:start"
  omega
  dbg_trace "P196_MIDDLE_STAGE: fifteen_emission:end"

private theorem ten_bit_quotient (a : Nat) (ha : a ≤ 1) :
    (10 + a) / 10 = 1 := by
  dbg_trace "P196_MIDDLE_STAGE: ten_bit_quotient:start"
  omega
  dbg_trace "P196_MIDDLE_STAGE: ten_bit_quotient:end"

private theorem sixteen_terminal_ports (a b c3 : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (hc3 : c3 = 8 + a)
    (hd3 : c3 % 10 + (c3 + b) % 10 ≤ 9) :
    a = 1 ∧ b = 1 := by
  dbg_trace "P196_MIDDLE_STAGE: sixteen_terminal_ports:start"
  omega
  dbg_trace "P196_MIDDLE_STAGE: sixteen_terminal_ports:end"

private theorem sixteen_next_fourth_lower (b4 a c4 b : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (hB : 1 = (b4 + a) / 10)
    (hC : c4 = (b4 + 1) % 10 + (b4 + a) % 10)
    (hhigh : 1 = (c4 + b) / 10) :
    14 ≤ b4 := by
  dbg_trace "P196_MIDDLE_STAGE: sixteen_next_fourth_lower:start"
  omega
  dbg_trace "P196_MIDDLE_STAGE: sixteen_next_fourth_lower:end"

private theorem sixteen_allowed_fifth (s a b4 : Nat)
    (hs : s ≤ 18) (ha : a ≤ 1) (hb4 : 14 ≤ b4)
    (he : b4 + 10 * ((s + 1) / 10 + 1) = 16 + s + 1 + (s + a) / 10) :
    s = 7 ∨ s = 8 ∨ 16 ≤ s := by
  dbg_trace "P196_MIDDLE_STAGE: sixteen_allowed_fifth:start"
  have _ := hs
  omega
  dbg_trace "P196_MIDDLE_STAGE: sixteen_allowed_fifth:end"

private def BadSeventeenFifth (s : Nat) : Prop :=
  s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 9 ∨ s = 13 ∨ s = 14

private theorem seventeen_forbidden_fifth
    (s a b c b4 c4 : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hs : BadSeventeenFifth s)
    (he : b4 + 10 * ((s + 1) / 10 + 1) = 17 + s + 1 + (s + a) / 10)
    (hC : c4 = (b4 + 1) % 10 + (b4 + b) % 10)
    (hD : (c4 + 1) % 10 + (c4 + c) % 10 ≤ 9) : False := by
  dbg_trace "P196_MIDDLE_STAGE: seventeen_forbidden_fifth:start"
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  dbg_trace "P196_MIDDLE_STAGE: seventeen_forbidden_fifth:after_six_case_split"
  all_goals rcases bit_cases a ha with rfl | rfl
  all_goals rcases bit_cases b hb with rfl | rfl
  all_goals rcases bit_cases c hc with rfl | rfl
  dbg_trace "P196_MIDDLE_STAGE: seventeen_forbidden_fifth:before_omega"
  all_goals omega
  dbg_trace "P196_MIDDLE_STAGE: seventeen_forbidden_fifth:end"

private def BadSixthTriple (q s p : Nat) : Prop :=
  (q = 16 ∧ s = 8 ∧ p = 18) ∨
  (q = 16 ∧ s = 18 ∧ p = 18) ∨
  (q = 16 ∧ s = 17 ∧ p = 9) ∨
  (q = 17 ∧ s = 6 ∧ p = 1) ∨
  (q = 17 ∧ s = 6 ∧ p = 2) ∨
  (q = 17 ∧ s = 8 ∧ p = 9) ∨
  (q = 17 ∧ s = 10 ∧ p = 1) ∨
  (q = 17 ∧ s = 10 ∧ p = 2) ∨
  (q = 17 ∧ s = 12 ∧ p = 9)

private theorem future_forbidden_sixth
    (q s p a b c b4 b5 c3 c4 c5 : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hbad : BadSixthTriple q s p)
    (hB4 : b4 + 10 * ((s + 1) / 10 + 1) =
      q + s + 1 + (s + (p + a) / 10) / 10)
    (hB5 : b5 + 10 * ((p + (s + 1) / 10) / 10 +
      (s + (p + a) / 10) / 10) =
      s + p + (s + 1) / 10 + (p + a) / 10)
    (hC3 : c3 = (q - 2) % 10 +
      (q - 2 + (b4 + (b5 + b) / 10) / 10) % 10)
    (hC4 : c4 = (b4 + 1) % 10 + (b4 + (b5 + b) / 10) % 10)
    (hC5 : c5 = (b5 + (b4 + 1) / 10) % 10 + (b5 + b) % 10)
    (hD5 : (c5 + (c4 + c3 / 10) / 10) % 10 + (c5 + c) % 10 ≤ 9) :
    False := by
  dbg_trace "P196_MIDDLE_STAGE: future_forbidden_sixth:start"
  rcases hbad with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  dbg_trace "P196_MIDDLE_STAGE: future_forbidden_sixth:after_nine_triple_split"
  all_goals rcases bit_cases a ha with rfl | rfl
  dbg_trace "P196_MIDDLE_STAGE: future_forbidden_sixth:after_first_bit_split"
  all_goals rcases bit_cases b hb with rfl | rfl
  dbg_trace "P196_MIDDLE_STAGE: future_forbidden_sixth:after_second_bit_split"
  all_goals rcases bit_cases c hc with rfl | rfl
  dbg_trace "P196_MIDDLE_STAGE: future_forbidden_sixth:before_omega"
  all_goals omega
  dbg_trace "P196_MIDDLE_STAGE: future_forbidden_sixth:end"

private def FutureWindow (q s p : Nat) : Prop :=
  (q = 16 → s = 7 ∨ s = 8 ∨ 16 ≤ s) ∧
  (q = 17 → ¬ BadSeventeenFifth s) ∧
  ¬ BadSixthTriple q s p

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

private def MiddleData (r z q s p a b c u v w y v5 v4 k : Nat) : Prop :=
  z ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧
  u ≤ 1 ∧ v ≤ 1 ∧ w ≤ 1 ∧ k ≤ 1 ∧
  k = v4 / 10 ∧ v4 + 18 = 4 * r + 2 * a + b ∧
  q = 16 + (v4 + c) / 10 ∧ s = v4 % 10 + (v4 + c) % 10 ∧
  a = (z + u) / 10 ∧ y = z % 10 + (z + u) % 10 ∧
  b = (y + v) / 10 ∧ v5 = (y + 1) % 10 + (y + v) % 10 ∧
  c = (v5 + w) / 10 ∧ p = (v5 + k) % 10 + (v5 + w) % 10

/-- Necessary joint sixth/future support; every coordinate belongs to the same row chain. -/
def MiddleFutureSupport (r z q s : Nat) : Prop :=
  (r = 5 ∧ q = 16 ∧
    ((s = 7 ∧ 7 ≤ z ∧ z ≤ 9) ∨
     (s = 8 ∧ 10 ≤ z ∧ z ≤ 11))) ∨
  (r = 6 ∧ q = 16 ∧
    ((s = 16 ∧ ((9 ≤ z ∧ z ≤ 12) ∨ z = 14)) ∨
     (s = 17 ∧ 12 ≤ z ∧ z ≤ 14) ∨
     (s = 18 ∧ (z = 9 ∨ (14 ≤ z ∧ z ≤ 16))))) ∨
  (r = 7 ∧ q = 17 ∧
    ((s = 1 ∧ 2 ≤ z ∧ z ≤ 4) ∨
     (s = 2 ∧ 4 ≤ z ∧ z ≤ 7) ∨
     (s = 3 ∧ 7 ≤ z ∧ z ≤ 9) ∨
     (s = 6 ∧ 15 ≤ z ∧ z ≤ 17) ∨
     (s = 7 ∧ 17 ≤ z ∧ z ≤ 18))) ∨
  (r = 8 ∧ q = 17 ∧
    ((s = 8 ∧ z ≤ 1) ∨
     (s = 10 ∧ 5 ≤ z ∧ z ≤ 7) ∨
     (s = 11 ∧ 7 ≤ z ∧ z ≤ 9) ∨
     (s = 12 ∧ 10 ≤ z ∧ z ≤ 11) ∨
     (s = 15 ∧ 17 ≤ z ∧ z ≤ 18)))

private theorem middle_support_scalar
    (r z q s p a b c u v w y v5 v4 k : Nat)
    (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hd : MiddleData r z q s p a b c u v w y v5 v4 k)
    (hf : FutureWindow q s p) : MiddleFutureSupport r z q s := by
  dbg_trace "P196_MIDDLE_STAGE: middle_support_scalar:start"
  rcases hd with ⟨hz, ha, hb, hc, hu, hv, hw, hk, hK, hV4, hQ, hS,
    hA, hY, hB, hV, hC, hP⟩
  dbg_trace "P196_MIDDLE_STAGE: middle_support_scalar:before_port_lemma"
  have hp := sixth_port_cases z a b c u v w y v5 k p
    hz ha hb hc hu hv hw hk hA hY hB hV hC hP
  dbg_trace "P196_MIDDLE_STAGE: middle_support_scalar:after_port_lemma"
  clear hA hY hB hV hC hP
  dbg_trace "P196_MIDDLE_STAGE: middle_support_scalar:before_coordinate_elimination"
  have hV4Exact : v4 = 4 * r + 2 * a + b - 18 := by
    clear hp hf hK hQ hS hz ha hb hc hu hv hw hk hr0 hr1
    omega
  subst v4
  subst k
  subst q
  subst s
  dbg_trace "P196_MIDDLE_STAGE: middle_support_scalar:after_coordinate_elimination"
  rcases hf with ⟨hf16, hf17, hbad⟩
  dbg_trace "P196_MIDDLE_STAGE: middle_support_scalar:before_four_case_split"
  rcases middle_cases r hr0 hr1 with rfl | rfl | rfl | rfl
  dbg_trace "P196_MIDDLE_STAGE: middle_support_scalar:after_four_case_split"
  all_goals rcases bit_cases a ha with rfl | rfl
  dbg_trace "P196_MIDDLE_STAGE: middle_support_scalar:after_first_bit_split"
  all_goals rcases bit_cases b hb with rfl | rfl
  dbg_trace "P196_MIDDLE_STAGE: middle_support_scalar:after_second_bit_split"
  all_goals rcases bit_cases c hc with rfl | rfl
  dbg_trace "P196_MIDDLE_STAGE: middle_support_scalar:before_unfold_PortCases"
  all_goals simp [PortCases] at hp
  dbg_trace "P196_MIDDLE_STAGE: middle_support_scalar:before_simplify_future16"
  all_goals simp at hf16
  dbg_trace "P196_MIDDLE_STAGE: middle_support_scalar:before_unfold_BadSeventeenFifth"
  all_goals simp [BadSeventeenFifth] at hf17
  dbg_trace "P196_MIDDLE_STAGE: middle_support_scalar:before_unfold_BadSixthTriple"
  all_goals simp [BadSixthTriple] at hbad
  dbg_trace "P196_MIDDLE_STAGE: middle_support_scalar:before_unfold_MiddleFutureSupport"
  all_goals simp [MiddleFutureSupport]
  dbg_trace "P196_MIDDLE_STAGE: middle_support_scalar:before_omega"
  all_goals omega
  dbg_trace "P196_MIDDLE_STAGE: middle_support_scalar:end"

private theorem quotient_eleven_bit (a : Nat) (ha : a ≤ 1) :
    (11 + a) / 10 = 1 := by
  dbg_trace "P196_MIDDLE_STAGE: quotient_eleven_bit:start"
  omega
  dbg_trace "P196_MIDDLE_STAGE: quotient_eleven_bit:end"

private theorem emission_eleven_bit (a : Nat) (ha : a ≤ 1) :
    (11 + 1) % 10 + (11 + a) % 10 = 3 + a := by
  dbg_trace "P196_MIDDLE_STAGE: emission_eleven_bit:start"
  omega
  dbg_trace "P196_MIDDLE_STAGE: emission_eleven_bit:end"

private theorem third_seven_zero_highs (h j : Nat)
    (hh : h ≤ 1) (hj : j ≤ 1)
    (he : 7 = (3 + h + 1) % 10 + (3 + h + j) % 10) :
    h = 0 ∧ j = 0 := by
  dbg_trace "P196_MIDDLE_STAGE: third_seven_zero_highs:start"
  omega
  dbg_trace "P196_MIDDLE_STAGE: third_seven_zero_highs:end"

private theorem eleven_fourth_low (a : Nat) (ha : a ≤ 1) :
    (3 + a + 1) / 10 = 0 := by
  dbg_trace "P196_MIDDLE_STAGE: eleven_fourth_low:start"
  omega
  dbg_trace "P196_MIDDLE_STAGE: eleven_fourth_low:end"

private theorem eleven_fourth_emission (a b : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) :
    (3 + a + 1) % 10 + (3 + a + b) % 10 = 7 + 2 * a + b := by
  dbg_trace "P196_MIDDLE_STAGE: eleven_fourth_emission:start"
  omega
  dbg_trace "P196_MIDDLE_STAGE: eleven_fourth_emission:end"

private theorem nine_plus_bit_div (r : Nat) (hr : r ≤ 1) :
    (9 + r) / 10 = r := by
  dbg_trace "P196_MIDDLE_STAGE: nine_plus_bit_div:start"
  omega
  dbg_trace "P196_MIDDLE_STAGE: nine_plus_bit_div:end"

private theorem four_plus_bit_div (r : Nat) (hr : r ≤ 1) :
    (4 + r) / 10 = 0 := by
  dbg_trace "P196_MIDDLE_STAGE: four_plus_bit_div:start"
  omega
  dbg_trace "P196_MIDDLE_STAGE: four_plus_bit_div:end"

private theorem seven_plus_bit_div (r : Nat) (hr : r ≤ 1) :
    (7 + r) / 10 = 0 := by
  dbg_trace "P196_MIDDLE_STAGE: seven_plus_bit_div:start"
  omega
  dbg_trace "P196_MIDDLE_STAGE: seven_plus_bit_div:end"

private theorem four_emission_bit (r : Nat) (hr : r ≤ 1) :
    (4 + 0) % 10 + (4 + r) % 10 = 8 + r := by
  dbg_trace "P196_MIDDLE_STAGE: four_emission_bit:start"
  omega
  dbg_trace "P196_MIDDLE_STAGE: four_emission_bit:end"

private theorem nine_emission_bit (r y : Nat) (hr : r ≤ 1)
    (he : y = (9 + 0) % 10 + (9 + r) % 10) :
    y + 9 * r = 18 := by
  dbg_trace "P196_MIDDLE_STAGE: nine_emission_bit:start"
  omega
  dbg_trace "P196_MIDDLE_STAGE: nine_emission_bit:end"

private theorem small_249_high_scalar (r s c1 c2 d1 : Nat)
    (hr : r ≤ 1) (hs : s ≤ 1)
    (hc1 : c1 = 8 + r) (hc2 : c2 + 9 * r = 18)
    (hd1 : d1 = c1 % 10 + (c1 + (c2 + s) / 10) % 10)
    (hsmall : d1 ≤ 9) : r = 1 := by
  dbg_trace "P196_MIDDLE_STAGE: small_249_high_scalar:start"
  by_cases hr0 : r = 0
  · have hc1Eight : c1 = 8 := by omega
    have hc2Eighteen : c2 = 18 := by omega
    have hdSeventeen : d1 = 17 := by omega
    omega
  · omega
  dbg_trace "P196_MIDDLE_STAGE: small_249_high_scalar:end"

private theorem physical_249_reflected_high
    (B : Nat → Nat) (N : Nat) (hB : Admissible N B) (hN : 4 ≤ N)
    (hcB : carry B N = 0)
    (hcC : carry (nextColumns B N) N = 0)
    (hsmall : nextColumns (nextColumns B N) N 1 ≤ 9)
    (hBzero : B 0 = 2) (hBone : B 1 = 4) (hBtwo : B 2 = 9) :
    carry B (N - 3) = 1 := by
  dbg_trace "P196_MIDDLE_STAGE: physical_249_reflected_high:start"
  let C := nextColumns B N
  have hi1 : 1 < N := Nat.lt_of_lt_of_le (by decide : 1 < 4) hN
  have hi2 : 2 < N := Nat.lt_of_lt_of_le (by decide : 2 < 4) hN
  have hind1 : N - 1 - 1 = N - 2 := Nat.sub_sub N 1 1
  have hind2 : N - 1 - 2 = N - 3 := Nat.sub_sub N 1 2
  dbg_trace "P196_MIDDLE_STAGE: physical_249_reflected_high:before_admissibility"
  have hC : Admissible N C := by
    simpa only [nextWidth, hcB, if_true] using
      NormalizationBridge.admissible_next B N hB
  have hBlow1 : carry B 1 = 0 := by
    change (B 0 + 0) / 10 = 0
    rw [hBzero]
  have hBlow2 : carry B 2 = 0 := by
    change (B 1 + carry B 1) / 10 = 0
    rw [hBone, hBlow1]
  have hr := carry_bounded B N hB.2.2.1 (N - 3) (Nat.sub_le N 3)
  have hBtrans2 := (folded_carry_transition B N 2 hi2 hB.2.2.2.1).2
  rw [hind2, hBtwo] at hBtrans2
  have hBhigh2 : carry B (N - 2) = carry B (N - 3) :=
    hBtrans2.trans (nine_plus_bit_div _ hr)
  have hBtrans1 := (folded_carry_transition B N 1 hi1 hB.2.2.2.1).2
  rw [hind1, hBone, hBhigh2] at hBtrans1
  have hBhigh1 : carry B (N - 1) = 0 :=
    hBtrans1.trans (four_plus_bit_div _ hr)
  dbg_trace "P196_MIDDLE_STAGE: physical_249_reflected_high:before_next_prefix"
  have hCemit0 := folded_emission_no_overflow B N 0 hB.1 hB.2.2.2.1 hcB
  rw [Nat.sub_zero, hBzero, hBhigh1] at hCemit0
  have hCzero : C 0 = 4 := hCemit0
  have hClow1 : carry C 1 = 0 := by
    change (C 0 + 0) / 10 = 0
    rw [hCzero]
  have hCemit1 := folded_emission_no_overflow B N 1 hi1 hB.2.2.2.1 hcB
  rw [hind1, hBone, hBlow1, hBhigh2] at hCemit1
  have hCone : C 1 = 8 + carry B (N - 3) :=
    hCemit1.trans (four_emission_bit _ hr)
  have hCemit2 := folded_emission_no_overflow B N 2 hi2 hB.2.2.2.1 hcB
  rw [hind2, hBtwo, hBlow2] at hCemit2
  have hCtwo : C 2 + 9 * carry B (N - 3) = 18 :=
    nine_emission_bit _ _ hr hCemit2
  have hs := carry_bounded C N hC.2.2.1 (N - 3) (Nat.sub_le N 3)
  have hCtrans2 := (folded_carry_transition C N 2 hi2 hC.2.2.2.1).2
  rw [hind2] at hCtrans2
  have hDemit1 :=
    folded_emission_no_overflow C N 1 hi1 hC.2.2.2.1 hcC
  rw [hind1, hClow1, hCtrans2, Nat.add_zero] at hDemit1
  dbg_trace "P196_MIDDLE_STAGE: physical_249_reflected_high:before_scalar_finish"
  exact small_249_high_scalar
    (carry B (N - 3)) (carry C (N - 3)) (C 1) (C 2)
    (nextColumns C N 1) hr hs hCone hCtwo hDemit1 hsmall
  dbg_trace "P196_MIDDLE_STAGE: physical_249_reflected_high:end"

private theorem physical_middle_data
    (U : Nat → Nat) (L : Nat) (hU : Admissible L U) (hL : 6 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hQ : Q U L 0 = 11)
    (hUone : U 1 = 7) (hUtwo : U 2 = 15) (hUthree : U 3 = 11)
    (hQtwo : Q U L 2 = 7) (hr0 : 5 ≤ U 4) (hr1 : U 4 ≤ 8) :
    carry U 5 = 0 ∧ carry (T U L) 5 = 1 ∧
    T U L 3 = 3 ∧ R U L 3 = 8 ∧
    (Q U L 3 = 16 ∨ Q U L 3 = 17) ∧
    MiddleData (U 4) (U 5) (Q U L 3) (Q U L 4) (Q U L 5)
      (carry U (L - 5)) (carry (T U L) (L - 5)) (carry (R U L) (L - 5))
      (carry U (L - 6)) (carry (T U L) (L - 6)) (carry (R U L) (L - 6))
      (T U L 5) (R U L 5) (R U L 4) (carry (R U L) 5) := by
  dbg_trace "P196_MIDDLE_STAGE: physical_middle_data:start"
  have hLfive : 5 ≤ L := Nat.le_trans (by decide : 5 ≤ 6) hL
  have hLthree : 3 ≤ L := Nat.le_trans (show 3 ≤ 5 from by decide) hLfive
  have hi1 : 1 < L := Nat.lt_of_lt_of_le (show 1 < 5 from by decide) hLfive
  have hi2 : 2 < L := Nat.lt_of_lt_of_le (show 2 < 5 from by decide) hLfive
  have hi3 : 3 < L := Nat.lt_of_lt_of_le (show 3 < 5 from by decide) hLfive
  have hi4 : 4 < L := Nat.lt_of_lt_of_le (show 4 < 5 from by decide) hLfive
  have hind1 : L - 1 - 1 = L - 2 := Nat.sub_sub L 1 1
  have hind2 : L - 1 - 2 = L - 3 := Nat.sub_sub L 1 2
  have hind3 : L - 1 - 3 = L - 4 := Nat.sub_sub L 1 3
  have hind4 : L - 1 - 4 = L - 5 := Nat.sub_sub L 1 4
  dbg_trace "P196_MIDDLE_STAGE: physical_middle_data:before_admissibility"
  have hT : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T U L) L hT
  obtain ⟨_, _, _, hUlow1, hTlow1, hRlow1, _, _, _⟩ :=
    outer_chain U L hU hLthree hcU hcT hcR hQ
  dbg_trace "P196_MIDDLE_STAGE: physical_middle_data:before_first_carry_block"
  have hUlow2 : carry U 2 = 0 := by
    change (U 1 + carry U 1) / 10 = 0
    rw [hUone, hUlow1]
  have hUlow3 : carry U 3 = 1 := by
    change (U 2 + carry U 2) / 10 = 1
    rw [hUtwo, hUlow2]
  have hUlow4 : carry U 4 = 1 := by
    change (U 3 + carry U 3) / 10 = 1
    rw [hUthree, hUlow3]
  have hUhigh4b := carry_bounded U L hU.2.2.1 (L - 4) (Nat.sub_le L 4)
  have hUtrans3 := (folded_carry_transition U L 3 hi3 hU.2.2.2.1).2
  rw [hind3, hUthree] at hUtrans3
  have hUhigh3 : carry U (L - 3) = 1 :=
    hUtrans3.trans (quotient_eleven_bit _ hUhigh4b)
  have hUtrans2 := (folded_carry_transition U L 2 hi2 hU.2.2.2.1).2
  rw [hind2, hUtwo, hUhigh3] at hUtrans2
  have hUhigh2 : carry U (L - 2) = 1 := hUtrans2
  have hTemit1 := folded_emission_no_overflow U L 1 hi1 hU.2.2.2.1 hcU
  rw [hind1, hUone, hUlow1, hUhigh2] at hTemit1
  have hTone : T U L 1 = 15 := hTemit1
  have hTemit2 := folded_emission_no_overflow U L 2 hi2 hU.2.2.2.1 hcU
  rw [hind2, hUtwo, hUlow2, hUhigh3] at hTemit2
  have hTtwo : T U L 2 = 11 := hTemit2
  have hTlow2 : carry (T U L) 2 = 1 := by
    change (T U L 1 + carry (T U L) 1) / 10 = 1
    rw [hTone, hTlow1]
  have hTlow3 : carry (T U L) 3 = 1 := by
    change (T U L 2 + carry (T U L) 2) / 10 = 1
    rw [hTtwo, hTlow2]
  have hThigh3b :=
    carry_bounded (T U L) L hT.2.2.1 (L - 3) (Nat.sub_le L 3)
  have hRhigh3b :=
    carry_bounded (R U L) L hR.2.2.1 (L - 3) (Nat.sub_le L 3)
  have hTtrans2 := (folded_carry_transition (T U L) L 2 hi2 hT.2.2.2.1).2
  rw [hind2, hTtwo] at hTtrans2
  have hThigh2 : carry (T U L) (L - 2) = 1 :=
    hTtrans2.trans (quotient_eleven_bit _ hThigh3b)
  have hRemit1 :=
    folded_emission_no_overflow (T U L) L 1 hi1 hT.2.2.2.1 hcT
  rw [hind1, hTone, hTlow1, hThigh2] at hRemit1
  have hRone : R U L 1 = 11 := hRemit1
  have hRlow2 : carry (R U L) 2 = 1 := by
    change (R U L 1 + carry (R U L) 1) / 10 = 1
    rw [hRone, hRlow1]
  have hRemit2 :=
    folded_emission_no_overflow (T U L) L 2 hi2 hT.2.2.2.1 hcT
  rw [hind2, hTtwo, hTlow2] at hRemit2
  have hRtwo : R U L 2 = 3 + carry (T U L) (L - 3) :=
    hRemit2.trans (emission_eleven_bit _ hThigh3b)
  dbg_trace "P196_MIDDLE_STAGE: physical_middle_data:before_third_column_projection"
  have hQemit2 :=
    folded_emission_no_overflow (R U L) L 2 hi2 hR.2.2.2.1 hcR
  change Q U L 2 = _ at hQemit2
  rw [hind2, hRlow2, hRtwo, hQtwo] at hQemit2
  obtain ⟨hThigh3, _hRhigh3⟩ :=
    third_seven_zero_highs _ _ hThigh3b hRhigh3b hQemit2
  have hThigh4b :=
    carry_bounded (T U L) L hT.2.2.1 (L - 4) (Nat.sub_le L 4)
  have hTemit3 := folded_emission_no_overflow U L 3 hi3 hU.2.2.2.1 hcU
  rw [hind3, hUthree, hUlow3] at hTemit3
  have hTthree : T U L 3 = 3 + carry U (L - 4) :=
    hTemit3.trans (emission_eleven_bit _ hUhigh4b)
  have hTlow4 : carry (T U L) 4 = 0 := by
    change (T U L 3 + carry (T U L) 3) / 10 = 0
    rw [hTthree, hTlow3]
    exact eleven_fourth_low _ hUhigh4b
  have hRemit3 :=
    folded_emission_no_overflow (T U L) L 3 hi3 hT.2.2.2.1 hcT
  rw [hind3, hTthree, hTlow3] at hRemit3
  have hRthree : R U L 3 =
      7 + 2 * carry U (L - 4) + carry (T U L) (L - 4) :=
    hRemit3.trans (eleven_fourth_emission _ _ hUhigh4b hThigh4b)

  dbg_trace "P196_MIDDLE_STAGE: physical_middle_data:before_fifth_boundaries"
  have hi5 : 5 < L := Nat.lt_of_lt_of_le (by decide : 5 < 6) hL
  have hind5 : L - 1 - 5 = L - 6 := Nat.sub_sub L 1 5
  have ha := carry_bounded U L hU.2.2.1 (L - 5) (Nat.sub_le L 5)
  have hb := carry_bounded (T U L) L hT.2.2.1 (L - 5) (Nat.sub_le L 5)
  have hc := carry_bounded (R U L) L hR.2.2.1 (L - 5) (Nat.sub_le L 5)
  have hUtrans4 := (folded_carry_transition U L 4 hi4 hU.2.2.2.1).2
  rw [hind4] at hUtrans4
  have hTemit4 := folded_emission_no_overflow U L 4 hi4 hU.2.2.2.1 hcU
  rw [hind4, hUlow4] at hTemit4
  have hFirst := middle_first_values (U 4) (carry U (L - 5)) hr0 hr1 ha
  have hA0 : carry U (L - 4) = 0 := hUtrans4.trans hFirst.1
  have hTfour : T U L 4 = 2 * U 4 + 1 + carry U (L - 5) :=
    hTemit4.trans hFirst.2.1
  have hUlow5 : carry U 5 = 0 := by
    change (U 4 + carry U 4) / 10 = 0
    rw [hUlow4]
    exact hFirst.2.2
  have hTtrans4 := (folded_carry_transition (T U L) L 4 hi4 hT.2.2.2.1).2
  rw [hind4] at hTtrans4
  have hSecond := middle_second_values (U 4) (carry U (L - 5))
    (carry (T U L) (L - 5)) (T U L 4) hr0 hr1 ha hb hTfour
  have hB1 : carry (T U L) (L - 4) = 1 := hTtrans4.trans hSecond.1
  have hTlow5 : carry (T U L) 5 = 1 := by
    change (T U L 4 + carry (T U L) 4) / 10 = 1
    rw [hTlow4, Nat.add_zero]
    exact hSecond.2.1
  have hRemit4 := folded_emission_no_overflow (T U L) L 4 hi4 hT.2.2.2.1 hcT
  change R U L 4 = _ at hRemit4
  rw [hind4, hTlow4, Nat.add_zero] at hRemit4
  have hRfour : R U L 4 + 18 =
      4 * U 4 + 2 * carry U (L - 5) + carry (T U L) (L - 5) :=
    (congrArg (fun n : Nat => n + 18) hRemit4).trans hSecond.2.2
  have hTthree3 : T U L 3 = 3 := by
    simpa only [hA0, Nat.add_zero] using hTthree
  have hRthree8 : R U L 3 = 8 := by
    simpa only [hA0, hB1, Nat.mul_zero, Nat.add_zero] using hRthree
  have hRtwo3 : R U L 2 = 3 := by
    simpa only [hThigh3, Nat.add_zero] using hRtwo
  have hRlow3 : carry (R U L) 3 = 0 := by
    change (R U L 2 + carry (R U L) 2) / 10 = 0
    rw [hRtwo3, hRlow2]
  have hRlow4 : carry (R U L) 4 = 0 := by
    change (R U L 3 + carry (R U L) 3) / 10 = 0
    rw [hRthree8, hRlow3]
  have hRlow5 : carry (R U L) 5 = R U L 4 / 10 := by
    change (R U L 4 + carry (R U L) 4) / 10 = R U L 4 / 10
    rw [hRlow4, Nat.add_zero]
  have hRhigh4b := carry_bounded (R U L) L hR.2.2.1 (L - 4) (Nat.sub_le L 4)
  dbg_trace "P196_MIDDLE_STAGE: physical_middle_data:before_Q_fourth"
  have hQemit3 := folded_emission_no_overflow (R U L) L 3 hi3 hR.2.2.2.1 hcR
  change Q U L 3 = _ at hQemit3
  rw [hind3, hRthree8, hRlow3, Nat.add_zero] at hQemit3
  have hQthree : Q U L 3 = 16 + carry (R U L) (L - 4) :=
    hQemit3.trans (eight_emission _ hRhigh4b)
  have hQcases : Q U L 3 = 16 ∨ Q U L 3 = 17 := by
    rw [hQthree]
    exact sixteen_or_seventeen _ hRhigh4b
  have hRtrans4 := (folded_carry_transition (R U L) L 4 hi4 hR.2.2.2.1).2
  rw [hind4] at hRtrans4
  have hQemit4 := folded_emission_no_overflow (R U L) L 4 hi4 hR.2.2.2.1 hcR
  change Q U L 4 = _ at hQemit4
  rw [hind4, hRlow4, Nat.add_zero] at hQemit4
  dbg_trace "P196_MIDDLE_STAGE: physical_middle_data:before_sixth_boundaries"
  have hUtrans5 := (folded_carry_transition U L 5 hi5 hU.2.2.2.1).2
  rw [hind5] at hUtrans5
  have hTemit5 := folded_emission_no_overflow U L 5 hi5 hU.2.2.2.1 hcU
  change T U L 5 = _ at hTemit5
  rw [hind5, hUlow5, Nat.add_zero] at hTemit5
  have hTtrans5 := (folded_carry_transition (T U L) L 5 hi5 hT.2.2.2.1).2
  rw [hind5] at hTtrans5
  have hRemit5 := folded_emission_no_overflow (T U L) L 5 hi5 hT.2.2.2.1 hcT
  change R U L 5 = _ at hRemit5
  rw [hind5, hTlow5] at hRemit5
  have hRtrans5 := (folded_carry_transition (R U L) L 5 hi5 hR.2.2.2.1).2
  rw [hind5] at hRtrans5
  have hQemit5 := folded_emission_no_overflow (R U L) L 5 hi5 hR.2.2.2.1 hcR
  change Q U L 5 = _ at hQemit5
  rw [hind5] at hQemit5
  dbg_trace "P196_MIDDLE_STAGE: physical_middle_data:before_data_finish"
  refine ⟨hUlow5, hTlow5, hTthree3, hRthree8, hQcases, ?_⟩
  exact ⟨hU.2.2.1 5 hi5, ha, hb, hc,
    carry_bounded U L hU.2.2.1 (L - 6) (Nat.sub_le L 6),
    carry_bounded (T U L) L hT.2.2.1 (L - 6) (Nat.sub_le L 6),
    carry_bounded (R U L) L hR.2.2.1 (L - 6) (Nat.sub_le L 6),
    carry_bounded (R U L) L hR.2.2.1 5 (Nat.le_of_lt hi5),
    hRlow5, hRfour, by simpa only [hRtrans4] using hQthree,
    hQemit4, hUtrans5, hTemit5, hTtrans5, hRemit5, hRtrans5, hQemit5⟩
  dbg_trace "P196_MIDDLE_STAGE: physical_middle_data:end"

private theorem canonical_middle_future_window
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hL : 6 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (step (step (step (step n)))))
    (hq0 : columnSum d L 0 = 11) (hq1 : columnSum d L 1 = 2)
    (hq2 : columnSum d L 2 = 7)
    (hq3 : columnSum d L 3 = 16 ∨ columnSum d L 3 = 17) :
    FutureWindow (columnSum d L 3) (columnSum d L 4) (columnSum d L 5) := by
  dbg_trace "P196_MIDDLE_STAGE: canonical_middle_future_window:start"
  let q := columnSum d L
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change FutureWindow (q 3) (q 4) (q 5)
  change q 3 = 16 ∨ q 3 = 17 at hq3
  have hq : Admissible L q := NormalizationBridge.canonical_admissible n d L hcan
  have hcB : carry B (L + 1) = 0 := h0
  have hcC : carry C (L + 1) = 0 := h1
  dbg_trace "P196_MIDDLE_STAGE: canonical_middle_future_window:before_admissibility"
  have hB : Admissible (L + 1) B := by
    simpa only [nextWidth, show carry q L = 1 from hg, Nat.one_ne_zero, if_false] using
      NormalizationBridge.admissible_next q L hq
  have hC : Admissible (L + 1) C := by
    simpa only [nextWidth, hcB, if_true] using
      NormalizationBridge.admissible_next B (L + 1) hB
  have hBcan : Canonical (step n) (extended q L) (L + 1) :=
    canonical_next_overflow n d L hcan hg
  have hBrow : B = columnSum (extended q L) (L + 1) := by
    funext i
    simp only [B, nextColumns, show carry q L = 1 from hg, Nat.one_ne_zero, if_false]
  dbg_trace "P196_MIDDLE_STAGE: canonical_middle_future_window:before_terminal_palindrome_bound"
  have hsmall := canonical_three_nongrowth_small
    (step n) (extended q L) (L + 1) hBcan
    (by rw [← hBrow]; exact h0)
    (by rw [← hBrow]; exact h1)
    (by rw [← hBrow]; exact h2) hpal
  have hsmallB : ∀ i, i < L + 1 → nextColumns C (L + 1) i ≤ 9 := by
    simpa only [← hBrow] using hsmall
  dbg_trace "P196_MIDDLE_STAGE: canonical_middle_future_window:before_accepted_third_prefix"
  obtain ⟨_hthirdCases, hBzero, hBone, hBtwo⟩ :=
    OuterElevenForwardPrefix.canonical_1000_third n d L hcan
      (Nat.le_trans (by decide : 3 ≤ 6) hL) hg h0 h1 h2 hpal hq0 (Or.inl hq1)
  change B 0 = 2 at hBzero
  change B 1 = 4 at hBone
  change B 2 = 9 at hBtwo
  have hi1 : 1 < L := Nat.lt_of_lt_of_le (by decide : 1 < 6) hL
  have hi2 : 2 < L := Nat.lt_of_lt_of_le (by decide : 2 < 6) hL
  have hi3 : 3 < L := Nat.lt_of_lt_of_le (by decide : 3 < 6) hL
  have hi4 : 4 < L := Nat.lt_of_lt_of_le (by decide : 4 < 6) hL
  have hi5 : 5 < L := Nat.lt_of_lt_of_le (by decide : 5 < 6) hL
  have hi1N : 1 < L + 1 := Nat.lt_trans hi1 (Nat.lt_succ_self L)
  have hi2N : 2 < L + 1 := Nat.lt_trans hi2 (Nat.lt_succ_self L)
  have hi3N : 3 < L + 1 := Nat.lt_trans hi3 (Nat.lt_succ_self L)
  have hi4N : 4 < L + 1 := Nat.lt_trans hi4 (Nat.lt_succ_self L)
  have hi5N : 5 < L + 1 := Nat.lt_trans hi5 (Nat.lt_succ_self L)
  have hNfour : 4 ≤ L + 1 :=
    Nat.le_trans (Nat.le_trans (by decide : 4 ≤ 6) hL) (Nat.le_succ L)
  dbg_trace "P196_MIDDLE_STAGE: canonical_middle_future_window:before_reflected_prefix"
  have hBhigh3 := physical_249_reflected_high B (L + 1) hB hNfour
    hcB hcC (hsmallB 1 hi1N) hBzero hBone hBtwo
  have hBi1 : L + 1 - 1 - 1 = L + 1 - 2 := Nat.sub_sub (L + 1) 1 1
  have hBi2 : L + 1 - 1 - 2 = L + 1 - 3 := Nat.sub_sub (L + 1) 1 2
  have hBi3 : L + 1 - 1 - 3 = L + 1 - 4 := Nat.sub_sub (L + 1) 1 3
  have hBi4 : L + 1 - 1 - 4 = L + 1 - 5 := Nat.sub_sub (L + 1) 1 4
  have hBi5 : L + 1 - 1 - 5 = L + 1 - 6 := Nat.sub_sub (L + 1) 1 5
  have hBhigh2 := (folded_carry_transition B (L + 1) 2 hi2N hB.2.2.2.1).2
  rw [hBi2, hBtwo, hBhigh3] at hBhigh2
  have hBhigh1 := (folded_carry_transition B (L + 1) 1 hi1N hB.2.2.2.1).2
  rw [hBi1, hBone, hBhigh2] at hBhigh1
  have hBlow1 : carry B 1 = 0 := by
    change (B 0 + 0) / 10 = 0
    rw [hBzero]
  have hBlow2 : carry B 2 = 0 := by
    change (B 1 + carry B 1) / 10 = 0
    rw [hBone, hBlow1]
  have hBlow3 : carry B 3 = 0 := by
    change (B 2 + carry B 2) / 10 = 0
    rw [hBtwo, hBlow2]
  have hCemit0 := folded_emission_no_overflow B (L + 1) 0 hB.1 hB.2.2.2.1 hcB
  rw [Nat.sub_zero, hBzero, hBhigh1] at hCemit0
  have hCzero : C 0 = 4 := hCemit0
  have hCemit1 := folded_emission_no_overflow B (L + 1) 1 hi1N hB.2.2.2.1 hcB
  rw [hBi1, hBone, hBlow1, hBhigh2] at hCemit1
  have hCone : C 1 = 9 := hCemit1
  have hCemit2 := folded_emission_no_overflow B (L + 1) 2 hi2N hB.2.2.2.1 hcB
  rw [hBi2, hBtwo, hBlow2, hBhigh3] at hCemit2
  have hCtwo : C 2 = 9 := hCemit2
  have hClow1 : carry C 1 = 0 := by
    change (C 0 + 0) / 10 = 0
    rw [hCzero]
  have hClow2 : carry C 2 = 0 := by
    change (C 1 + carry C 1) / 10 = 0
    rw [hCone, hClow1]
  have hClow3 : carry C 3 = 0 := by
    change (C 2 + carry C 2) / 10 = 0
    rw [hCtwo, hClow2]

  dbg_trace "P196_MIDDLE_STAGE: canonical_middle_future_window:before_growth_equations"
  have hind2 : L - 1 - 2 = L - 3 := Nat.sub_sub L 1 2
  have hind3 : L - 1 - 3 = L - 4 := Nat.sub_sub L 1 3
  have hind4 : L - 1 - 4 = L - 5 := Nat.sub_sub L 1 4
  have hind5 : L - 1 - 5 = L - 6 := Nat.sub_sub L 1 5
  have hback := back_indices L hL
  have hlow1 : carry q 1 = 1 := by
    change (q 0 + 0) / 10 = 1
    rw [show q 0 = 11 from hq0]
  have hlow2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [show q 1 = 2 from hq1, hlow1]
  have hlow3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [show q 2 = 7 from hq2, hlow2]
  have hqhigh3b := carry_bounded q L hq.2.2.1 (L - 3) (Nat.sub_le L 3)
  have hqhigh4b := carry_bounded q L hq.2.2.1 (L - 4) (Nat.sub_le L 4)
  have hqhigh5b := carry_bounded q L hq.2.2.1 (L - 5) (Nat.sub_le L 5)
  have hqhigh6b := carry_bounded q L hq.2.2.1 (L - 6) (Nat.sub_le L 6)
  have hqtrans2 := (folded_carry_transition q L 2 hi2 hq.2.2.2.1).2
  rw [hind2, show q 2 = 7 from hq2] at hqtrans2
  have hhigh2 : carry q (L - 2) = 0 :=
    hqtrans2.trans (seven_plus_bit_div _ hqhigh3b)
  have hqtrans3 := (folded_carry_transition q L 3 hi3 hq.2.2.2.1).2
  rw [hind3] at hqtrans3
  have hqthird := middle_outer_quotient (q 3) (carry q (L - 4)) hq3 hqhigh4b
  have hhigh3 : carry q (L - 3) = 1 := hqtrans3.trans hqthird.2
  have hlow4 : carry q 4 = 1 := by
    change (q 3 + carry q 3) / 10 = 1
    rw [hlow3, Nat.add_zero]
    exact hqthird.1
  have hlow5 : carry q 5 = (q 4 + 1) / 10 := by
    change (q 4 + carry q 4) / 10 = (q 4 + 1) / 10
    rw [hlow4]
  have hlow6 : carry q 6 = (q 5 + carry q 5) / 10 := rfl
  have hqtrans4 := (folded_carry_transition q L 4 hi4 hq.2.2.2.1).2
  rw [hind4] at hqtrans4
  have hqtrans5 := (folded_carry_transition q L 5 hi5 hq.2.2.2.1).2
  rw [hind5] at hqtrans5
  have he3 := next_column_overflow_interior q L 3 (by decide) hi3 hq.2.2.2.1 hg
  rw [show 3 - 1 = 2 from rfl, hback.1, show q 2 = 7 from hq2,
    hlow3, hlow4, hhigh2, hhigh3] at he3
  have hB3linear : B 3 + 10 = q 3 + 8 := by
    simpa only [Nat.add_zero, Nat.add_assoc] using he3
  have hBthird := growth_middle_third (q 3) (B 3) hq3 hB3linear
  have hBthree : B 3 = q 3 - 2 := hBthird.1
  have hBlow4 : carry B 4 = 1 := by
    change (B 3 + carry B 3) / 10 = 1
    rw [hBlow3, Nat.add_zero]
    exact hBthird.2
  have hBlow5 : carry B 5 = (B 4 + 1) / 10 := by
    change (B 4 + carry B 4) / 10 = (B 4 + 1) / 10
    rw [hBlow4]
  have hClow4 : carry C 4 = C 3 / 10 := by
    change (C 3 + carry C 3) / 10 = C 3 / 10
    rw [hClow3, Nat.add_zero]
  have hClow5 : carry C 5 = (C 4 + C 3 / 10) / 10 := by
    change (C 4 + carry C 4) / 10 = (C 4 + C 3 / 10) / 10
    rw [hClow4]
  have he4 := next_column_overflow_interior q L 4 (by decide) hi4 hq.2.2.2.1 hg
  rw [show 4 - 1 = 3 from rfl, hback.2.1, hlow4, hhigh3] at he4
  have hB4 : B 4 + 10 * (carry q 5 + 1) =
      q 3 + q 4 + 1 + carry q (L - 4) := by
    simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using he4
  have he5 := next_column_overflow_interior q L 5 (by decide) hi5 hq.2.2.2.1 hg
  rw [show 5 - 1 = 4 from rfl, hback.2.2] at he5
  have hB5 : B 5 + 10 * (carry q 6 + carry q (L - 4)) =
      q 4 + q 5 + carry q 5 + carry q (L - 5) := by
    simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using he5
  dbg_trace "P196_MIDDLE_STAGE: canonical_middle_future_window:before_future_carry_equations"
  have hBtrans4 := (folded_carry_transition B (L + 1) 4 hi4N hB.2.2.2.1).2
  rw [hBi4] at hBtrans4
  have hBtrans5 := (folded_carry_transition B (L + 1) 5 hi5N hB.2.2.2.1).2
  rw [hBi5] at hBtrans5
  have hCtrans4 := (folded_carry_transition C (L + 1) 4 hi4N hC.2.2.2.1).2
  rw [hBi4] at hCtrans4
  have hBhigh4b := carry_bounded B (L + 1) hB.2.2.1 (L + 1 - 4) (Nat.sub_le (L + 1) 4)
  have hBhigh5b := carry_bounded B (L + 1) hB.2.2.1 (L + 1 - 5) (Nat.sub_le (L + 1) 5)
  have hBhigh6b := carry_bounded B (L + 1) hB.2.2.1 (L + 1 - 6) (Nat.sub_le (L + 1) 6)
  have hChigh4b := carry_bounded C (L + 1) hC.2.2.1 (L + 1 - 4) (Nat.sub_le (L + 1) 4)
  have hChigh5b := carry_bounded C (L + 1) hC.2.2.1 (L + 1 - 5) (Nat.sub_le (L + 1) 5)
  have hChigh6b := carry_bounded C (L + 1) hC.2.2.1 (L + 1 - 6) (Nat.sub_le (L + 1) 6)
  dbg_trace "P196_MIDDLE_STAGE: canonical_middle_future_window:before_future_emissions"
  have hCe3 := folded_emission_no_overflow B (L + 1) 3 hi3N hB.2.2.2.1 hcB
  change C 3 = _ at hCe3
  rw [hBi3, hBlow3, hBthree, Nat.add_zero] at hCe3
  have hCe4 := folded_emission_no_overflow B (L + 1) 4 hi4N hB.2.2.2.1 hcB
  change C 4 = _ at hCe4
  rw [hBi4, hBlow4] at hCe4
  have hCe5 := folded_emission_no_overflow B (L + 1) 5 hi5N hB.2.2.2.1 hcB
  change C 5 = _ at hCe5
  rw [hBi5, hBlow5] at hCe5
  have hDe3 := folded_emission_no_overflow C (L + 1) 3 hi3N hC.2.2.2.1 hcC
  rw [hBi3, hClow3, Nat.add_zero] at hDe3
  have hDe4 := folded_emission_no_overflow C (L + 1) 4 hi4N hC.2.2.2.1 hcC
  rw [hBi4, hClow4] at hDe4
  have hDe5 := folded_emission_no_overflow C (L + 1) 5 hi5N hC.2.2.2.1 hcC
  rw [hBi5, hClow5] at hDe5
  have hD3 := hsmallB 3 hi3N
  have hD4 := hsmallB 4 hi4N
  have hD5 := hsmallB 5 hi5N
  rw [hDe3] at hD3
  rw [hDe4] at hD4
  rw [hDe5] at hD5
  dbg_trace "P196_MIDDLE_STAGE: canonical_middle_future_window:before_three_scalar_obligations"
  refine ⟨?_, ?_, ?_⟩
  · intro h16
    dbg_trace "P196_MIDDLE_STAGE: canonical_middle_future_window:case16_start"
    have hC316 : C 3 = 8 + carry B (L + 1 - 4) := by
      rw [h16] at hCe3
      exact hCe3.trans (fourteen_emission _ hBhigh4b)
    obtain ⟨hBport, hCport⟩ := sixteen_terminal_ports
      (carry B (L + 1 - 4)) (carry C (L + 1 - 4)) (C 3)
      hBhigh4b hChigh4b hC316 hD3
    have hBportEq : 1 = (B 4 + carry B (L + 1 - 5)) / 10 := by
      simpa only [hBport] using hBtrans4
    have hCportEq : 1 = (C 4 + carry C (L + 1 - 5)) / 10 := by
      simpa only [hCport] using hCtrans4
    have hBfourLower := sixteen_next_fourth_lower
      (B 4) (carry B (L + 1 - 5)) (C 4) (carry C (L + 1 - 5))
      hBhigh5b hChigh5b hBportEq hCe4 hCportEq
    apply sixteen_allowed_fifth (q 4) (carry q (L - 5)) (B 4)
      (hq.2.2.1 4 hi4) hqhigh5b hBfourLower
    simpa only [h16, hlow5, hqtrans4] using hB4
  · intro h17 hbad
    dbg_trace "P196_MIDDLE_STAGE: canonical_middle_future_window:case17_start"
    have hC317 : C 3 = 10 + carry B (L + 1 - 4) := by
      rw [h17] at hCe3
      exact hCe3.trans (fifteen_emission _ hBhigh4b)
    have hC3quotient : C 3 / 10 = 1 :=
      (congrArg (fun k : Nat => k / 10) hC317).trans
        (ten_bit_quotient _ hBhigh4b)
    apply seventeen_forbidden_fifth (q 4) (carry q (L - 5))
      (carry B (L + 1 - 5)) (carry C (L + 1 - 5)) (B 4) (C 4)
      hqhigh5b hBhigh5b hChigh5b hbad
    · simpa only [h17, hlow5, hqtrans4] using hB4
    · exact hCe4
    · simpa only [hC3quotient] using hD4
  · intro hbad
    dbg_trace "P196_MIDDLE_STAGE: canonical_middle_future_window:sixth_forbidden_start"
    apply future_forbidden_sixth (q 3) (q 4) (q 5)
      (carry q (L - 6)) (carry B (L + 1 - 6)) (carry C (L + 1 - 6))
      (B 4) (B 5) (C 3) (C 4) (C 5)
      hqhigh6b hBhigh6b hChigh6b hbad
    · simpa only [hlow5, hqtrans4, hqtrans5] using hB4
    · simpa only [hlow6, hlow5, hqtrans4, hqtrans5] using hB5
    · simpa only [hBtrans4, hBtrans5] using hCe3
    · simpa only [hBtrans5] using hCe4
    · exact hCe5
    · exact hD5
  dbg_trace "P196_MIDDLE_STAGE: canonical_middle_future_window:end"

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  dbg_trace "P196_MIDDLE_STAGE: seven_index:start"
  omega
  dbg_trace "P196_MIDDLE_STAGE: seven_index:end"

theorem actual196_0001000_eleven_middle_sixth_support
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hQ : Q (columnSum d L) L 0 = 11)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hQone : Q (columnSum d L) L 1 = 2)
    (hUthree : columnSum d L 3 = 11)
    (hFifthLower : 5 ≤ columnSum d L 4)
    (hFifthUpper : columnSum d L 4 ≤ 8) :
    6 ≤ L ∧
    carry (columnSum d L) 5 = 0 ∧
    carry (T (columnSum d L) L) 5 = 1 ∧
    T (columnSum d L) L 3 = 3 ∧ R (columnSum d L) L 3 = 8 ∧
    MiddleFutureSupport (columnSum d L 4) (columnSum d L 5)
      (Q (columnSum d L) L 3) (Q (columnSum d L) L 4) := by
  dbg_trace "P196_MIDDLE_STAGE: actual196_0001000_eleven_middle_sixth_support:start"
  dbg_trace "P196_MIDDLE_STAGE: actual196_0001000_eleven_middle_sixth_support:before_accepted_residual"
  have hres := OuterElevenActual196Residual.actual196_0001000_residual
    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal
  have hprefix : 4 ≤ L ∧ columnSum d L 0 = 1 ∧
      columnSum d L 1 = 7 ∧ columnSum d L 2 = 15 := by
    rcases hres with hzero | htwo | hnine
    · exact False.elim ((by decide : (0 : Nat) ≠ 2) (hzero.1.symm.trans hQone))
    · obtain ⟨_, hLfour, hUzero, hUone, hUtwo, _⟩ := htwo
      exact ⟨hLfour, hUzero, hUone, hUtwo⟩
    · exact False.elim ((by decide : (9 : Nat) ≠ 2) (hnine.symm.trans hQone))
  obtain ⟨hLfour, hUzero, hUone, hUtwo⟩ := hprefix
  have _ := hLfour
  have hU : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
  have hLfive := DecimalPrefixObstruction.prefix_width_ge_five
    (columnSum d L) L 1 7 15 hU ⟨hL, hUzero, hUone, hUtwo⟩
      (by decide) (by decide)
  dbg_trace "P196_MIDDLE_STAGE: actual196_0001000_eleven_middle_sixth_support:before_actual_predecessor"
  obtain ⟨p, W, hp⟩ := canonical_exists
    (orbit 196 (t - 1)) (orbit_positive 196 (by decide) (t - 1))
  have htime : t - 1 + 1 = t := Nat.sub_add_cancel ht
  have horbit := LychrelCertificates.orbit_add 196 (t - 1) 1
  rw [htime] at horbit
  have hstep : step (orbit 196 (t - 1)) = orbit 196 t := by
    change orbit (orbit 196 (t - 1)) 1 = orbit 196 t
    exact horbit.symm
  have htarget : Canonical (step (orbit 196 (t - 1))) d L := by
    rw [hstep]
    exact hcan
  have hpal7 :
      Palindrome (step (step (step (step (step (step (step (orbit 196 t)))))))) := by
    simpa only [seven_index t, orbit] using hpal
  have hpal8 :
      Palindrome (step (step (step (step (step (step (step (step (orbit 196 (t - 1)))))))))) := by
    simpa only [hstep] using hpal7
  dbg_trace "P196_MIDDLE_STAGE: actual196_0001000_eleven_middle_sixth_support:before_accepted_two_to_seven"
  have hQtwo := OuterElevenResidualComposition.canonical_successor_two_forces_third_seven
    (orbit 196 (t - 1)) p d W L hp htarget hL hcU hcT hcR hQ
      hg h0 h1 h2 hpal8 hQone
  dbg_trace "P196_MIDDLE_STAGE: actual196_0001000_eleven_middle_sixth_support:before_active_width"
  have hLsix : 6 ≤ L := by
    rcases middle_width L hLfive with hwidth | hsix
    · have hsym := hU.2.2.2.1 0 hU.1
      have he : columnSum d L 4 = 1 := by
        have hs : columnSum d L 0 = columnSum d L 4 := by
          simpa only [hwidth] using hsym
        exact hs.symm.trans hUzero
      exact False.elim (fifth_not_one _ hFifthLower he)
    · exact hsix
  dbg_trace "P196_MIDDLE_STAGE: actual196_0001000_eleven_middle_sixth_support:before_physical_middle_data"
  obtain ⟨hUlow5, hTlow5, hTthree, hRthree, hQcases, hdata⟩ :=
    physical_middle_data (columnSum d L) L hU hLsix hcU hcT hcR hQ
      hUone hUtwo hUthree hQtwo hFifthLower hFifthUpper
  dbg_trace "P196_MIDDLE_STAGE: actual196_0001000_eleven_middle_sixth_support:before_canonical_transports"
  have hTrow : T (columnSum d L) L = columnSum (DecimalDigits.output (columnSum d L)) L := by
    funext i
    simp only [T, nextColumns, hcU, if_true]
  have hRrow : R (columnSum d L) L = columnSum (DecimalDigits.output (T (columnSum d L) L)) L := by
    funext i
    simp only [R, nextColumns, hcT, if_true]
  have hQrow : Q (columnSum d L) L = columnSum (DecimalDigits.output (R (columnSum d L) L)) L := by
    funext i
    simp only [Q, nextColumns, hcR, if_true]
  have hcanT : Canonical (step (orbit 196 t)) (DecimalDigits.output (columnSum d L)) L :=
    canonical_next_no_overflow (orbit 196 t) d L hcan hcU
  have hcanR : Canonical (step (step (orbit 196 t)))
      (DecimalDigits.output (T (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step (orbit 196 t))
      (DecimalDigits.output (columnSum d L)) L hcanT
      (by rw [← hTrow]; exact hcT)
    simpa only [← hTrow] using h
  have hcanQ : Canonical (step (step (step (orbit 196 t))))
      (DecimalDigits.output (R (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step (step (orbit 196 t)))
      (DecimalDigits.output (T (columnSum d L) L)) L hcanR
      (by rw [← hRrow]; exact hcR)
    simpa only [← hRrow] using h
  dbg_trace "P196_MIDDLE_STAGE: actual196_0001000_eleven_middle_sixth_support:before_future_window"
  have hfuture :
      FutureWindow (Q (columnSum d L) L 3)
        (Q (columnSum d L) L 4) (Q (columnSum d L) L 5) := by
    rw [hQrow]
    apply canonical_middle_future_window
      (step (step (step (orbit 196 t))))
      (DecimalDigits.output (R (columnSum d L) L)) L hcanQ hLsix
    · rw [← hQrow]
      exact hg
    · rw [← hQrow]
      exact h0
    · rw [← hQrow]
      exact h1
    · rw [← hQrow]
      exact h2
    · exact hpal7
    · rw [← hQrow]
      exact hQ
    · rw [← hQrow]
      exact hQone
    · rw [← hQrow]
      exact hQtwo
    · simpa only [← hQrow] using hQcases
  dbg_trace "P196_MIDDLE_STAGE: actual196_0001000_eleven_middle_sixth_support:before_final_scalar"
  refine ⟨hLsix, hUlow5, hTlow5, hTthree, hRthree, ?_⟩
  exact middle_support_scalar
    (columnSum d L 4) (columnSum d L 5)
    (Q (columnSum d L) L 3) (Q (columnSum d L) L 4) (Q (columnSum d L) L 5)
    (carry (columnSum d L) (L - 5))
    (carry (T (columnSum d L) L) (L - 5))
    (carry (R (columnSum d L) L) (L - 5))
    (carry (columnSum d L) (L - 6))
    (carry (T (columnSum d L) L) (L - 6))
    (carry (R (columnSum d L) L) (L - 6))
    (T (columnSum d L) L 5) (R (columnSum d L) L 5)
    (R (columnSum d L) L 4) (carry (R (columnSum d L) L) 5)
    hFifthLower hFifthUpper hdata hfuture
  dbg_trace "P196_MIDDLE_STAGE: actual196_0001000_eleven_middle_sixth_support:end"

#print axioms actual196_0001000_eleven_middle_sixth_support

end P196.Actual196NongrowthAdjacency.OuterElevenMiddleSixthSupport
