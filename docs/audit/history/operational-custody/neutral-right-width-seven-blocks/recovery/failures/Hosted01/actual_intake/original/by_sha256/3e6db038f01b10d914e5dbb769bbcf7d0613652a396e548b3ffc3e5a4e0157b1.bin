import P196.LatticeBand.Cert
import P196.Drafts.D20261015Agent2ComplementarySearchAlternatingCharge.AlternatingCharge

/-! Support for the concrete R6/V3 cycle filters.  The modular law is
classical and already underlies AlternatingCharge; this file only connects it
to the existing exact lattice checker.  No existence theorem is asserted. -/
namespace RootedAllPhaseMod11

open Agent120.Neutral Agent2Exterior LatticeBand

theorem value_alternating_mod11 (P : List Nat) :
    (val 10 P : Int) % 11 = alternatingSum P % 11 := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
      simp only [val_cons, Int.natCast_add, Int.natCast_mul, alternatingSum]
      omega

theorem step_preserves_zero (n : Nat) (hn : (n : Int) % 11 = 0) :
    (step 10 n : Int) % 11 = 0 := by
  have hd : alternatingSum (digits 10 n) % 11 = 0 := by
    rw [← value_alternating_mod11, val_digits 10 (by decide)]
    exact hn
  have hr : (val 10 (digits 10 n).reverse : Int) % 11 = 0 := by
    rw [value_alternating_mod11, alternatingSum_reverse]
    rcases paritySign_cases (digits 10 n).length with hs | hs <;>
      simp only [hs, Int.neg_mul, Int.one_mul, Int.neg_neg] <;> omega
  unfold step revNat
  rw [Int.natCast_add]
  omega

theorem checked_edge_preserves_zero (E : LEdge)
    (hE : ledgeOK 10 E = true) (l : Nat)
    (hl : 2 * E.W.length ≤ l) (hr : l % E.W.length = E.ρ)
    (hz : alternatingSum (tm E.B E.W l) % 11 = 0) :
    alternatingSum (tm E.B2 E.W2 (l + lgam 10 E)) % 11 = 0 := by
  have hn : (val 10 (tm E.B E.W l) : Int) % 11 = 0 := by
    rw [value_alternating_mod11]
    exact hz
  have hs := step_preserves_zero _ hn
  rw [(ledge_step hE l hl hr).2.1, value_alternating_mod11] at hs
  exact hs

theorem checked_gamma (E : LEdge) (hE : ledgeOK 10 E = true)
    (g : Nat) (hg : g = 0 ∨ g = 1)
    (hother : gen (Yb 10 E.W (lcs 10 E))
      (E.W.length - E.ρ - (1 - g)) ≠ E.W2) : lgam 10 E = g := by
  obtain ⟨hyp, _, _, hG, _, _⟩ := ledgeOK_sound hE
  have hb : lgam 10 E ≤ 1 := hyp.gm_le E.ρ
  change gen (Yb 10 E.W (lcs 10 E))
    (E.W.length - E.ρ - lgam 10 E) = E.W2 at hG
  by_cases hn : lgam 10 E = g
  · exact hn
  · have he : lgam 10 E = 1 - g := by rcases hg with rfl | rfl <;> omega
    rw [he] at hG
    exact False.elim (hother hG)

theorem template_even_zero (B W : List Nat) (l : Nat)
    (hB : B.length = 64) (hW : W ≠ [])
    (he : paritySign l = 1) (hc : alternatingSum (band W l) = 0) :
    alternatingSum (tm B W l) % 11 = 0 := by
  rw [tm, alternatingSum_append, alternatingSum_append,
    alternatingSum_reverse, hB, length_band W hW, he, hc]
  have h64 : paritySign 64 = 1 := by decide
  rw [h64]
  simp only [Int.one_mul, Int.zero_add, Int.neg_mul, Int.one_mul]
  omega

theorem template_odd_residue (B W : List Nat) (l r : Nat)
    (hB : B.length = 64) (hW : W ≠ [])
    (ho : paritySign l = -1) (hr : r < 11)
    (hc : (2 * (r : Int) + alternatingSum (band W l)) % 11 = 0)
    (hz : alternatingSum (tm B W l) % 11 = 0) :
    alternatingSum B % 11 = r := by
  rw [tm, alternatingSum_append, alternatingSum_append,
    alternatingSum_reverse, hB, length_band W hW, ho] at hz
  have h64 : paritySign 64 = 1 := by decide
  rw [h64] at hz
  simp only [Int.one_mul, Int.neg_one_mul, Int.neg_neg] at hz
  omega

structure Target where
  period : Nat
  bands : List (List Nat)
  rhos : List Nat
  deriving Repr

def next (T : Target) (i : Nat) : Nat := (i + 1) % T.period
def bw (T : Target) (i : Nat) : List Nat := T.bands[i]!
def rho (T : Target) (i : Nat) : Nat := T.rhos[i]!
def clock (i : Nat) : Nat := if i % 2 = 0 then 1 else 0

def edge (T : Target) (B : Nat → List Nat) (i : Nat) : LEdge :=
  ⟨B i, bw T i, rho T i, B (next T i), bw T (next T i)⟩

structure ChargeCase where
  start : Nat
  target : Nat
  length : Nat
  residue : Nat
  deriving Repr

/-- All entries are finite literal facts. No unknown head appears here. -/
def CaseValid (T : Target) (c : ChargeCase) : Prop :=
  let i := c.start
  let j := next T i
  let k := next T j
  let l := c.length
  let l1 := l + clock i
  let l2 := l1 + clock j
  i < T.period ∧ j < T.period ∧ k = c.target ∧ c.target < T.period ∧
  2 * (bw T i).length ≤ l ∧ l % (bw T i).length = rho T i ∧
  2 * (bw T j).length ≤ l1 ∧ l1 % (bw T j).length = rho T j ∧
  paritySign l = 1 ∧ alternatingSum (band (bw T i) l) = 0 ∧
  paritySign l2 = -1 ∧ bw T k ≠ [] ∧ c.residue < 11 ∧
  (2 * (c.residue : Int) + alternatingSum (band (bw T k) l2)) % 11 = 0 ∧
  gen (Yb 10 (bw T i) (norm 10 (bw T i) 0).2)
    ((bw T i).length - rho T i - (1 - clock i)) ≠ bw T j ∧
  gen (Yb 10 (bw T j) (norm 10 (bw T j) 0).2)
    ((bw T j).length - rho T j - (1 - clock j)) ≠ bw T k

instance (T : Target) (c : ChargeCase) : Decidable (CaseValid T c) := by
  unfold CaseValid
  infer_instance

theorem case_filter (T : Target) (c : ChargeCase) (hv : CaseValid T c)
    (B : Nat → List Nat)
    (hB : ∀ i, i < T.period → (B i).length = 64)
    (hE : ∀ i, i < T.period → ledgeOK 10 (edge T B i) = true) :
    alternatingSum (B c.target) % 11 = c.residue := by
  dsimp only [CaseValid] at hv
  obtain ⟨hi, hj, hk, ht, hli, hri, hlj, hrj, he, hc, ho, hw, hr, hcharge,
    hotheri, hotherj⟩ := hv
  have ei := hE c.start hi
  have ej := hE (next T c.start) hj
  have gi : lgam 10 (edge T B c.start) = clock c.start := by
    apply checked_gamma _ ei
    · unfold clock; split <;> simp
    · exact hotheri
  have gj : lgam 10 (edge T B (next T c.start)) = clock (next T c.start) := by
    apply checked_gamma _ ej
    · unfold clock; split <;> simp
    · exact hotherj
  have hwi : bw T c.start ≠ [] := (ledgeOK_sound ei).1.wne
  have hz0 := template_even_zero (B c.start) (bw T c.start) c.length
    (hB c.start hi) hwi he hc
  have hz1 := checked_edge_preserves_zero _ ei c.length hli hri hz0
  rw [gi] at hz1
  have hz2 := checked_edge_preserves_zero _ ej (c.length + clock c.start) hlj hrj hz1
  rw [gj] at hz2
  change alternatingSum (tm (B (next T (next T c.start)))
    (bw T (next T (next T c.start)))
    (c.length + clock c.start + clock (next T c.start))) % 11 = 0 at hz2
  have hh := template_odd_residue (B (next T (next T c.start)))
    (bw T (next T (next T c.start)))
    (c.length + clock c.start + clock (next T c.start)) c.residue
    (by rw [hk]; exact hB c.target ht) hw ho hr hcharge hz2
  rwa [hk] at hh

#print axioms case_filter

end RootedAllPhaseMod11
