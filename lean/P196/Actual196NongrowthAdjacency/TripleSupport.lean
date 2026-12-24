import P196.Actual196NongrowthAdjacency.Basic
import P196.Drafts.Agent3TwoHistory.WordBridge
import P196.Actual196NongrowthAdjacency.Profiles


/-!
Exact support for three non-nine input coefficients in the original
two-layer product relation. The four quantified bits are the two outer
inlets at each temporal layer. Every internal carry is derived from them.
This is an exact finite-relation equivalence; it does not assert a
canonical decimal realization of an arbitrary supported coefficient word.
-/
namespace P196.Actual196NongrowthAdjacency.TripleBoundaryBits

open P196.Agent9.InverseFibers

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The first update at a non-nine input coefficient. -/
def firstValue (x a b : Nat) : Nat := 2 * (x % 10) + a + b

/-- The three final small-output guards after eliminating internal carries. -/
def Small (x y z a b u v : Nat) : Prop :=
  let X := firstValue x a (y / 10)
  let Y := firstValue y (x / 10) (z / 10)
  let Z := firstValue z (y / 10) b
  let l := (X + u) / 10
  let h := (Z + v) / 10
  (X + u) % 10 + (X + (Y + h) / 10) % 10 ≤ 9 ∧
  (Y + l) % 10 + (Y + h) % 10 ≤ 9 ∧
  (Z + (Y + l) / 10) % 10 + (Z + v) % 10 ≤ 9

instance (x y z a b u v : Nat) : Decidable (Small x y z a b u v) := by
  unfold Small
  infer_instance

/-- Exactly sixteen assignments of the four original outer carry bits. -/
def Support (x y z : Nat) : Prop :=
  ∃ a b u v : Fin 2, Small x y z a.val b.val u.val v.val

instance (x y z : Nat) : Decidable (Support x y z) := by
  letI (p : Fin 2 → Prop) [DecidablePred p] : Decidable (∃ i, p i) :=
    decidable_of_iff (p 0 ∨ p 1) (Fin.exists_fin_two (p := p)).symm
  unfold Support
  infer_instance

/-- The unchanged original three edges with simultaneous shared states. -/
def Coherent (x y z : Symbol) : Prop :=
  ∃ p q r s : ProductState,
    edgeB x p q = true ∧ edgeB y q r = true ∧ edgeB z r s = true

/-- Keep the four supplied outside carries while realizing the original
three edges. These equalities permit consumers to retain boundary labels. -/
def Realizes (x y z : Symbol) (a b u v : Fin 2) : Prop :=
  ∃ p q r s : ProductState,
    low (first p) = a.val ∧ high (first s) = b.val ∧
    low (second p) = u.val ∧ high (second s) = v.val ∧
    edgeB x p q = true ∧ edgeB y q r = true ∧ edgeB z r s = true

private theorem quotient_bit (x c : Nat) (hx : x < 19) (hc : c < 2) :
    (x + c) / 10 < 2 := by omega

private theorem base_bit (x : Nat) (hx : x < 19) : x / 10 < 2 := by omega

private theorem nonnine_increment (x c : Nat)
    (hx : x < 19) (hnine : x ≠ 9) (hc : c < 2) :
    (x + c) / 10 = x / 10 ∧ (x + c) % 10 = x % 10 + c := by
  constructor <;> omega

private theorem firstValue_bounded (x a b : Nat)
    (hx : x < 19) (hnine : x ≠ 9) (ha : a < 2) (hb : b < 2) :
    firstValue x a b < 19 := by
  unfold firstValue
  omega

private theorem output_nonnine (x : Nat) (p q : State)
    (hx : x < 19) (hnine : x ≠ 9) :
    output x p q = firstValue x (low p) (high q) := by
  unfold output firstValue
  rw [(nonnine_increment x (low p) hx hnine (low_bound p)).2,
    (nonnine_increment x (high q) hx hnine (high_bound q)).2]
  omega

/-- The exact scalar guards retain the four supplied outside carry bits. -/
theorem small_of_realizes (x y z : Symbol)
    (hx : x.val ≠ 9) (hy : y.val ≠ 9) (hz : z.val ≠ 9)
    (a b u v : Fin 2) (hpath : Realizes x y z a b u v) :
    Small x.val y.val z.val a.val b.val u.val v.val := by
  rcases hpath with ⟨p, q, r, s, ha, hb, hu, hv, hleft, hmiddle, hright⟩
  simp only [edgeB, decide_eq_true_eq] at hleft hmiddle hright
  let X := firstValue x.val a.val (y.val / 10)
  let Y := firstValue y.val (x.val / 10) (z.val / 10)
  let Z := firstValue z.val (y.val / 10) b.val
  let l := (X + u.val) / 10
  let h := (Z + v.val) / 10
  have qlow : low (first q) = x.val / 10 :=
    hleft.1.symm.trans
      (nonnine_increment x.val (low (first p)) x.isLt hx (low_bound (first p))).1
  have qhigh : high (first q) = y.val / 10 :=
    hmiddle.2.1.symm.trans
      (nonnine_increment y.val (high (first r)) y.isLt hy (high_bound (first r))).1
  have rlow : low (first r) = y.val / 10 :=
    hmiddle.1.symm.trans
      (nonnine_increment y.val (low (first q)) y.isLt hy (low_bound (first q))).1
  have rhigh : high (first r) = z.val / 10 :=
    hright.2.1.symm.trans
      (nonnine_increment z.val (high (first s)) z.isLt hz (high_bound (first s))).1
  have eX : output x.val (first p) (first q) = X := by
    rw [output_nonnine x.val (first p) (first q) x.isLt hx, qhigh, ha]
  have eY : output y.val (first q) (first r) = Y := by
    rw [output_nonnine y.val (first q) (first r) y.isLt hy, qlow, rhigh]
  have eZ : output z.val (first r) (first s) = Z := by
    rw [output_nonnine z.val (first r) (first s) z.isLt hz, rlow, hb]
  have second_qlow : low (second q) = l := by
    have he := hleft.2.2.1
    rw [eX, hu] at he
    exact he.symm
  have second_rhigh : high (second r) = h := by
    have he := hright.2.2.2.1
    rw [eZ, hv] at he
    exact he.symm
  have second_rlow : low (second r) = (Y + l) / 10 := by
    have he := hmiddle.2.2.1
    rw [eY, second_qlow] at he
    exact he.symm
  have second_qhigh : high (second q) = (Y + h) / 10 := by
    have he := hmiddle.2.2.2.1
    rw [eY, second_rhigh] at he
    exact he.symm
  change (X + u.val) % 10 + (X + (Y + h) / 10) % 10 ≤ 9 ∧
    (Y + l) % 10 + (Y + h) % 10 ≤ 9 ∧
    (Z + (Y + l) / 10) % 10 + (Z + v.val) % 10 ≤ 9
  have hfirstsmall := hleft.2.2.2.2
  have hmiddlesmall := hmiddle.2.2.2.2
  have hlastsmall := hright.2.2.2.2
  rw [eX] at hfirstsmall
  rw [eY] at hmiddlesmall
  rw [eZ] at hlastsmall
  simp only [output] at hfirstsmall hmiddlesmall hlastsmall
  rw [second_qhigh, hu] at hfirstsmall
  rw [second_qlow, second_rhigh] at hmiddlesmall
  rw [second_rlow, hv] at hlastsmall
  exact ⟨hfirstsmall, hmiddlesmall, hlastsmall⟩

/-- Reconstruct all eight original carry states while preserving the
four supplied outside carry bits exactly. -/
theorem realizes_of_small (x y z : Symbol)
    (hx : x.val ≠ 9) (hy : y.val ≠ 9) (hz : z.val ≠ 9)
    (a b u v : Fin 2)
    (hsmall : Small x.val y.val z.val a.val b.val u.val v.val) :
    Realizes x y z a b u v := by
  let X := firstValue x.val a.val (y.val / 10)
  let Y := firstValue y.val (x.val / 10) (z.val / 10)
  let Z := firstValue z.val (y.val / 10) b.val
  have bx : x.val / 10 < 2 := base_bit x.val x.isLt
  have by_ : y.val / 10 < 2 := base_bit y.val y.isLt
  have bz : z.val / 10 < 2 := base_bit z.val z.isLt
  have bX : X < 19 := firstValue_bounded x.val a.val (y.val / 10)
    x.isLt hx a.isLt by_
  have bY : Y < 19 := firstValue_bounded y.val (x.val / 10) (z.val / 10)
    y.isLt hy bx bz
  have bZ : Z < 19 := firstValue_bounded z.val (y.val / 10) b.val
    z.isLt hz by_ b.isLt
  let l := (X + u.val) / 10
  let h := (Z + v.val) / 10
  have bl : l < 2 := quotient_bit X u.val bX u.isLt
  have bh : h < 2 := quotient_bit Z v.val bZ v.isLt
  let m := (Y + l) / 10
  let n := (Y + h) / 10
  have bm : m < 2 := quotient_bit Y l bY bl
  have bn : n < 2 := quotient_bit Y h bY bh
  have bleft : (X + n) / 10 < 2 := quotient_bit X n bX bn
  have bright : (Z + m) / 10 < 2 := quotient_bit Z m bZ bm
  let A0 := mkState a.val (x.val / 10) a.isLt bx
  let A1 := mkState (x.val / 10) (y.val / 10) bx by_
  let A2 := mkState (y.val / 10) (z.val / 10) by_ bz
  let A3 := mkState (z.val / 10) b.val bz b.isLt
  let B0 := mkState u.val ((X + n) / 10) u.isLt bleft
  let B1 := mkState l n bl bn
  let B2 := mkState m h bm bh
  let B3 := mkState ((Z + m) / 10) v.val bright v.isLt
  have eX : output x.val A0 A1 = X := by
    rw [output_nonnine x.val A0 A1 x.isLt hx]
    simp only [A0, A1, low_mkState, high_mkState, X]
  have eY : output y.val A1 A2 = Y := by
    rw [output_nonnine y.val A1 A2 y.isLt hy]
    simp only [A1, A2, low_mkState, high_mkState, Y]
  have eZ : output z.val A2 A3 = Z := by
    rw [output_nonnine z.val A2 A3 z.isLt hz]
    simp only [A2, A3, low_mkState, high_mkState, Z]
  change (X + u.val) % 10 + (X + n) % 10 ≤ 9 ∧
    (Y + l) % 10 + (Y + h) % 10 ≤ 9 ∧
    (Z + m) % 10 + (Z + v.val) % 10 ≤ 9 at hsmall
  rcases hsmall with ⟨hXsmall, hYsmall, hZsmall⟩
  refine ⟨pack A0 B0, pack A1 B1, pack A2 B2, pack A3 B3,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [first_pack, A0, low_mkState]
  · simp only [first_pack, A3, high_mkState]
  · simp only [second_pack, B0, low_mkState]
  · simp only [second_pack, B3, high_mkState]
  · simp only [edgeB, first_pack, second_pack, eX, decide_eq_true_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [A0, A1, low_mkState]
      exact (nonnine_increment x.val a.val x.isLt hx a.isLt).1
    · simp only [A0, A1, high_mkState]
      exact (nonnine_increment x.val (y.val / 10) x.isLt hx by_).1
    · simp only [B0, B1, low_mkState, l]
    · simp only [B0, B1, high_mkState]
    · simpa only [output, B0, B1, low_mkState, high_mkState] using hXsmall
  · simp only [edgeB, first_pack, second_pack, eY, decide_eq_true_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [A1, A2, low_mkState]
      exact (nonnine_increment y.val (x.val / 10) y.isLt hy bx).1
    · simp only [A1, A2, high_mkState]
      exact (nonnine_increment y.val (z.val / 10) y.isLt hy bz).1
    · simp only [B1, B2, low_mkState, m]
    · simp only [B1, B2, high_mkState, n]
    · simpa only [output, B1, B2, low_mkState, high_mkState] using hYsmall
  · simp only [edgeB, first_pack, second_pack, eZ, decide_eq_true_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [A2, A3, low_mkState]
      exact (nonnine_increment z.val (y.val / 10) z.isLt hz by_).1
    · simp only [A2, A3, high_mkState]
      exact (nonnine_increment z.val b.val z.isLt hz b.isLt).1
    · simp only [B2, B3, low_mkState]
    · simp only [B2, B3, high_mkState, h]
    · simpa only [output, B2, B3, low_mkState, high_mkState] using hZsmall

/-- Exact equivalence with every outside carry label preserved. -/
theorem realizes_iff_small (x y z : Symbol)
    (hx : x.val ≠ 9) (hy : y.val ≠ 9) (hz : z.val ≠ 9)
    (a b u v : Fin 2) :
    Realizes x y z a b u v ↔ Small x.val y.val z.val a.val b.val u.val v.val :=
  ⟨small_of_realizes x y z hx hy hz a b u v,
    realizes_of_small x y z hx hy hz a b u v⟩

/-- Existential support reads its four outside bits from the SAME path. -/
theorem support_of_coherent (x y z : Symbol)
    (hx : x.val ≠ 9) (hy : y.val ≠ 9) (hz : z.val ≠ 9)
    (hpath : Coherent x y z) : Support x.val y.val z.val := by
  rcases hpath with ⟨p, q, r, s, hleft, hmiddle, hright⟩
  let a : Fin 2 := ⟨low (first p), low_bound (first p)⟩
  let b : Fin 2 := ⟨high (first s), high_bound (first s)⟩
  let u : Fin 2 := ⟨low (second p), low_bound (second p)⟩
  let v : Fin 2 := ⟨high (second s), high_bound (second s)⟩
  exact ⟨a, b, u, v, small_of_realizes x y z hx hy hz a b u v
    ⟨p, q, r, s, rfl, rfl, rfl, rfl, hleft, hmiddle, hright⟩⟩

/-- Forgetting only the supplied outside labels gives the earlier support API. -/
theorem coherent_of_support (x y z : Symbol)
    (hx : x.val ≠ 9) (hy : y.val ≠ 9) (hz : z.val ≠ 9)
    (hsupport : Support x.val y.val z.val) : Coherent x y z := by
  rcases hsupport with ⟨a, b, u, v, hsmall⟩
  rcases realizes_of_small x y z hx hy hz a b u v hsmall with
    ⟨p, q, r, s, _, _, _, _, hleft, hmiddle, hright⟩
  exact ⟨p, q, r, s, hleft, hmiddle, hright⟩

/-- Exact finite support, with all internal carries shared across the triple. -/
theorem coherent_iff_support (x y z : Symbol)
    (hx : x.val ≠ 9) (hy : y.val ≠ 9) (hz : z.val ≠ 9) :
    Coherent x y z ↔ Support x.val y.val z.val :=
  ⟨support_of_coherent x y z hx hy hz, coherent_of_support x y z hx hy hz⟩

end P196.Actual196NongrowthAdjacency.TripleBoundaryBits

/-!
A mixed-decade three-column obstruction in the original two-layer relation.
Small decimal residues on the two flanks force both second-layer inputs
of the middle column to zero. Opposite flank decades make its first output
nine when the middle label is four or fourteen.

The theorem uses three edges with the same shared product states. It does
not assert that separate pair witnesses extend to a complete physical word.
-/
namespace P196.Actual196NongrowthAdjacency

open P196.Agent9.InverseFibers

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem mixed_low_le_one (p : State) : low p ≤ 1 := by
  have hp := p.isLt
  unfold low
  omega

private theorem mixed_high_le_one (p : State) : high p ≤ 1 := by
  unfold high
  omega

private theorem mixed_remainder_stable (x c : Nat)
    (hx : x % 10 ≤ 3) (hc : c ≤ 1) :
    (x + c) % 10 = x % 10 + c := by
  have hc10 : c < 10 := by omega
  have hsum10 : x % 10 + c < 10 := by omega
  calc
    (x + c) % 10 = (x % 10 + c % 10) % 10 := Nat.add_mod x c 10
    _ = (x % 10 + c) % 10 := by rw [Nat.mod_eq_of_lt hc10]
    _ = x % 10 + c := Nat.mod_eq_of_lt hsum10

private theorem mixed_quotient_stable (x c : Nat)
    (hx : x % 10 ≤ 3) (hc : c ≤ 1) :
    (x + c) / 10 = x / 10 := by
  have hr := mixed_remainder_stable x c hx hc
  have hxdiv := Nat.mod_add_div x 10
  have hsumdiv := Nat.mod_add_div (x + c) 10
  omega

private theorem mixed_remainder_sum_small (x a b : Nat)
    (hx : x % 10 ≤ 3) (ha : a ≤ 1) (hb : b ≤ 1) :
    (x + a) % 10 + (x + b) % 10 < 9 := by
  rw [mixed_remainder_stable x a hx ha, mixed_remainder_stable x b hx hb]
  omega

private theorem mixed_output_small (x : Nat) (hx : x % 10 ≤ 3)
    (p q : State) : output x p q < 9 := by
  exact mixed_remainder_sum_small x (low p) (high q) hx
    (mixed_low_le_one p) (mixed_high_le_one q)

private theorem mixed_small_quotient_zero (x c : Nat)
    (hx : x < 9) (hc : c ≤ 1) : (x + c) / 10 = 0 := by
  omega

private theorem mixed_middle_remainder_sum (y a b : Nat)
    (hy : y = 4 ∨ y = 14) (hab : a + b = 1) :
    (y + a) % 10 + (y + b) % 10 = 9 := by
  rcases hy with rfl | rfl <;> omega

/-- Narrow flank residues in opposite decades exclude a middle four or
fourteen. All three edges retain the original shared product states. -/
theorem mixed_small_flanks_four_or_fourteen_impossible
    (x y z : Symbol) (p q r s : ProductState)
    (hx : x.val % 10 ≤ 3) (hz : z.val % 10 ≤ 3)
    (hdecades : x.val / 10 + z.val / 10 = 1)
    (hy : y.val = 4 ∨ y.val = 14)
    (hleft : edgeB x p q = true)
    (hmiddle : edgeB y q r = true)
    (hright : edgeB z r s = true) : False := by
  simp only [edgeB, decide_eq_true_eq] at hleft hmiddle hright
  have hlow : low (first q) = x.val / 10 :=
    hleft.1.symm.trans
      (mixed_quotient_stable _ _ hx (mixed_low_le_one (first p)))
  have hhigh : high (first r) = z.val / 10 :=
    hright.2.1.symm.trans
      (mixed_quotient_stable _ _ hz (mixed_high_le_one (first s)))
  have hfirst : output y.val (first q) (first r) = 9 := by
    apply mixed_middle_remainder_sum y.val _ _ hy
    rw [hlow, hhigh]
    exact hdecades
  have hleftout : output x.val (first p) (first q) < 9 :=
    mixed_output_small x.val hx (first p) (first q)
  have hrightout : output z.val (first r) (first s) < 9 :=
    mixed_output_small z.val hz (first r) (first s)
  have hsecondLow : low (second q) = 0 :=
    hleft.2.2.1.symm.trans
      (mixed_small_quotient_zero _ _ hleftout (mixed_low_le_one (second p)))
  have hsecondHigh : high (second r) = 0 :=
    hright.2.2.2.1.symm.trans
      (mixed_small_quotient_zero _ _ hrightout (mixed_high_le_one (second s)))
  have hsmall := hmiddle.2.2.2.2
  rw [hfirst] at hsmall
  have hbad : 18 ≤ 9 := by
    simpa only [output, hsecondLow, hsecondHigh] using hsmall
  exact (by decide : ¬ ((18 : Nat) ≤ 9)) hbad

/-- Both original adjacent-label tests pass for this mixed-decade example. -/
theorem zero_four_ten_pairwise_compatible :
    Compatible 0 4 ∧ Compatible 4 10 := by decide

/-- This is the exact separate witness for the second adjacent pair.
The accepted zero_four_pair_witness supplies the first pair independently. -/
theorem four_ten_pair_witness :
    edgeB 4 8 9 = true ∧ edgeB 10 9 2 = true := by decide

/-- Separate pair witnesses cannot be combined into a shared 0,4,10 path. -/
theorem zero_four_ten_no_shared_path (p q r s : ProductState) :
    ¬ (edgeB 0 p q = true ∧ edgeB 4 q r = true ∧ edgeB 10 r s = true) := by
  rintro ⟨hleft, hmiddle, hright⟩
  exact mixed_small_flanks_four_or_fourteen_impossible 0 4 10 p q r s
    (by decide) (by decide) (by decide) (Or.inl rfl) hleft hmiddle hright

end P196.Actual196NongrowthAdjacency

/-!
Three-column finite support and mixed-flank obstructions transported through
the same actual full-word carry scans. The ordinary adapters retain all
three original terminal carries, the full width, and both width parities.
No arbitrary-word sufficiency, first-hit premise, or new orbit invariant
is asserted.
-/
namespace P196.Actual196NongrowthAdjacency

open DecimalDigits FoldedDecimal Lychrel196
open P196.Agent9.InverseFibers

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- A non-nine triple in the same two actual profiles has one simultaneous
four-boundary-bit witness. The four product states are the actual states
at positions i, i+1, i+2, and i+3. -/
theorem two_nongrowth_profile_triple_support
    (q : Nat → Nat) (L : Nat)
    (hq : ∀ j, j < L → q j ≤ 18)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc0 : carry q L = 0)
    (hc1 : carry (nextColumns q L) L = 0)
    (hsmall : ∀ j, j < L → nextColumns (nextColumns q L) L j ≤ 9)
    (i : Nat) (hi : i + 2 < L)
    (hx : q i ≠ 9) (hy : q (i + 1) ≠ 9) (hz : q (i + 2) ≠ 9) :
    TripleBoundaryBits.Support (q i) (q (i + 1)) (q (i + 2)) := by
  exact TripleBoundaryBits.support_of_coherent
    ⟨q i, by have h := hq i (by omega); omega⟩
    ⟨q (i + 1), by have h := hq (i + 1) (by omega); omega⟩
    ⟨q (i + 2), by have h := hq (i + 2) hi; omega⟩
    hx hy hz
    ⟨profileState q L hq hc0 i (by omega),
      profileState q L hq hc0 (i + 1) (by omega),
      profileState q L hq hc0 (i + 2) (by omega),
      profileState q L hq hc0 (i + 3) (by omega),
      profile_edgeB q L hq hs hc0 hc1 i (by omega) (hsmall i (by omega)),
      profile_edgeB q L hq hs hc0 hc1 (i + 1) (by omega)
        (hsmall (i + 1) (by omega)),
      profile_edgeB q L hq hs hc0 hc1 (i + 2) hi (hsmall (i + 2) hi)⟩

/-- Any canonical three-nongrowth palindrome history obeys the exact
finite triple-support condition in its earliest coefficient row. -/
theorem canonical_three_nongrowth_triple_support
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hpal : Palindrome (step (step (step n))))
    (i : Nat) (hi : i + 2 < L)
    (hx : columnSum d L i ≠ 9)
    (hy : columnSum d L (i + 1) ≠ 9)
    (hz : columnSum d L (i + 2) ≠ 9) :
    TripleBoundaryBits.Support (columnSum d L i)
      (columnSum d L (i + 1)) (columnSum d L (i + 2)) := by
  exact two_nongrowth_profile_triple_support (columnSum d L) L
    (columnSum_bounded d L hcan.2.1) (columnSum_symmetric d L)
    hc0 hc1 (canonical_three_nongrowth_small n d L hcan hc0 hc1 hc2 hpal)
    i hi hx hy hz

/-- The actual196 consumer preserves the original orbit and all three
zero terminal carries of the same supplied canonical history. -/
theorem actual196_three_nongrowth_triple_support
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hpal : Palindrome (orbit 196 (t + 3)))
    (i : Nat) (hi : i + 2 < L)
    (hx : columnSum d L i ≠ 9)
    (hy : columnSum d L (i + 1) ≠ 9)
    (hz : columnSum d L (i + 2) ≠ 9) :
    TripleBoundaryBits.Support (columnSum d L i)
      (columnSum d L (i + 1)) (columnSum d L (i + 2)) := by
  apply canonical_three_nongrowth_triple_support (orbit 196 t) d L hcan
    hc0 hc1 hc2 ?_ i hi hx hy hz
  simpa only [show t + 3 = ((t + 1) + 1) + 1 by omega, orbit] using hpal

/-- Narrow flank residues in opposite decades exclude the middle four
or fourteen in the SAME actual two-update profile. -/
theorem two_nongrowth_profile_mixed_small_flanks
    (q : Nat → Nat) (L : Nat)
    (hq : ∀ j, j < L → q j ≤ 18)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc0 : carry q L = 0)
    (hc1 : carry (nextColumns q L) L = 0)
    (hsmall : ∀ j, j < L → nextColumns (nextColumns q L) L j ≤ 9)
    (i : Nat) (hi : i + 2 < L)
    (hx : q i % 10 ≤ 3) (hz : q (i + 2) % 10 ≤ 3)
    (hdecades : q i / 10 + q (i + 2) / 10 = 1) :
    ¬ (q (i + 1) = 4 ∨ q (i + 1) = 14) := by
  intro hy
  exact mixed_small_flanks_four_or_fourteen_impossible
    ⟨q i, by have h := hq i (by omega); omega⟩
    ⟨q (i + 1), by have h := hq (i + 1) (by omega); omega⟩
    ⟨q (i + 2), by have h := hq (i + 2) hi; omega⟩
    (profileState q L hq hc0 i (by omega))
    (profileState q L hq hc0 (i + 1) (by omega))
    (profileState q L hq hc0 (i + 2) (by omega))
    (profileState q L hq hc0 (i + 3) (by omega))
    hx hz hdecades hy
    (profile_edgeB q L hq hs hc0 hc1 i (by omega) (hsmall i (by omega)))
    (profile_edgeB q L hq hs hc0 hc1 (i + 1) (by omega)
      (hsmall (i + 1) (by omega)))
    (profile_edgeB q L hq hs hc0 hc1 (i + 2) hi (hsmall (i + 2) hi))

/-- The mixed-flank law is necessary for a canonical third-output
palindrome under the three original nongrowth premises. -/
theorem canonical_three_nongrowth_mixed_small_flanks
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hpal : Palindrome (step (step (step n))))
    (i : Nat) (hi : i + 2 < L)
    (hx : columnSum d L i % 10 ≤ 3)
    (hz : columnSum d L (i + 2) % 10 ≤ 3)
    (hdecades : columnSum d L i / 10 + columnSum d L (i + 2) / 10 = 1) :
    ¬ (columnSum d L (i + 1) = 4 ∨ columnSum d L (i + 1) = 14) := by
  exact two_nongrowth_profile_mixed_small_flanks (columnSum d L) L
    (columnSum_bounded d L hcan.2.1) (columnSum_symmetric d L)
    hc0 hc1 (canonical_three_nongrowth_small n d L hcan hc0 hc1 hc2 hpal)
    i hi hx hz hdecades

/-- Actual196 specialization of the same full-column mixed-flank law. -/
theorem actual196_three_nongrowth_mixed_small_flanks
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hpal : Palindrome (orbit 196 (t + 3)))
    (i : Nat) (hi : i + 2 < L)
    (hx : columnSum d L i % 10 ≤ 3)
    (hz : columnSum d L (i + 2) % 10 ≤ 3)
    (hdecades : columnSum d L i / 10 + columnSum d L (i + 2) / 10 = 1) :
    ¬ (columnSum d L (i + 1) = 4 ∨ columnSum d L (i + 1) = 14) := by
  apply canonical_three_nongrowth_mixed_small_flanks (orbit 196 t) d L hcan
    hc0 hc1 hc2 ?_ i hi hx hz hdecades
  simpa only [show t + 3 = ((t + 1) + 1) + 1 by omega, orbit] using hpal

/-- The forbidden mixed-flank substring excludes the third canonical
palindrome target when all three actual additions preserve width. -/
theorem canonical_three_nongrowth_mixed_small_flank_obstruction
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (i : Nat) (hi : i + 2 < L)
    (hx : columnSum d L i % 10 ≤ 3)
    (hz : columnSum d L (i + 2) % 10 ≤ 3)
    (hdecades : columnSum d L i / 10 + columnSum d L (i + 2) / 10 = 1)
    (hy : columnSum d L (i + 1) = 4 ∨ columnSum d L (i + 1) = 14) :
    ¬ Palindrome (step (step (step n))) := by
  intro hpal
  exact canonical_three_nongrowth_mixed_small_flanks n d L hcan hc0 hc1 hc2
    hpal i hi hx hz hdecades hy

theorem actual196_three_nongrowth_mixed_small_flank_obstruction
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (i : Nat) (hi : i + 2 < L)
    (hx : columnSum d L i % 10 ≤ 3)
    (hz : columnSum d L (i + 2) % 10 ≤ 3)
    (hdecades : columnSum d L i / 10 + columnSum d L (i + 2) / 10 = 1)
    (hy : columnSum d L (i + 1) = 4 ∨ columnSum d L (i + 1) = 14) :
    ¬ Palindrome (orbit 196 (t + 3)) := by
  intro hpal
  exact actual196_three_nongrowth_mixed_small_flanks t d L hcan hc0 hc1 hc2
    hpal i hi hx hz hdecades hy

end P196.Actual196NongrowthAdjacency
