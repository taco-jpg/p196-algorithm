import P196.Direct196History100.Criterion
import P196.Agent124ForwardInvariant.A124W3Final
import P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore

/-!
SOURCE_ONLY_UNCOMPILED. Necessary three-column compatibility at the
head13 boundary, with both physical predecessor modes retained.
The context retains both whole incoming maps, all admissibility/width
premises, the complete SourceGuard and the actual100 carry clock.
The projection uses four shared actual cuts; it does not choose ports.

The 635 correlated rows below are copied from the previously published
case record a50564c84cde67beafbface6106c0a79ca86bfa7. No enumeration or
forward/inverse classifier is generated here. Finite closed propositions
refer to the original Agent124.FwdW3.fset and its original lookup.
The accepted closure and initialization are reused, not reproved.

Partial rows are not whole-word realizations or actual orbit occurrences.
Neither head3 nor head15 is excluded. The original seven-input first-hit
frontier remains unchanged. Its final attachment is a separate open
integration obligation, explicitly mapped in ORIGINAL_SEVEN_INPUT_MAP.json.
No heartbeat, recursion, resource, checker, or axiom policy is changed.
-/
namespace Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

set_option autoImplicit false
set_option Elab.async false

def SameGuardContext (H P : Nat) (h p g : Nat → Nat) (growing : Bool) : Prop :=
  3 ≤ H ∧ Admissible H h ∧ Admissible P p ∧ Admissible P g ∧
  P = H + (if growing then 1 else 0) ∧
  carry h H = (if growing then 1 else 0) ∧
  h 0 = (if growing then 15 else 3) ∧
  (growing = false → carry h (H - 1) = 0) ∧
  (∀ i, i < P → nextColumns h H i = p i) ∧
  carry p P = 0 ∧ p 0 = 6 ∧ carry p (P - 1) = 1 ∧
  (∀ i, i < P → nextColumns p P i = g i) ∧
  carry g P = 1 ∧ g 0 = 13 ∧
  carry (nextColumns g P) (P + 1) = 0 ∧
  carry (nextColumns (nextColumns g P) (P + 1)) (P + 1) = 0 ∧
  Direct196History100.SourceGuard g P

def PrefixRelation (growing : Bool) (x y u v w z : Nat) : Prop :=
  x ≤ 18 ∧ y ≤ 18 ∧ u ≤ 1 ∧ v ≤ 1 ∧ w ≤ 1 ∧ z ≤ 1 ∧
  let a := [(if growing then 15 else 3), x, y]
  let p := forwardPrefix a u
  let g := forwardPrefix p v
  let r := forwardPrefix g w
  (highDigits a u).1 = (if growing then 1 else 0) ∧
  (growing = false → (x + (y + u) / 10) / 10 = 0) ∧
  p.getD 0 0 = 6 ∧ (highDigits p v).1 = 0 ∧
  (p.getD 1 0 + (p.getD 2 0 + v) / 10) / 10 = 1 ∧
  g.getD 0 0 = 13 ∧ (highDigits g w).1 = 1 ∧
  (highDigits r z).1 = 0 ∧
  Direct196Nongrowth.LowGuard (r.getD 0 0) 0
    ((r.getD 1 0 + (r.getD 2 0 + z) / 10) / 10) ∧
  Direct196Nongrowth.LowGuard (r.getD 1 0) (r.getD 0 0 / 10)
    ((r.getD 2 0 + z) / 10) ∧
  Direct196Nongrowth.LowGuard (r.getD 2 0)
    ((r.getD 1 0 + r.getD 0 0 / 10) / 10) z

def SameGuardProjection (H P : Nat) (h p g : Nat → Nat) (growing : Bool)
    (u v w z : Nat) : Prop :=
  SameGuardContext H P h p g growing ∧
  u = carry h (H - 3) ∧ v = carry p (P - 3) ∧
  w = carry g (P - 3) ∧ z = carry (nextColumns g P) (P - 2) ∧
  PrefixRelation growing (h 1) (h 2) u v w z

private theorem prefix_three_step (L : Nat) (q r : Nat → Nat)
    (ha : Admissible L q) (h3 : 3 ≤ L)
    (hmap : ∀ i, i < 3 → nextColumns q L i = r i) :
    forwardPrefix [q 0, q 1, q 2] (carry q (L - 3)) =
      [r 0, r 1, r 2] := by
  have h := actual_forwardPrefix q L 3 ha h3
  change forwardPrefix [q 0, q 1, q 2] (carry q (L - 3)) =
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2] at h
  rw [hmap 0 (by decide), hmap 1 (by decide), hmap 2 (by decide)] at h
  exact h

private theorem high_three (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (h3 : 3 ≤ L) :
    (highDigits [q 0, q 1, q 2] (carry q (L - 3))).1 = carry q L := by
  have h := highDigits_segment q L 0 3 ha.2.2.2.1 (by omega)
  have hp := congrArg (fun v : Nat × List Nat => v.1) h
  simpa only [Nat.zero_add, Nat.sub_zero, segment] using hp

private theorem back_two (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (h3 : 3 ≤ L) :
    carry q (L - 2) = (q 2 + carry q (L - 3)) / 10 := by
  have h := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  have hi : L - 1 - 2 = L - 3 := by omega
  simpa only [hi] using h

private theorem back_one (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (h3 : 3 ≤ L) :
    carry q (L - 1) = (q 1 + (q 2 + carry q (L - 3)) / 10) / 10 := by
  have h := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have hi : L - 1 - 1 = L - 2 := by omega
  rw [hi, back_two L q ha h3] at h
  exact h

private instance prefixRelationDecidable (growing : Bool) (x y u v w z : Nat) :
    Decidable (PrefixRelation growing x y u v w z) := by
  unfold PrefixRelation Direct196Nongrowth.LowGuard
  infer_instance

theorem same_guard_projection
    (H P : Nat) (h p g : Nat → Nat) (growing : Bool)
    (hctx : SameGuardContext H P h p g growing) :
    SameGuardProjection H P h p g growing
      (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2)) := by
  have hc := hctx
  rcases hc with
    ⟨hH3, hah, hap, hag, hwidth, hhout, hh0, hhback, hhp,
      hpout, hp0, hpback, hpg, hgout, hg0, hrout, _hsout, hguard⟩
  have hP3 : 3 ≤ P := by omega
  let r := nextColumns g P
  have har : Admissible (P + 1) r := by
    have h := NormalizationBridge.admissible_next g P hag
    simpa only [nextWidth, hgout, Nat.one_ne_zero, if_false] using h
  have hhprefix := prefix_three_step H h p hah hH3
    (fun i hi => hhp i (by omega))
  rw [hh0] at hhprefix
  have hpprefix := prefix_three_step P p g hap hP3
    (fun i hi => hpg i (by omega))
  have hgprefix := prefix_three_step P g r hag hP3 (fun _ _ => rfl)
  have hhhigh := high_three H h hah hH3
  rw [hh0, hhout] at hhhigh
  have hphigh := high_three P p hap hP3
  rw [hpout] at hphigh
  have hghigh := high_three P g hag hP3
  rw [hgout] at hghigh
  have hcut : P + 1 - 3 = P - 2 := by omega
  have hrhigh := high_three (P + 1) r har (by omega)
  rw [hcut] at hrhigh
  have hrout' : carry r (P + 1) = 0 := hrout
  rw [hrout'] at hrhigh
  have hhback' :
      growing = false →
      (h 1 + (h 2 + carry h (H - 3)) / 10) / 10 = 0 := by
    intro hm
    rw [← back_one H h hah hH3]
    exact hhback hm
  have hpback' :
      (p 1 + (p 2 + carry p (P - 3)) / 10) / 10 = 1 := by
    rw [← back_one P p hap hP3]
    exact hpback
  have hrback1 := back_one (P + 1) r har (by omega)
  have hrback2 := back_two (P + 1) r har (by omega)
  have hi1 : P + 1 - 1 = P := by omega
  have hi2 : P + 1 - 2 = P - 1 := by omega
  rw [hi1, hcut] at hrback1
  rw [hi2, hcut] at hrback2
  have hg0guard := hguard 0 (by omega)
  have hg1guard := hguard 1 (by omega)
  have hg2guard := hguard 2 (by omega)
  rw [Direct196History100.sourceCoefficient_eq_next g P 0 hag.1
    (by omega) hag.2.2.2.1 hgout] at hg0guard
  rw [Direct196History100.sourceCoefficient_eq_next g P 1 hag.1
    (by omega) hag.2.2.2.1 hgout] at hg1guard
  rw [Direct196History100.sourceCoefficient_eq_next g P 2 hag.1
    (by omega) hag.2.2.2.1 hgout] at hg2guard
  change Direct196Nongrowth.LowGuard (r 0) (carry r 0) (carry r (P - 0)) at hg0guard
  change Direct196Nongrowth.LowGuard (r 1) (carry r 1) (carry r (P - 1)) at hg1guard
  change Direct196Nongrowth.LowGuard (r 2) (carry r 2) (carry r (P - 2)) at hg2guard
  have hlow0 : carry r 0 = 0 := rfl
  have hlow1 : carry r 1 = r 0 / 10 := by simp only [carry, Nat.add_zero]
  have hlow2 : carry r 2 = (r 1 + r 0 / 10) / 10 := by
    simp only [carry, Nat.add_zero]
  rw [Nat.sub_zero, hlow0, hrback1] at hg0guard
  rw [hlow1, hrback2] at hg1guard
  rw [hlow2] at hg2guard
  have hrel : PrefixRelation growing (h 1) (h 2)
      (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry r (P - 2)) := by
    refine ⟨hah.2.2.1 1 (by omega), hah.2.2.1 2 (by omega),
      carry_bounded h H hah.2.2.1 _ (by omega),
      carry_bounded p P hap.2.2.1 _ (by omega),
      carry_bounded g P hag.2.2.1 _ (by omega),
      carry_bounded r (P + 1) har.2.2.1 _ (by omega), ?_⟩
    dsimp only
    simp only [hhprefix, hpprefix, hgprefix]
    exact ⟨hhhigh, hhback', hp0, hphigh, hpback', hg0, hghigh,
      hrhigh, hg0guard, hg1guard, hg2guard⟩
  exact ⟨hctx, rfl, rfl, rfl, rfl, hrel⟩

theorem incoming_digits_projection
    (a b c H P : Nat) (d e f : Nat → Nat)
    (hd : Canonical a d H) (he : Canonical b e P) (hf : Canonical c f P)
    (hHP : SameIncomingDigits d e H P)
    (hPG : SameIncomingDigits e f P P)
    (hH3 : 3 ≤ H)
    (hmodes :
      (H = P ∧ carry (columnSum d H) H = 0 ∧
        columnSum d H 0 = 3 ∧ carry (columnSum d H) (H - 1) = 0 ∧
        e 0 = 3 ∧ e (P - 1) = 3) ∨
      (P = H + 1 ∧ carry (columnSum d H) H = 1 ∧
        columnSum d H 0 = 15 ∧ e 0 = 5 ∧ e (P - 1) = 1))
    (hpout : carry (columnSum e P) P = 0)
    (hp0 : columnSum e P 0 = 6)
    (hpback : carry (columnSum e P) (P - 1) = 1)
    (hgout : carry (columnSum f P) P = 1)
    (hg0 : columnSum f P 0 = 13)
    (hrout : carry (nextColumns (columnSum f P) P) (P + 1) = 0)
    (hsout : carry (nextColumns (nextColumns (columnSum f P) P) (P + 1))
      (P + 1) = 0)
    (hguard : Direct196History100.SourceGuard (columnSum f P) P) :
    SameIncomingDigits d e H P ∧ SameIncomingDigits e f P P ∧
      ∃ growing : Bool,
        SameGuardProjection H P (columnSum d H) (columnSum e P) (columnSum f P)
          growing (carry (columnSum d H) (H - 3))
          (carry (columnSum e P) (P - 3)) (carry (columnSum f P) (P - 3))
          (carry (nextColumns (columnSum f P) P) (P - 2)) := by
  have had := NormalizationBridge.canonical_admissible a d H hd
  have hae := NormalizationBridge.canonical_admissible b e P he
  have haf := NormalizationBridge.canonical_admissible c f P hf
  refine ⟨hHP, hPG, ?_⟩
  rcases hmodes with hm | hm
  · rcases hm with ⟨hwidth, hout, hhead, hback, _he0, _hetop⟩
    have hctx : SameGuardContext H P
        (columnSum d H) (columnSum e P) (columnSum f P) false := by
      refine ⟨hH3, had, hae, haf, ?_, hout, hhead, ?_, hHP.columns,
        hpout, hp0, hpback, hPG.columns, hgout, hg0, hrout, hsout, hguard⟩
      · change P = H + 0
        omega
      · intro _
        exact hback
    exact ⟨false, same_guard_projection H P
      (columnSum d H) (columnSum e P) (columnSum f P) false hctx⟩
  · rcases hm with ⟨hwidth, hout, hhead, _he0, _hetop⟩
    have hctx : SameGuardContext H P
        (columnSum d H) (columnSum e P) (columnSum f P) true := by
      refine ⟨hH3, had, hae, haf, hwidth, hout, hhead, ?_, hHP.columns,
        hpout, hp0, hpback, hPG.columns, hgout, hg0, hrout, hsout, hguard⟩
      intro hfalse
      cases hfalse
    exact ⟨true, same_guard_projection H P
      (columnSum d H) (columnSum e P) (columnSum f P) true hctx⟩

/-- Literal copy of the previously sealed 635 surviving correlated tuples.
Each row is [y,u,v,w,z], with mode and x fixed by the branch.
These are partial scalar traces, not complete physical words. -/
def survivingRows (growing : Bool) (x : Nat) : List (List Nat) :=
  match growing, x with
  | false, 4 => [
      [9, 1, 1, 0, 1], [9, 1, 1, 1, 0], [9, 1, 1, 1, 1]]
  | false, 5 => [
      [2, 0, 0, 0, 1], [2, 0, 0, 1, 0], [2, 0, 0, 1, 1], [2, 0, 1, 0, 0],
      [2, 0, 1, 0, 1], [2, 0, 1, 1, 0], [2, 0, 1, 1, 1], [2, 1, 0, 0, 0],
      [2, 1, 0, 0, 1], [2, 1, 0, 1, 0], [2, 1, 0, 1, 1], [2, 1, 1, 0, 0],
      [2, 1, 1, 0, 1], [2, 1, 1, 1, 0], [2, 1, 1, 1, 1], [3, 0, 0, 0, 0],
      [3, 0, 0, 0, 1], [3, 0, 0, 1, 0], [3, 0, 0, 1, 1], [4, 0, 1, 0, 1],
      [4, 0, 1, 1, 1], [4, 1, 0, 0, 1], [4, 1, 0, 1, 0], [4, 1, 0, 1, 1]]
  | false, 6 => [
      [5, 1, 1, 0, 1], [5, 1, 1, 1, 1], [6, 0, 0, 0, 0], [6, 0, 0, 0, 1],
      [6, 0, 0, 1, 0], [6, 0, 0, 1, 1], [6, 0, 1, 0, 0], [6, 0, 1, 0, 1],
      [6, 0, 1, 1, 0], [6, 0, 1, 1, 1], [6, 1, 0, 0, 0], [6, 1, 0, 0, 1],
      [6, 1, 0, 1, 0], [6, 1, 0, 1, 1], [6, 1, 1, 0, 0], [6, 1, 1, 0, 1],
      [6, 1, 1, 1, 0], [6, 1, 1, 1, 1], [7, 0, 0, 0, 0], [7, 0, 0, 0, 1],
      [8, 0, 0, 0, 1], [8, 0, 0, 1, 1], [8, 0, 1, 0, 0], [8, 0, 1, 0, 1],
      [8, 0, 1, 1, 0], [8, 0, 1, 1, 1], [8, 1, 0, 0, 0], [8, 1, 0, 0, 1],
      [8, 1, 0, 1, 0], [8, 1, 0, 1, 1], [8, 1, 1, 0, 0], [8, 1, 1, 0, 1],
      [8, 1, 1, 1, 0], [8, 1, 1, 1, 1], [9, 0, 0, 0, 0], [9, 0, 0, 0, 1],
      [9, 0, 0, 1, 0], [9, 0, 0, 1, 1], [9, 0, 1, 0, 0], [9, 0, 1, 0, 1],
      [9, 0, 1, 1, 0], [9, 0, 1, 1, 1], [10, 1, 0, 0, 0], [10, 1, 0, 0, 1],
      [10, 1, 0, 1, 0], [10, 1, 0, 1, 1], [10, 1, 1, 0, 0], [10, 1, 1, 0, 1],
      [10, 1, 1, 1, 0], [10, 1, 1, 1, 1], [11, 0, 0, 0, 0], [11, 0, 0, 0, 1],
      [11, 0, 0, 1, 0], [11, 0, 0, 1, 1], [11, 0, 1, 0, 0], [11, 0, 1, 0, 1],
      [11, 0, 1, 1, 0], [11, 0, 1, 1, 1], [11, 1, 0, 0, 0], [11, 1, 0, 0, 1],
      [11, 1, 0, 1, 0], [11, 1, 0, 1, 1], [11, 1, 1, 0, 0], [11, 1, 1, 1, 0],
      [12, 1, 1, 0, 0], [12, 1, 1, 0, 1], [12, 1, 1, 1, 0], [12, 1, 1, 1, 1],
      [13, 0, 0, 0, 0], [13, 0, 0, 0, 1], [13, 0, 0, 1, 0], [13, 0, 0, 1, 1],
      [13, 0, 1, 0, 0], [13, 0, 1, 0, 1], [13, 0, 1, 1, 0], [13, 0, 1, 1, 1],
      [13, 1, 0, 0, 0], [13, 1, 0, 0, 1], [13, 1, 0, 1, 0], [13, 1, 0, 1, 1],
      [13, 1, 1, 0, 0], [13, 1, 1, 0, 1], [13, 1, 1, 1, 0], [13, 1, 1, 1, 1]]
  | false, 7 => [
      [3, 0, 0, 0, 0], [3, 0, 0, 0, 1], [3, 0, 0, 1, 0], [3, 0, 0, 1, 1],
      [3, 0, 1, 0, 0], [3, 0, 1, 0, 1], [3, 0, 1, 1, 0], [3, 0, 1, 1, 1],
      [3, 1, 0, 0, 0], [3, 1, 0, 1, 0], [4, 1, 1, 0, 0], [4, 1, 1, 0, 1],
      [4, 1, 1, 1, 0], [4, 1, 1, 1, 1], [5, 0, 0, 0, 0], [5, 0, 0, 0, 1],
      [5, 0, 0, 1, 0], [5, 0, 0, 1, 1], [5, 0, 1, 0, 0], [5, 0, 1, 0, 1],
      [5, 0, 1, 1, 0], [5, 0, 1, 1, 1], [5, 1, 0, 0, 0], [5, 1, 0, 0, 1],
      [5, 1, 0, 1, 0], [5, 1, 0, 1, 1], [5, 1, 1, 0, 0], [5, 1, 1, 0, 1],
      [5, 1, 1, 1, 0], [5, 1, 1, 1, 1], [7, 0, 0, 0, 1], [7, 0, 0, 1, 0],
      [7, 0, 0, 1, 1], [7, 0, 1, 0, 0], [7, 0, 1, 0, 1], [7, 0, 1, 1, 0],
      [7, 0, 1, 1, 1], [7, 1, 0, 0, 0], [7, 1, 0, 0, 1], [7, 1, 0, 1, 0],
      [7, 1, 0, 1, 1], [7, 1, 1, 0, 0], [7, 1, 1, 0, 1], [7, 1, 1, 1, 0],
      [7, 1, 1, 1, 1], [8, 0, 0, 0, 0], [8, 0, 0, 0, 1], [8, 0, 0, 1, 0],
      [8, 0, 0, 1, 1], [9, 0, 1, 0, 1], [9, 0, 1, 1, 1]]
  | false, 8 => [
      [10, 1, 1, 0, 1], [10, 1, 1, 1, 1], [11, 0, 0, 0, 0], [11, 0, 0, 0, 1],
      [11, 0, 0, 1, 0], [11, 0, 0, 1, 1], [11, 0, 1, 0, 0], [11, 0, 1, 0, 1],
      [11, 0, 1, 1, 0], [11, 0, 1, 1, 1], [11, 1, 0, 0, 0], [11, 1, 0, 0, 1],
      [11, 1, 0, 1, 0], [11, 1, 0, 1, 1], [11, 1, 1, 0, 0], [11, 1, 1, 0, 1],
      [11, 1, 1, 1, 0], [11, 1, 1, 1, 1], [13, 0, 0, 0, 1], [13, 0, 0, 1, 1],
      [13, 0, 1, 0, 0], [13, 0, 1, 0, 1], [13, 0, 1, 1, 0], [13, 0, 1, 1, 1],
      [13, 1, 0, 0, 0], [13, 1, 0, 0, 1], [13, 1, 0, 1, 0], [13, 1, 0, 1, 1],
      [13, 1, 1, 0, 0], [13, 1, 1, 0, 1], [13, 1, 1, 1, 0], [13, 1, 1, 1, 1],
      [14, 0, 0, 0, 0], [14, 0, 0, 0, 1], [14, 0, 0, 1, 0], [14, 0, 0, 1, 1],
      [14, 0, 1, 0, 0], [14, 0, 1, 0, 1], [14, 0, 1, 1, 0], [14, 0, 1, 1, 1],
      [15, 1, 0, 0, 0], [15, 1, 0, 0, 1], [15, 1, 0, 1, 0], [15, 1, 0, 1, 1],
      [15, 1, 1, 0, 0], [15, 1, 1, 0, 1], [15, 1, 1, 1, 0], [15, 1, 1, 1, 1]]
  | false, 9 => [
      [0, 0, 1, 0, 0], [0, 0, 1, 0, 1], [0, 0, 1, 1, 0], [0, 0, 1, 1, 1],
      [0, 1, 0, 0, 0], [0, 1, 0, 0, 1], [0, 1, 0, 1, 0], [0, 1, 0, 1, 1],
      [0, 1, 1, 0, 0], [0, 1, 1, 0, 1], [0, 1, 1, 1, 0], [0, 1, 1, 1, 1],
      [1, 0, 0, 0, 0], [1, 0, 0, 0, 1], [1, 0, 0, 1, 0], [1, 0, 0, 1, 1],
      [1, 0, 1, 0, 0], [1, 0, 1, 0, 1], [1, 0, 1, 1, 0], [1, 0, 1, 1, 1],
      [1, 1, 0, 0, 0], [1, 1, 0, 1, 0], [2, 1, 0, 0, 0], [2, 1, 0, 0, 1],
      [2, 1, 0, 1, 0], [2, 1, 0, 1, 1], [2, 1, 1, 0, 0], [2, 1, 1, 0, 1],
      [2, 1, 1, 1, 0], [2, 1, 1, 1, 1], [3, 0, 0, 0, 0], [3, 0, 0, 0, 1],
      [3, 0, 0, 1, 0], [3, 0, 0, 1, 1], [3, 0, 1, 0, 0], [3, 0, 1, 0, 1],
      [3, 0, 1, 1, 0], [3, 0, 1, 1, 1], [3, 1, 0, 0, 0], [3, 1, 0, 0, 1],
      [3, 1, 0, 1, 0], [3, 1, 0, 1, 1], [3, 1, 1, 0, 0], [3, 1, 1, 1, 0],
      [5, 0, 0, 0, 0], [5, 0, 0, 0, 1], [5, 0, 0, 1, 0], [5, 0, 0, 1, 1],
      [5, 0, 1, 0, 0], [5, 0, 1, 0, 1], [5, 0, 1, 1, 0], [5, 0, 1, 1, 1],
      [5, 1, 0, 0, 0], [5, 1, 0, 0, 1], [5, 1, 0, 1, 0], [5, 1, 0, 1, 1],
      [5, 1, 1, 0, 0], [5, 1, 1, 0, 1], [5, 1, 1, 1, 0], [5, 1, 1, 1, 1],
      [6, 0, 0, 0, 0], [6, 0, 0, 0, 1], [6, 0, 0, 1, 0], [6, 0, 0, 1, 1],
      [6, 0, 1, 0, 0], [6, 0, 1, 1, 0], [7, 0, 1, 0, 0], [7, 0, 1, 0, 1],
      [7, 0, 1, 1, 0], [7, 0, 1, 1, 1], [7, 1, 0, 0, 0], [7, 1, 0, 0, 1],
      [7, 1, 0, 1, 0], [7, 1, 0, 1, 1], [7, 1, 1, 0, 0], [7, 1, 1, 0, 1],
      [7, 1, 1, 1, 0], [7, 1, 1, 1, 1], [8, 0, 0, 0, 0], [8, 0, 0, 0, 1],
      [8, 0, 0, 1, 0], [8, 0, 0, 1, 1], [8, 0, 1, 0, 0], [8, 0, 1, 0, 1],
      [8, 0, 1, 1, 0], [8, 0, 1, 1, 1], [8, 1, 0, 0, 0], [8, 1, 0, 1, 0]]
  | true, 3 => [
      [6, 0, 1, 0, 1], [6, 0, 1, 1, 0], [6, 0, 1, 1, 1], [6, 1, 1, 0, 1],
      [6, 1, 1, 1, 0], [6, 1, 1, 1, 1]]
  | true, 4 => [
      [10, 0, 0, 0, 0], [10, 0, 0, 0, 1], [10, 0, 0, 1, 0], [10, 0, 0, 1, 1],
      [10, 0, 1, 0, 0], [10, 0, 1, 0, 1], [10, 0, 1, 1, 0], [10, 0, 1, 1, 1],
      [10, 1, 0, 0, 0], [10, 1, 0, 0, 1], [10, 1, 0, 1, 0], [10, 1, 0, 1, 1],
      [10, 1, 1, 0, 0], [10, 1, 1, 0, 1], [10, 1, 1, 1, 0], [10, 1, 1, 1, 1],
      [11, 0, 0, 0, 0], [11, 0, 0, 0, 1], [11, 0, 0, 1, 0], [11, 0, 0, 1, 1],
      [11, 1, 0, 0, 0], [11, 1, 0, 0, 1], [11, 1, 0, 1, 0], [11, 1, 0, 1, 1],
      [13, 0, 1, 0, 1], [13, 0, 1, 1, 1], [13, 1, 1, 0, 1], [13, 1, 1, 1, 1],
      [14, 0, 0, 0, 1], [14, 0, 0, 1, 0], [14, 0, 0, 1, 1], [14, 1, 0, 0, 1],
      [14, 1, 0, 1, 0], [14, 1, 0, 1, 1]]
  | true, 6 => [
      [9, 1, 0, 0, 1], [9, 1, 0, 1, 1], [9, 1, 1, 0, 0], [9, 1, 1, 0, 1],
      [9, 1, 1, 1, 0], [9, 1, 1, 1, 1], [14, 0, 1, 0, 1], [14, 0, 1, 1, 1],
      [14, 1, 1, 0, 1], [14, 1, 1, 1, 1], [15, 0, 0, 0, 0], [15, 0, 0, 0, 1],
      [15, 0, 0, 1, 0], [15, 0, 0, 1, 1], [15, 0, 1, 0, 0], [15, 0, 1, 0, 1],
      [15, 0, 1, 1, 0], [15, 0, 1, 1, 1], [15, 1, 0, 0, 0], [15, 1, 0, 0, 1],
      [15, 1, 0, 1, 0], [15, 1, 0, 1, 1], [15, 1, 1, 0, 0], [15, 1, 1, 0, 1],
      [15, 1, 1, 1, 0], [15, 1, 1, 1, 1], [16, 0, 0, 0, 0], [16, 0, 0, 0, 1],
      [16, 0, 0, 1, 0], [16, 0, 0, 1, 1], [16, 0, 1, 0, 0], [16, 0, 1, 0, 1],
      [16, 0, 1, 1, 0], [16, 0, 1, 1, 1], [16, 1, 0, 0, 0], [16, 1, 0, 0, 1],
      [16, 1, 0, 1, 0], [16, 1, 0, 1, 1], [16, 1, 1, 0, 0], [16, 1, 1, 0, 1],
      [16, 1, 1, 1, 0], [16, 1, 1, 1, 1], [17, 0, 0, 0, 0], [17, 0, 0, 0, 1],
      [17, 1, 0, 0, 0], [17, 1, 0, 0, 1]]
  | true, 7 => [
      [0, 0, 0, 0, 0], [0, 0, 0, 0, 1], [0, 0, 0, 1, 0], [0, 0, 0, 1, 1],
      [0, 0, 1, 0, 0], [0, 0, 1, 0, 1], [0, 0, 1, 1, 0], [0, 0, 1, 1, 1],
      [0, 1, 0, 0, 0], [0, 1, 0, 0, 1], [0, 1, 0, 1, 0], [0, 1, 0, 1, 1],
      [0, 1, 1, 0, 0], [0, 1, 1, 0, 1], [0, 1, 1, 1, 0], [0, 1, 1, 1, 1],
      [1, 0, 0, 0, 0], [1, 0, 0, 1, 0], [1, 1, 0, 0, 0], [1, 1, 0, 1, 0],
      [3, 0, 1, 0, 0], [3, 0, 1, 0, 1], [3, 0, 1, 1, 0], [3, 0, 1, 1, 1],
      [3, 1, 1, 0, 0], [3, 1, 1, 0, 1], [3, 1, 1, 1, 0], [3, 1, 1, 1, 1],
      [4, 0, 0, 0, 0], [4, 0, 0, 0, 1], [4, 0, 0, 1, 0], [4, 0, 0, 1, 1],
      [4, 0, 1, 0, 0], [4, 0, 1, 0, 1], [4, 0, 1, 1, 0], [4, 0, 1, 1, 1],
      [4, 1, 0, 0, 0], [4, 1, 0, 0, 1], [4, 1, 0, 1, 0], [4, 1, 0, 1, 1],
      [4, 1, 1, 0, 0], [4, 1, 1, 0, 1], [4, 1, 1, 1, 0], [4, 1, 1, 1, 1],
      [5, 0, 0, 0, 0], [5, 0, 0, 0, 1], [5, 0, 0, 1, 0], [5, 0, 0, 1, 1],
      [5, 0, 1, 0, 0], [5, 0, 1, 0, 1], [5, 0, 1, 1, 0], [5, 0, 1, 1, 1],
      [5, 1, 0, 0, 0], [5, 1, 0, 0, 1], [5, 1, 0, 1, 0], [5, 1, 0, 1, 1],
      [5, 1, 1, 0, 0], [5, 1, 1, 0, 1], [5, 1, 1, 1, 0], [5, 1, 1, 1, 1],
      [6, 0, 0, 0, 0], [6, 0, 0, 1, 0], [6, 1, 0, 0, 0], [6, 1, 0, 1, 0],
      [8, 0, 0, 0, 0], [8, 0, 0, 0, 1], [8, 0, 0, 1, 0], [8, 0, 0, 1, 1],
      [8, 0, 1, 0, 0], [8, 0, 1, 0, 1], [8, 0, 1, 1, 0], [8, 0, 1, 1, 1],
      [8, 1, 0, 0, 0], [8, 1, 0, 0, 1], [8, 1, 0, 1, 0], [8, 1, 0, 1, 1],
      [8, 1, 1, 0, 0], [8, 1, 1, 0, 1], [8, 1, 1, 1, 0], [8, 1, 1, 1, 1],
      [9, 0, 0, 0, 0], [9, 0, 0, 0, 1], [9, 0, 0, 1, 0], [9, 0, 0, 1, 1],
      [9, 0, 1, 0, 0], [9, 0, 1, 0, 1], [9, 0, 1, 1, 0], [9, 0, 1, 1, 1],
      [9, 1, 0, 0, 0], [9, 1, 0, 0, 1], [9, 1, 0, 1, 0], [9, 1, 0, 1, 1],
      [9, 1, 1, 0, 0], [9, 1, 1, 1, 0], [10, 0, 0, 0, 0], [10, 0, 0, 1, 0],
      [10, 1, 0, 0, 0], [10, 1, 0, 1, 0]]
  | true, 8 => [
      [9, 1, 1, 0, 1], [9, 1, 1, 1, 1], [15, 0, 0, 0, 1], [15, 0, 0, 1, 0],
      [15, 0, 0, 1, 1], [15, 0, 1, 0, 0], [15, 0, 1, 0, 1], [15, 0, 1, 1, 0],
      [15, 0, 1, 1, 1], [15, 1, 0, 0, 1], [15, 1, 0, 1, 0], [15, 1, 0, 1, 1],
      [15, 1, 1, 0, 0], [15, 1, 1, 0, 1], [15, 1, 1, 1, 0], [15, 1, 1, 1, 1],
      [16, 0, 0, 0, 0], [16, 0, 0, 0, 1], [16, 0, 0, 1, 0], [16, 0, 0, 1, 1],
      [16, 0, 1, 0, 0], [16, 0, 1, 0, 1], [16, 0, 1, 1, 0], [16, 0, 1, 1, 1],
      [16, 1, 0, 0, 0], [16, 1, 0, 0, 1], [16, 1, 0, 1, 0], [16, 1, 0, 1, 1],
      [16, 1, 1, 0, 0], [16, 1, 1, 0, 1], [16, 1, 1, 1, 0], [16, 1, 1, 1, 1],
      [17, 0, 0, 0, 0], [17, 0, 0, 0, 1], [17, 0, 0, 1, 0], [17, 0, 0, 1, 1],
      [17, 1, 0, 0, 0], [17, 1, 0, 0, 1], [17, 1, 0, 1, 0], [17, 1, 0, 1, 1]]
  | true, 12 => [
      [17, 0, 0, 0, 0], [17, 0, 0, 0, 1], [17, 0, 0, 1, 0], [17, 0, 0, 1, 1],
      [17, 0, 1, 0, 0], [17, 0, 1, 0, 1], [17, 0, 1, 1, 0], [17, 0, 1, 1, 1],
      [17, 1, 0, 0, 0], [17, 1, 0, 0, 1], [17, 1, 0, 1, 0], [17, 1, 0, 1, 1],
      [17, 1, 1, 0, 0], [17, 1, 1, 0, 1], [17, 1, 1, 1, 0], [17, 1, 1, 1, 1],
      [18, 0, 0, 0, 0], [18, 0, 0, 0, 1], [18, 0, 0, 1, 0], [18, 0, 0, 1, 1],
      [18, 1, 0, 0, 0], [18, 1, 0, 0, 1], [18, 1, 0, 1, 0], [18, 1, 0, 1, 1]]
  | true, 13 => [
      [0, 0, 0, 0, 1], [0, 0, 0, 1, 0], [0, 0, 0, 1, 1], [0, 0, 1, 0, 0],
      [0, 0, 1, 0, 1], [0, 0, 1, 1, 0], [0, 0, 1, 1, 1], [0, 1, 0, 0, 1],
      [0, 1, 0, 1, 0], [0, 1, 0, 1, 1], [0, 1, 1, 0, 0], [0, 1, 1, 0, 1],
      [0, 1, 1, 1, 0], [0, 1, 1, 1, 1], [1, 0, 0, 0, 0], [1, 0, 0, 0, 1],
      [1, 0, 0, 1, 0], [1, 0, 0, 1, 1], [1, 0, 1, 0, 0], [1, 0, 1, 0, 1],
      [1, 0, 1, 1, 0], [1, 0, 1, 1, 1], [1, 1, 0, 0, 0], [1, 1, 0, 0, 1],
      [1, 1, 0, 1, 0], [1, 1, 0, 1, 1], [1, 1, 1, 0, 0], [1, 1, 1, 0, 1],
      [1, 1, 1, 1, 0], [1, 1, 1, 1, 1], [2, 0, 0, 0, 0], [2, 0, 0, 0, 1],
      [2, 0, 0, 1, 0], [2, 0, 0, 1, 1], [2, 1, 0, 0, 0], [2, 1, 0, 0, 1],
      [2, 1, 0, 1, 0], [2, 1, 0, 1, 1], [4, 0, 1, 0, 1], [4, 0, 1, 1, 1],
      [4, 1, 1, 0, 1], [4, 1, 1, 1, 1], [5, 0, 0, 0, 1], [5, 0, 0, 1, 0],
      [5, 0, 0, 1, 1], [5, 1, 0, 0, 1], [5, 1, 0, 1, 0], [5, 1, 0, 1, 1],
      [9, 1, 0, 0, 1], [9, 1, 0, 1, 0], [9, 1, 0, 1, 1], [9, 1, 1, 0, 0],
      [9, 1, 1, 0, 1], [9, 1, 1, 1, 0], [9, 1, 1, 1, 1], [10, 0, 0, 0, 0],
      [10, 0, 0, 0, 1], [10, 0, 0, 1, 0], [10, 0, 0, 1, 1], [10, 0, 1, 0, 0],
      [10, 0, 1, 0, 1], [10, 0, 1, 1, 0], [10, 0, 1, 1, 1], [10, 1, 0, 0, 0],
      [10, 1, 0, 0, 1], [10, 1, 0, 1, 0], [10, 1, 0, 1, 1], [10, 1, 1, 0, 0],
      [10, 1, 1, 0, 1], [10, 1, 1, 1, 0], [10, 1, 1, 1, 1], [11, 0, 0, 0, 0],
      [11, 0, 0, 0, 1], [11, 0, 0, 1, 0], [11, 0, 0, 1, 1], [11, 1, 0, 0, 0],
      [11, 1, 0, 0, 1], [11, 1, 0, 1, 0], [11, 1, 0, 1, 1], [13, 0, 1, 0, 1],
      [13, 0, 1, 1, 1], [13, 1, 1, 0, 1], [13, 1, 1, 1, 1], [14, 0, 0, 0, 1],
      [14, 0, 0, 1, 0], [14, 0, 0, 1, 1], [14, 1, 0, 0, 1], [14, 1, 0, 1, 0],
      [14, 1, 0, 1, 1]]
  | _, _ => []

/-- Membership retains all four shared carry ports. -/
def Survives (growing : Bool) (x y u v w z : Nat) : Prop :=
  [y, u, v, w, z] ∈ survivingRows growing x

private instance survivesDecidable (growing : Bool) (x y u v w z : Nat) :
    Decidable (Survives growing x y u v w z) := by
  unfold Survives
  infer_instance

private instance fwdMemDecidable (w : List Nat) :
    Decidable (Agent124.Forward.Mem Agent124.FwdW3.fset w) := by
  unfold Agent124.Forward.Mem
  infer_instance

/- Closed finite checks are partitioned by mode and the second oldest coefficient.
They check implications against literal data; they do not construct a classifier. -/
private theorem finite_false_0 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation false 0 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [3, 0, y.val] →
      Survives false 0 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_false_1 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation false 1 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [3, 1, y.val] →
      Survives false 1 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_false_2 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation false 2 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [3, 2, y.val] →
      Survives false 2 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_false_3 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation false 3 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [3, 3, y.val] →
      Survives false 3 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_false_4 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation false 4 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [3, 4, y.val] →
      Survives false 4 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_false_5 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation false 5 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [3, 5, y.val] →
      Survives false 5 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_false_6 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation false 6 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [3, 6, y.val] →
      Survives false 6 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_false_7 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation false 7 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [3, 7, y.val] →
      Survives false 7 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_false_8 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation false 8 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [3, 8, y.val] →
      Survives false 8 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_false_9 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation false 9 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [3, 9, y.val] →
      Survives false 9 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_false_10 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation false 10 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [3, 10, y.val] →
      Survives false 10 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_false_11 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation false 11 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [3, 11, y.val] →
      Survives false 11 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_false_12 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation false 12 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [3, 12, y.val] →
      Survives false 12 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_false_13 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation false 13 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [3, 13, y.val] →
      Survives false 13 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_false_14 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation false 14 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [3, 14, y.val] →
      Survives false 14 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_false_15 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation false 15 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [3, 15, y.val] →
      Survives false 15 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_false_16 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation false 16 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [3, 16, y.val] →
      Survives false 16 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_false_17 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation false 17 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [3, 17, y.val] →
      Survives false 17 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_false_18 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation false 18 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [3, 18, y.val] →
      Survives false 18 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_true_0 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation true 0 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [15, 0, y.val] →
      Survives true 0 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_true_1 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation true 1 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [15, 1, y.val] →
      Survives true 1 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_true_2 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation true 2 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [15, 2, y.val] →
      Survives true 2 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_true_3 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation true 3 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [15, 3, y.val] →
      Survives true 3 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_true_4 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation true 4 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [15, 4, y.val] →
      Survives true 4 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_true_5 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation true 5 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [15, 5, y.val] →
      Survives true 5 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_true_6 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation true 6 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [15, 6, y.val] →
      Survives true 6 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_true_7 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation true 7 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [15, 7, y.val] →
      Survives true 7 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_true_8 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation true 8 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [15, 8, y.val] →
      Survives true 8 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_true_9 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation true 9 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [15, 9, y.val] →
      Survives true 9 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_true_10 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation true 10 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [15, 10, y.val] →
      Survives true 10 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_true_11 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation true 11 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [15, 11, y.val] →
      Survives true 11 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_true_12 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation true 12 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [15, 12, y.val] →
      Survives true 12 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_true_13 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation true 13 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [15, 13, y.val] →
      Survives true 13 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_true_14 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation true 14 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [15, 14, y.val] →
      Survives true 14 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_true_15 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation true 15 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [15, 15, y.val] →
      Survives true 15 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_true_16 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation true 16 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [15, 16, y.val] →
      Survives true 16 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_true_17 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation true 17 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [15, 17, y.val] →
      Survives true 17 y.val u.val v.val w.val z.val := by
  decide +kernel

private theorem finite_true_18 :
    ∀ (y : Fin 19) (u v w z : Fin 2),
      PrefixRelation true 18 y.val u.val v.val w.val z.val →
      Agent124.Forward.Mem Agent124.FwdW3.fset [15, 18, y.val] →
      Survives true 18 y.val u.val v.val w.val z.val := by
  decide +kernel

theorem necessary_survives
    (growing : Bool) (x y u v w z : Nat)
    (hrel : PrefixRelation growing x y u v w z)
    (hmem : Agent124.Forward.Mem Agent124.FwdW3.fset
      [(if growing then 15 else 3), x, y]) :
    Survives growing x y u v w z := by
  have hx := hrel.1
  have hy := hrel.2.1
  have hu := hrel.2.2.1
  have hv := hrel.2.2.2.1
  have hw := hrel.2.2.2.2.1
  have hz := hrel.2.2.2.2.2.1
  have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 ∨ x = 18 := by omega
  cases growing with
  | false =>
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact finite_false_0 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_false_1 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_false_2 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_false_3 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_false_4 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_false_5 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_false_6 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_false_7 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_false_8 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_false_9 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_false_10 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_false_11 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_false_12 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_false_13 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_false_14 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_false_15 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_false_16 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_false_17 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_false_18 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
  | true =>
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact finite_true_0 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_true_1 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_true_2 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_true_3 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_true_4 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_true_5 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_true_6 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_true_7 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_true_8 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_true_9 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_true_10 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_true_11 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_true_12 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_true_13 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_true_14 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_true_15 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_true_16 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_true_17 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem
    · exact finite_true_18 ⟨y, by omega⟩ ⟨u, by omega⟩
        ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨z, by omega⟩ hrel hmem

theorem same_guard_survives
    (H P : Nat) (h p g : Nat → Nat) (growing : Bool)
    (hctx : SameGuardContext H P h p g growing)
    (hmem : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix h 3)) :
    SameGuardProjection H P h p g growing
      (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2)) ∧
    Survives growing (h 1) (h 2)
      (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2)) := by
  have hpj := same_guard_projection H P h p g growing hctx
  have hh0 : h 0 = (if growing then 15 else 3) := hctx.2.2.2.2.2.2.1
  change Agent124.Forward.Mem Agent124.FwdW3.fset [h 0, h 1, h 2] at hmem
  rw [hh0] at hmem
  exact ⟨hpj, necessary_survives growing (h 1) (h 2)
    (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
    (carry (nextColumns g P) (P - 2)) hpj.2.2.2.2.2 hmem⟩

/-- Reuse the original accepted initialization, closure, representation,
and canonical uniqueness. No new forward classifier is constructed. -/
private theorem actual_prefix_mem (t H : Nat) (d : Nat → Nat)
    (ht : 100 ≤ t) (hcan : Canonical (orbit 196 t) d H) :
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum d H) 3) := by
  have htime : 100 + (t - 100) = t := by omega
  have horbit := LychrelCertificates.orbit_add 196 100 (t - 100)
  rw [htime, Agent124.Forward.orbit196_100] at horbit
  obtain ⟨e, he, hrep⟩ := OverflowCarryNormalization.iterPairs_representation
    Agent124.Forward.N100 Agent124.Forward.d100 Agent124.Forward.q100
    47 (t - 100) Agent124.Forward.canonical100 (fun _ _ => rfl)
  have hd' : Canonical (orbit Agent124.Forward.N100 (t - 100)) d H := by
    rw [← horbit]
    exact hcan
  obtain ⟨hwidth, hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique he hd'
  have h47 := Agent124.Forward.iterPairs_width_ge
    Agent124.Forward.q100 47 (t - 100)
  have hH3 : 3 ≤ H := by omega
  have hcols (i : Nat) (hi : i < H) :
      columnSum d H i =
        (OverflowCarryNormalization.iterPairs Agent124.Forward.q100 47 (t - 100)).2 i := by
    have hi' : i <
        (OverflowCarryNormalization.iterPairs Agent124.Forward.q100 47 (t - 100)).1 := by
      rw [hwidth]
      exact hi
    have hj' :
        (OverflowCarryNormalization.iterPairs Agent124.Forward.q100 47 (t - 100)).1 - 1 - i <
        (OverflowCarryNormalization.iterPairs Agent124.Forward.q100 47 (t - 100)).1 := by
      omega
    have h := hrep i hi'
    unfold columnSum reflected at h
    rw [hdigits i hi', hdigits _ hj', hwidth] at h
    exact h
  have ha : Admissible 47 Agent124.Forward.q100 :=
    NormalizationBridge.canonical_admissible
      Agent124.Forward.N100 Agent124.Forward.d100 47 Agent124.Forward.canonical100
  have hm := Agent124.Forward.invariant
    (by decide : 0 < 3) (by decide : 3 ≤ 32) Agent124.FwdW3.closed
    Agent124.Forward.q100 47 ha (by decide) Agent124.FwdW3.init (t - 100)
  change Agent124.Forward.Mem Agent124.FwdW3.fset
    [(OverflowCarryNormalization.iterPairs Agent124.Forward.q100 47 (t - 100)).2 0,
     (OverflowCarryNormalization.iterPairs Agent124.Forward.q100 47 (t - 100)).2 1,
     (OverflowCarryNormalization.iterPairs Agent124.Forward.q100 47 (t - 100)).2 2] at hm
  rw [← hcols 0 (by omega), ← hcols 1 (by omega), ← hcols 2 (by omega)] at hm
  exact hm

/-- The membership input of same_guard_survives is derived here from
the SAME supplied actual196 canonical oldest row. This still requires
the stated two-map/full-guard context; it is not a first-hit exclusion. -/
theorem actual_guard_survives
    (t H P : Nat) (d p g : Nat → Nat) (growing : Bool)
    (ht : 100 ≤ t) (hcan : Canonical (orbit 196 t) d H)
    (hctx : SameGuardContext H P (columnSum d H) p g growing) :
    SameGuardProjection H P (columnSum d H) p g growing
      (carry (columnSum d H) (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2)) ∧
    Survives growing (columnSum d H 1) (columnSum d H 2)
      (carry (columnSum d H) (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2)) := by
  exact same_guard_survives H P (columnSum d H) p g growing hctx
    (actual_prefix_mem t H d ht hcan)

/-- This certifies only one retained partial scalar trace in the
nongrowing mode. It is not a whole-word or actual196 existence theorem. -/
theorem nongrowing_partial_survivor :
    PrefixRelation false 4 9 1 1 0 1 ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset [3, 4, 9] ∧
    Survives false 4 9 1 1 0 1 := by
  decide +kernel

/-- This certifies only one retained partial scalar trace in the
growing mode. It is not a whole-word or actual196 existence theorem. -/
theorem growing_partial_survivor :
    PrefixRelation true 3 6 0 1 0 1 ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset [15, 3, 6] ∧
    Survives true 3 6 0 1 0 1 := by
  decide +kernel

#print axioms SameGuardContext
#print axioms PrefixRelation
#print axioms SameGuardProjection
#print axioms same_guard_projection
#print axioms incoming_digits_projection
#print axioms survivingRows
#print axioms Survives
#print axioms necessary_survives
#print axioms same_guard_survives
#print axioms actual_guard_survives
#print axioms nongrowing_partial_survivor
#print axioms growing_partial_survivor

end Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
