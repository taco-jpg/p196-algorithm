import P196.OriginalMotifScalarPrefixWordShift
import P196.OriginalMotifScalarSingleStockCaps

/-!
Necessary selected cap phase of a supplied full scalar return.
WordShift preserves the original rows after one uniform exponent shift and
transports the original FiniteBad predicate between reduced/original frames.
The separate scalar-core projection gives a returned family c and its exact
selected numeric cap constraints. It changes represented rows, right caps,
center values and gains. No FiniteBad or196 ancestry transport from h to c
is asserted. In particular, the local cap signs do not exclude a full cycle.

This is a composition of public original endpoints, without new arithmetic
or transducer tables. All pending imports must compile before this source.
SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifReturnedScalarCapPhase
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalArithmeticGuard (V)
open P196.OriginalMotifScalarCoreProjection
open P196.OriginalMotifScalarPrefixWordShift
open P196.OriginalMotifScalarSingleStockCaps

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem edge_source_transport {a a' b : Frame}
    (e : MotifEdge a b) (ha : a = a') :
    ∃ e' : MotifEdge a' b, e'.overflow = e.overflow := by
  cases ha
  exact ⟨e, rfl⟩

/-- Every positive full scalar return has a projected returned family with
the same selected growth phase and exact current-value cap bounds. -/
theorem returned_scalar_projected_cap_phase
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]) :
    ∃ (n : Nat) (h : Nat → Frame)
      (u : ∀ j, j < p → MotifEdge (h j) (h (j+1)))
      (c : Nat → Frame)
      (v : ∀ j, j < p → MotifEdge (c j) (c (j+1))),
      h p = h 0 ∧ c p = c 0 ∧
      (∀ j, c j = scalarCore (h j)) ∧
      (∀ j, j ≤ p → ∀ k, (h j).word (k+n) = (f j).word k) ∧
      (∀ j, j ≤ p →
        (FiniteBad ((h j).word 0) ↔ FiniteBad ((f j).word 0))) ∧
      ∃ j, ∃ hj : j < p, ∃ A : List Nat, ∃ r q : Nat,
        ((r = 15 ∧ q = 6) ∨ (r = 3 ∧ q = 12)) ∧
        (h j).left = (A ++ [r]) ++ [q] ∧
        (h j).motif = [q] ∧
        (v j hj).overflow = 1 ∧
        ∀ k x W S H B : Nat,
          x = V ((c j).word k) →
          W = decimalLength x →
          S = A.length + 3 →
          H = 10^S →
          B = 10^(S-2) →
          W = width ((c j).word k) + 1 ∧ S ≤ W ∧
          ((q = 6 ∧ (x % H) / B = 67 ∧
              (x / 10^(W-S)) % 100 = 56 ∧
              6 * H < 9 * (x % H) ∧
              3 * B ≤ 9 * (x % H) - 6 * H ∧
              9 * (x % H) - 6 * H < 12 * B) ∨
           (q = 12 ∧ (x % H) / B = 32 ∧
              (x / 10^(W-S)) % 100 = 43 ∧
              9 * (x % H) < 3 * H ∧
              3 * B < 3 * H - 9 * (x % H) ∧
              3 * H - 9 * (x % H) ≤ 12 * B)) := by
  obtain ⟨n, h, u, hret, hcaps, _, _, hwords, hbad, j, hj, A, Y,
    hgrowth, hselected⟩ :=
    returned_scalar_single_stock_growth_word_shift
      p hp f e hreturn hinitial
  have hm0 : (h 0).motif = [6] ∨ (h 0).motif = [12] := by
    have hm := (hcaps 0 (Nat.zero_le p)).1
    rcases hinitial with h6 | h12
    · exact Or.inl (hm.trans h6)
    · exact Or.inr (hm.trans h12)
  obtain ⟨c, v, hcret, hcore, hv⟩ :=
    returned_scalar_core_projection p h u hret hm0
  have hshape : ∃ r q : Nat,
      ((r = 15 ∧ q = 6) ∨ (r = 3 ∧ q = 12)) ∧
      (h j).left = (A ++ [r]) ++ [q] ∧ (h j).motif = [q] := by
    rcases hselected with h6 | h12
    · exact ⟨15, 6, Or.inl ⟨rfl, rfl⟩, h6.2.2.1, h6.1⟩
    · exact ⟨3, 12, Or.inr ⟨rfl, rfl⟩, h12.2.2.1, h12.1⟩
  obtain ⟨r, q, hcase, hleft, hm⟩ := hshape
  have hvGrowth : (v j hj).overflow = 1 :=
    (hv j hj).1.trans hgrowth
  obtain ⟨ec, hec⟩ := edge_source_transport (v j hj) (hcore j)
  have heGrowth : ec.overflow = 1 := hec.trans hvGrowth
  refine ⟨n, h, u, c, v, hret, hcret, hcore, hwords, hbad,
    j, hj, A, r, q, hcase, hleft, hm, hvGrowth, ?_⟩
  intro k x W S H B hx hW hS hH hB
  subst x
  subst W
  subst S
  subst H
  subst B
  rw [hcore j]
  obtain ⟨hwidth, hroom, hpairs⟩ :=
    scalar_core_single_stock_growth_caps
      (h j) (c (j+1)) ec A r q k hcase hleft hm heGrowth
  have hsign := scalar_core_single_stock_growth_cap_sign_bounds
    (h j) (c (j+1)) ec A r q k hcase hleft hm heGrowth
  refine ⟨hwidth, hroom, ?_⟩
  rcases hpairs with ⟨h6, hx, hy⟩ | ⟨h12, hx, hy⟩
  · rcases hsign with ⟨hq, ha, hb, hc⟩ | ⟨hq, ha, hb, hc⟩
    · exact Or.inl ⟨h6, hx, hy, ha, hb, hc⟩
    · omega
  · rcases hsign with ⟨hq, ha, hb, hc⟩ | ⟨hq, ha, hb, hc⟩
    · omega
    · exact Or.inr ⟨h12, hx, hy, ha, hb, hc⟩

end P196.OriginalMotifReturnedScalarCapPhase

#print axioms P196.OriginalMotifReturnedScalarCapPhase.returned_scalar_projected_cap_phase
