import P196.OriginalMotifScalarCoreFixedCaps
import P196.OriginalMotifScalarBoundaryForward

/-!
Forward original scalar-core boundary correspondence.
Consecutive original edges give the true next numeric growth. Equal left
lengths turn the exact fixed scalar-core caps into a complete legal edge.
The same cap constants represent every original exponent.
No assertion of an actual returned cap cycle or196 attachment is included.
SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifScalarCoreBoundary
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifCycleBudget
open P196.OriginalMotifCarryBudget
open P196.OriginalArithmeticGuard (V value_stepWord)
open P196.OriginalMotifDecimalWidth
open P196.OriginalMotifScalarCoreProjection
open P196.OriginalMotifScalarCoreFixedCaps
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarBoundaryForward
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

-- Literal private adapter from qualified WidthBudget c7cd9f99; no imported private name.
private theorem folded_width (q : Nat → Nat) (L : Nat) :
    width (foldPrefix L q) = L := by
  by_cases h : L % 2 = 0
  · simp only [width, fullCoefficients, foldPrefix, inputCenter, if_pos h,
      List.length_append, List.length_reverse, List.length_ofFn,
      Option.toList, List.length_nil]
    omega
  · simp only [width, fullCoefficients, foldPrefix, inputCenter, if_neg h,
      List.length_append, List.length_reverse, List.length_ofFn,
      Option.toList, List.length_cons, List.length_nil]
    omega

private theorem edge_scalar_target {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q]) :
    b.motif = [18 - q] := by
  have hl := edge_motif_length e
  rw [hm] at hl
  change b.motif.length = 1 at hl
  have hnot : (9 : Nat) ∉ a.motif := by
    rw [hm]
    rcases hq with rfl | rfl <;> simp
  have hmass := motif_edge_charge_no_nine e hnot
  cases hb : b.motif with
  | nil =>
    simp only [hb, List.length_nil] at hl
    omega
  | cons r rs =>
    have hrs : rs = [] := List.length_eq_zero.mp (by
      simp only [hb, List.length_cons] at hl
      omega)
    rw [hm, hb, hrs] at hmass
    rcases hq with rfl | rfl
    · change r + 0 + 9 * 0 = 2 * (6 + 0) at hmass
      have hr : r = 12 := by omega
      simp only [hb, hrs, hr]
    · change r + 0 + 9 * 2 = 2 * (12 + 0) at hmass
      have hr : r = 6 := by omega
      simp only [hb, hrs, hr]

private theorem scalar_repunit_quotient (L : Nat) :
    scalarRepunit L = (10^L-1)/9 := by
  have hn : 9*scalarRepunit L+1=10^L := by
    induction L with
    | zero => rfl
    | succ L ih =>
      have hs : scalarRepunit (L+1)=scalarRepunit L+10^L := by
        simp only [scalarRepunit,value,Nat.one_mul]
      rw [hs,Nat.pow_succ,Nat.mul_add]
      omega
  omega

private theorem scalar_packed_quotient (S L x y d : Nat) :
    scalarPacked S L x y d =
      x+10^S*(d*((10^L-1)/9)+10^L*y) := by
  unfold scalarPacked
  rw [scalar_repunit_quotient]

/-- Consecutive full original edges identify the actual numeric step
and its growth. The next edge's overflow is the numeric growth bit. -/
theorem consecutive_motif_numeric_step
    {a b c : Frame} (e : MotifEdge a b) (v : MotifEdge b c) (k : Nat) :
    Lychrel196.step (V (a.word k)) = V (b.word (k+e.added)) ∧
    decimalLength (V (b.word (k+e.added))) =
      decimalLength (V (a.word k)) + v.overflow := by
  obtain ⟨hr, he⟩ := motif_edge_sound e k
  have ha := ready_admissible hr
  have hw : width (stepWord (a.word k)) =
      nextWidth (columns (a.word k)) (width (a.word k)) := by
    unfold stepWord
    exact folded_width _ _
  have hc := admissible_value_decimalLength (width (a.word k))
    (columns (a.word k)) ha
  change decimalLength (V (a.word k)) =
    nextWidth (columns (a.word k)) (width (a.word k)) at hc
  have hwb : width (b.word (k+e.added)) =
      nextWidth (columns (a.word k)) (width (a.word k)) := by
    rw [← he, hw]
  have ht := motif_edge_value_decimalLength v (k+e.added)
  rw [hwb, ← hc] at ht
  refine ⟨?_, ht⟩
  calc
    _ = V (stepWord (a.word k)) := (value_stepWord (a.word k) hr).symm
    _ = _ := congrArg V he

/-- Equal-width original scalar-core caps define a legal boundary edge.
The constants represent the SAME rows at every exponent. The growth bit
is supplied by the next complete original edge, not guessed from e. -/
theorem scalar_core_edge_legal
    {a b c : Frame}
    (e : MotifEdge (scalarCore a) (scalarCore b))
    (v : MotifEdge (scalarCore b) c)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q])
    (hlen : b.left.length = a.left.length) :
    ∃ S x y d x' y' d' : Nat,
      S = a.left.length+1 ∧
      d = q-9*(q/10) ∧ d' = (18-q)-9*((18-q)/10) ∧
      LegalScalarBoundary S x y d x' y' d' v.overflow ∧
      ∀ k : Nat,
        decimalLength (V ((scalarCore a).word k)) =
          2*S+(2*k+(scalarCore a).center.toList.length+e.overflow) ∧
        V ((scalarCore a).word k) =
          scalarPacked S (2*k+(scalarCore a).center.toList.length+e.overflow)
            x y d ∧
        decimalLength (V ((scalarCore b).word k)) =
          2*S+(2*k+(scalarCore b).center.toList.length+v.overflow) ∧
        V ((scalarCore b).word k) =
          scalarPacked S (2*k+(scalarCore b).center.toList.length+v.overflow)
            x' y' d' := by
  have hm' : b.motif = [18-q] :=
    edge_scalar_target e q hq hm
  have hq' : 18-q=6 ∨ 18-q=12 := by
    rcases hq with rfl | rfl <;> decide
  let L := a.left.length
  let S := L+1
  let d := q-9*(q/10)
  let d' := (18-q)-9*((18-q)/10)
  let x := value (fun i => a.left.getD i 0) L+(q-10*(q/10))*10^L
  let y := if e.overflow=0 then
      10*(value (fun i => a.left.reverse.getD i 0) L+q/10)+d
    else value (fun i => a.left.reverse.getD i 0) L+q/10
  let x' := value (fun i => b.left.getD i 0) L+
    ((18-q)-10*((18-q)/10))*10^L
  let y' := if v.overflow=0 then
      10*(value (fun i => b.left.reverse.getD i 0) L+(18-q)/10)+d'
    else value (fun i => b.left.reverse.getD i 0) L+(18-q)/10
  have ha := scalar_core_fixed_caps e q hq hm
  have hb := scalar_core_fixed_caps v (18-q) hq' hm'
  dsimp only at ha hb
  simp only [List.length_reverse] at ha
  simp only [List.length_reverse, hlen] at hb
  have hS : 0 < S := ha.1
  have hx : x < 10^S := ha.2.1
  have hx' : x' < 10^S := hb.2.1
  have hd : d=3 ∨ d=6 := by
    dsimp only [d]
    rcases hq with rfl | rfl <;> decide
  have hd' : d'=9-d := by
    dsimp only [d,d']
    rcases hq with rfl | rfl <;> decide
  have packs : ∀ k : Nat,
      decimalLength (V ((scalarCore a).word k)) =
        2*S+(2*k+(scalarCore a).center.toList.length+e.overflow) ∧
      V ((scalarCore a).word k) =
        scalarPacked S (2*k+(scalarCore a).center.toList.length+e.overflow)
          x y d ∧
      decimalLength (V ((scalarCore b).word k)) =
        2*S+(2*k+(scalarCore b).center.toList.length+v.overflow) ∧
      V ((scalarCore b).word k) =
        scalarPacked S (2*k+(scalarCore b).center.toList.length+v.overflow)
          x' y' d' := by
    intro k
    have aa := ha.2.2.2 k
    have bb := hb.2.2.2 k
    dsimp only at aa bb
    refine ⟨aa.1, ?_, bb.1, ?_⟩
    · exact aa.2.1.trans (scalar_packed_quotient S
        (2*k+(scalarCore a).center.toList.length+e.overflow) x y d).symm
    · exact bb.2.1.trans (scalar_packed_quotient S
        (2*k+(scalarCore b).center.toList.length+v.overflow) x' y' d').symm
  have aa := ha.2.2.2 1
  have bb := hb.2.2.2 (1+e.added)
  dsimp only at aa bb
  obtain ⟨_, _, _, _, _, hyl, hyu⟩ := aa
  obtain ⟨_, _, _, _, _, hyl', hyu'⟩ := bb
  let ell := 2*1+(scalarCore a).center.toList.length+e.overflow
  have hL : 0 < ell := by dsimp only [ell]; omega
  have pa := packs 1
  have pb := packs (1+e.added)
  obtain ⟨hnum, hwidth⟩ := consecutive_motif_numeric_step e v 1
  have hell :
      2*(1+e.added)+(scalarCore b).center.toList.length+v.overflow =
        ell+v.overflow := by
    have hwa := pa.1
    have hwb := pb.2.2.1
    dsimp only [ell]
    omega
  have hstep :
      Lychrel196.step (scalarPacked S ell x y d) =
        scalarPacked S (ell+v.overflow) x' y' d' := by
    rw [pa.2.1, pb.2.2.2, hell] at hnum
    exact hnum
  have hlegal := scalar_packed_step_legal S ell x y d x' y' d'
    v.overflow hS hL hx hyl hyu hx' hyl' hyu' hd hd'
    v.start_valid hstep
  exact ⟨S, x, y, d, x', y', d', rfl, rfl, rfl, hlegal, packs⟩

end P196.OriginalMotifScalarCoreBoundary

#print axioms P196.OriginalMotifScalarCoreBoundary.consecutive_motif_numeric_step

#print axioms P196.OriginalMotifScalarCoreBoundary.scalar_core_edge_legal
