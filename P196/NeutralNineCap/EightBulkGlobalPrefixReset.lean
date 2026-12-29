import Lean.PrivateName
import P196.NeutralNineCap.EightBulkExteriorPortReset

/-! A finite source-emission prefix determines the next global carry
when its reverse scan resets both binary exterior inlets. This closes
the separate clock component of a single physical E8 interface step.
No persistence of the reset conditions is asserted. -/
namespace NeutralNineCap.EightBulkGlobalPrefixReset

open DecimalDigits FoldedDecimal
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixLift
open NeutralNineCap.EightBulkPhysicalPrefixEdge
open NeutralNineCap.EightBulkOriginalPortContinuation
open NeutralNineCap.EightBulkExteriorPortReset

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingGlobalPrefixSourceEmission" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkExteriorPortReset
    `NeutralNineCap.EightBulkExteriorPortReset.source_emission_eq))
macro "existingGlobalPrefixResetAtBinary" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkExteriorPortReset
    `NeutralNineCap.EightBulkExteriorPortReset.reset_at_binary))

/-- The next row is symmetric. Its last n coefficients therefore scan
as the reverse of its first n source emissions. Either possible carry
before this suffix is eliminated by the finite reset premise. -/
theorem source_prefix_reset_forces_next_global_carry
    (L : Nat) (q : Nat→Nat) (n b : Nat)
    (hAd : Admissible L q) (hfit : n≤L)
    (hreset : ResetsTo (cells (sourceEmission L q) 0 n).reverse b) :
    carry (nextColumns q L) (nextWidth q L)=b := by
  let Q : Nat→Nat := nextColumns q L
  let L' : Nat := nextWidth q L
  have hQ : Admissible L' Q := NormalizationBridge.admissible_next q L hAd
  have hwidth : L≤L' := by
    dsimp only [L',nextWidth]
    split <;> omega
  have hcells : cells (sourceEmission L q) 0 n=cells Q 0 n := by
    apply existingPortContinuationCellsCongr
    intro i hi
    exact existingGlobalPrefixSourceEmission L q hAd (0+i) (by omega)
  rw [hcells] at hreset
  have hb := carry_bounded Q L' hQ.2.2.1 (L'-(0+n)) (by omega)
  have he := (existingPortContinuationReverse L' Q hQ 0 n (by omega)).1
  have hr := existingGlobalPrefixResetAtBinary
    (cells Q 0 n).reverse b (carry Q (L'-(0+n))) hreset hb
  simpa only [Nat.sub_zero] using he.symm.trans hr

/-- The accepted outer-small and outer-large theorems give the
one-coefficient specialization. The neutral value9 remains excluded. -/
theorem nonneutral_leading_emission_determines_next_global_carry
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hne : sourceEmission L q 0≠9) :
    carry (nextColumns q L) (nextWidth q L)=sourceEmission L q 0/10 := by
  have hQ := NormalizationBridge.admissible_next q L hAd
  have he := existingGlobalPrefixSourceEmission L q hAd 0 hAd.1
  have ha : sourceEmission L q 0≤18 := by
    rw [he]
    exact hQ.2.2.1 0 hQ.1
  by_cases hs : sourceEmission L q 0≤8
  · have hs' : nextColumns q L 0≤8 := by
      rw [←he]
      exact hs
    rw [NormalizationBridge.outer_small_no_overflow
      (nextColumns q L) (nextWidth q L) hQ hs']
    omega
  · have hl : 10≤sourceEmission L q 0 := by omega
    have hl' : 10≤nextColumns q L 0 := by
      rw [←he]
      exact hl
    rw [OverflowNormalizationNine.outer_large_overflow
      (nextColumns q L) (nextWidth q L) hQ hl']
    omega

/-- A reset to the prescribed next E8 frame supplies the next global
clock without assuming that next-time carry as a premise. -/
theorem source_prefix_reset_forces_next_frame
    (L : Nat) (q : Nat→Nat) (n : Nat) (t : Fin 304)
    (hAd : Admissible L q) (hfit : n≤L)
    (hreset : ResetsTo (cells (sourceEmission L q) 0 n).reverse
      (rightFrameAt (next t.val)).highLeft0.length) :
    carry (nextColumns q L) (nextWidth q L)=
      (rightFrameAt (next t.val)).highLeft0.length := by
  exact source_prefix_reset_forces_next_global_carry L q n
    (rightFrameAt (next t.val)).highLeft0.length hAd hfit hreset

/-- One actual next collar, prefix edge, both incoming ports and its
global clock follow from the same original row. The three finite
reset conditions are source-emission tests. Their recurrence is a
separate obligation and is not included in this conclusion. -/
theorem original_ports_and_three_resets_force_next_interface
    (L : Nat) (q : Nat→Nat) (j : Nat) (t : Fin 304)
    (leftLength rightLength outerLength : Nat)
    (hAd : Admissible L q) (hpos : 0<j) (hfit : j+15≤L)
    (hsource : ∀ i,i<8→q (j+i)=(word t.val).getD i 0)
    (hlow : carry q j=lowIn t.val)
    (hhigh : carry q (L-(j+8))=highIn t.val)
    (hclock : carry q L=(rightFrameAt t.val).highLeft0.length)
    (hwrap : (rightFrameAt t.val).targetLeft.length=1 →
      nextColumns q L (j+8)=vPrev t.val)
    (hdelay : (rightFrameAt t.val).targetLeft.length=0 → carry q L=1 →
      extended q L (L-j)=highA t.val)
    (hleftFit : leftLength≤j+(rightFrameAt t.val).targetLeft.length)
    (hrightFit : j+(rightFrameAt t.val).targetLeft.length+8+rightLength≤L)
    (hleftReset :
      ResetsTo
        (cells (sourceEmission L q)
          (j+(rightFrameAt t.val).targetLeft.length-leftLength) leftLength)
        (lowIn (next t.val)))
    (hrightReset :
      ResetsTo
        (cells (sourceEmission L q)
          (j+(rightFrameAt t.val).targetLeft.length+8) rightLength).reverse
        (highIn (next t.val)))
    (houterFit : outerLength≤L)
    (houterReset : ResetsTo
      (cells (sourceEmission L q) 0 outerLength).reverse
      (rightFrameAt (next t.val)).highLeft0.length) :
    (∀ i,i<8 →
      nextColumns q L (j+(rightFrameAt t.val).targetLeft.length+i)=
        (word (next t.val)).getD i 0) ∧
    Step t (cells q (j+8) 7)
      (cells (nextColumns q L)
        (j+(rightFrameAt t.val).targetLeft.length+8) 7)
      (carry q (L-(j+15))) ∧
    carry (nextColumns q L) (j+(rightFrameAt t.val).targetLeft.length)=
        lowIn (next t.val) ∧
    carry (nextColumns q L)
        (nextWidth q L-(j+(rightFrameAt t.val).targetLeft.length+8))=
      highIn (next t.val) ∧
    carry (nextColumns q L) (nextWidth q L)=
      (rightFrameAt (next t.val)).highLeft0.length := by
  obtain ⟨hc,hs,hl,hr⟩ :=
    original_ports_and_exterior_resets_force_next_interface
      L q j t leftLength rightLength hAd hpos hfit hsource hlow hhigh
      hclock hwrap hdelay hleftFit hrightFit hleftReset hrightReset
  exact ⟨hc,hs,hl,hr,source_prefix_reset_forces_next_frame
    L q outerLength t hAd houterFit houterReset⟩

end NeutralNineCap.EightBulkGlobalPrefixReset
