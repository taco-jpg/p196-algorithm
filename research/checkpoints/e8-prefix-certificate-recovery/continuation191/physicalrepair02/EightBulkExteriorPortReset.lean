import P196.NeutralNineCap.EightBulkOriginalPortContinuation

/-! Finite source-side reset conditions for the next E8 incoming ports.
Both exterior scans are computed from the same original row. A reset
condition quantifies over the two possible exterior carry bits, so it
does not prescribe an independently chosen actual next-time carry. -/
namespace NeutralNineCap.EightBulkExteriorPortReset

open DecimalDigits FoldedDecimal
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixLift
open NeutralNineCap.EightBulkPhysicalPrefixEdge
open NeutralNineCap.EightBulkOriginalPortContinuation

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Source-side physical emission at an original position i<L.
In the growth branch, the delayed high digit is the actual extended
digit at L-i, including the appended overflow when i=0. -/
def sourceEmission (L : Nat) (q : Nat→Nat) (i : Nat) : Nat :=
  output q i+
    (if carry q L=0 then (q i+carry q (L-(i+1)))%10
     else extended q L (L-i))

/-- The finite strip sends either binary exterior inlet to the same
specified port. No actual exterior inlet is an argument. -/
def ResetsTo (A : List Nat) (b : Nat) : Prop :=
  exitCarry A 0=b ∧ exitCarry A 1=b

private theorem source_emission_eq (L : Nat) (q : Nat→Nat)
    (hAd : Admissible L q) (i : Nat) (hi : i<L) :
    sourceEmission L q i=nextColumns q L i := by
  by_cases hg : carry q L=0
  · have he := FoldedDecimal.folded_emission_no_overflow q L i hi
      hAd.2.2.2.1 hg
    have hidx : L-1-i=L-(i+1) := by omega
    simpa only [sourceEmission,output,hg,ite_true,hidx] using he.symm
  · have hb := carry_bounded q L hAd.2.2.1 L (by omega)
    have hg1 : carry q L=1 := by omega
    have he := FoldedDecimal.folded_emission_overflow q L i hi hg1
    simpa only [sourceEmission,output,hg,ite_false] using he.symm

private theorem actual_forward_exit (q : Nat→Nat) (s n : Nat) :
    exitCarry (cells q s n) (carry q s)=carry q (s+n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change exitCarry (cells q (s+1) n) (carry q (s+1))=
      carry q (s+(n+1))
    have hidx : s+1+n=s+(n+1) := by omega
    simpa only [hidx] using ih (s+1)

private theorem reset_at_binary (A : List Nat) (b c : Nat)
    (hreset : ResetsTo A b) (hc : c≤1) : exitCarry A c=b := by
  have hcases : c=0 ∨ c=1 := by omega
  rcases hcases with h0|h1
  · simpa only [h0] using hreset.1
  · simpa only [h1] using hreset.2

/-- A single exterior coefficient below9 or above9 is already a reset.
Exactly9 is intentionally not covered, because it preserves the inlet. -/
theorem single_coefficient_resets (a b : Nat) (ha : a≤18) (hb : b≤1)
    (hz : b=0→a≤8) (ho : b=1→10≤a) :
    ResetsTo [a] b := by
  have hcases : b=0 ∨ b=1 := by omega
  rcases hcases with h0|h1
  · have ha0 := hz h0
    subst b
    constructor
    · change (a+0)/10=0
      omega
    · change (a+1)/10=0
      omega
  · have ha1 := ho h1
    subst b
    constructor
    · change (a+0)/10=1
      omega
    · change (a+1)/10=1
      omega

/-- Both actual next-time incoming ports follow from two finite
source-emission reset strips outside the shifted eight-cell collar.
The reverse strip is traversed in reverse physical order. The
unknown carry before either strip is eliminated by ResetsTo. -/
theorem exterior_resets_force_next_ports
    (L : Nat) (q : Nat→Nat) (j : Nat) (t : Fin 304)
    (leftLength rightLength : Nat) (hAd : Admissible L q)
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
        (highIn (next t.val))) :
    carry (nextColumns q L) (j+(rightFrameAt t.val).targetLeft.length)=
        lowIn (next t.val) ∧
    carry (nextColumns q L)
        (nextWidth q L-(j+(rightFrameAt t.val).targetLeft.length+8))=
      highIn (next t.val) := by
  let J : Nat := j+(rightFrameAt t.val).targetLeft.length
  let Q : Nat→Nat := nextColumns q L
  let L' : Nat := nextWidth q L
  change leftLength≤J at hleftFit
  change J+8+rightLength≤L at hrightFit
  change ResetsTo (cells (sourceEmission L q) (J-leftLength) leftLength)
    (lowIn (next t.val)) at hleftReset
  change ResetsTo (cells (sourceEmission L q) (J+8) rightLength).reverse
    (highIn (next t.val)) at hrightReset
  change carry Q J=lowIn (next t.val) ∧
    carry Q (L'-(J+8))=highIn (next t.val)
  have hQ : Admissible L' Q := NormalizationBridge.admissible_next q L hAd
  have hwidth : L≤L' := by
    dsimp only [L',nextWidth]
    split <;> omega
  have hleftCells :
      cells (sourceEmission L q) (J-leftLength) leftLength=
        cells Q (J-leftLength) leftLength := by
    apply existingPortContinuationCellsCongr
    intro i hi
    exact source_emission_eq L q hAd (J-leftLength+i) (by omega)
  have hrightCells :
      cells (sourceEmission L q) (J+8) rightLength=
        cells Q (J+8) rightLength := by
    apply existingPortContinuationCellsCongr
    intro i hi
    exact source_emission_eq L q hAd (J+8+i) (by omega)
  rw [hleftCells] at hleftReset
  rw [hrightCells] at hrightReset
  constructor
  · have hb := carry_bounded Q L' hQ.2.2.1 (J-leftLength) (by omega)
    have he := actual_forward_exit Q (J-leftLength) leftLength
    have hsum : J-leftLength+leftLength=J := by omega
    rw [hsum] at he
    exact he.symm.trans (reset_at_binary _ _ _ hleftReset hb)
  · have hb := carry_bounded Q L' hQ.2.2.1
      (L'-(J+8+rightLength)) (by omega)
    have he := (existingPortContinuationReverse L' Q hQ (J+8)
      rightLength (by omega)).1
    exact he.symm.trans (reset_at_binary _ _ _ hrightReset hb)

/-- A derived next collar, its actual physical prefix edge and both
next incoming ports. Only source-side emissions and finite exterior
reset conditions are added; the next global overflow and further
reset conditions are deliberately not inferred. -/
theorem original_ports_and_exterior_resets_force_next_interface
    (L : Nat) (q : Nat→Nat) (j : Nat) (t : Fin 304)
    (leftLength rightLength : Nat)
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
        (highIn (next t.val))) :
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
      highIn (next t.val) := by
  refine ⟨original_ports_and_boundary_digits_force_next_collar L q j t hAd
    (by omega) hsource hlow hhigh hclock hwrap hdelay,?_,?_⟩
  · exact original_ports_and_boundary_digits_force_prefix_step L q j t hAd
      hpos hfit hsource hlow hhigh hclock hwrap hdelay
  · exact exterior_resets_force_next_ports L q j t leftLength rightLength
      hAd hleftFit hrightFit hleftReset hrightReset

end NeutralNineCap.EightBulkExteriorPortReset
