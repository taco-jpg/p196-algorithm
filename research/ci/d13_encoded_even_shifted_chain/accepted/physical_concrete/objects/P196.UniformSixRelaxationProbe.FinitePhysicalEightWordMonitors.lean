import P196.UniformSixRelaxationProbe.FinitePrefixMonitor
import P196.UniformSixRelaxationProbe.LinkedEightRowLowTwo
import P196.UniformSixRelaxationProbe.EvenElevenTwoFourSixFreeInlets

/-! Physical necessity for the two new eight-word prefix monitors.

The token stream is tied explicitly to one actual finite field stream in
coefficient, inlet, and absolute parity. Variant false is the LowTwo word
[11,8,17,16,14,9,0,0], with only its third low inlet fixed to zero.
Variant true is [11,2,4,6,14,9,0,0], with every inlet unrestricted.
Both patterns start only at an actual even time.

The encoded-family result derives finite admissibility. It still requires
the concrete decoder, reset, transition, and rejection identities. It asserts
no table entry, successor completeness, base membership, physical witness,
inherited monitor identity, or resolution of P196. -/

namespace UniformSixRelaxationProbe.FinitePhysicalEightWordMonitors

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

universe u

/-- The two exact coefficient words; only positions below eight are used. -/
def wordValue : Bool → Nat → Nat
  | _, 0 => 11
  | false, 1 => 8
  | true, 1 => 2
  | false, 2 => 17
  | true, 2 => 4
  | false, 3 => 16
  | true, 3 => 6
  | _, 4 => 14
  | _, 5 => 9
  | _, _ => 0

/-- Absolute even parity belongs to the first token. Only the LowTwo
variant has an inlet condition, at index two. -/
def token {α : Type u} (variant : Bool) (d : Fin 3)
    (phase : α → Nat) (coefficient low : α → Fin 3 → Nat)
    (j : Nat) (x : α) : Prop :=
  coefficient x d=wordValue variant j ∧
    (j=0 → phase x%2=0) ∧
    (variant=false ∧ j=2 → low x d=0)

/-- Every fully contained matching window contradicts its SAME actual
physical eight-row exclusion. No pointwise monitor premise is used. -/
theorem fields_no_eight_word {α : Type u} {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (s K n : Nat)
    (ht : s+n≤T) (hK : K+5<M)
    (ho : ∀ u, s≤u → u<s+n → origin u+4≤K)
    (a : Nat → α) (phase : α → Nat)
    (coefficient low : α → Fin 3 → Nat)
    (hphase : ∀ j, j<n → phase (a j)%2=(s+j)%2)
    (hcolumn : ∀ j, j<n → ∀ d : Fin 3,
      coefficient (a j) d=Fields.column E (s+j) (K+d.val))
    (hinlet : ∀ j, j<n → ∀ d : Fin 3,
      low (a j) d=Fields.inlet E (s+j) (K+d.val))
    (variant : Bool) (d : Fin 3) :
    FinitePrefixMonitor.NoWord 8
      (token variant d phase coefficient low) a n := by
  intro k hspan hmatch
  let c := K+d.val+1
  have hcol : c-1=K+d.val := by dsimp [c]
  have hc : c+2<M := by
    have hd := d.isLt
    dsimp [c]
    omega
  have ht' : s+k+7≤T := by omega
  have ho' : ∀ u, s+k≤u → u≤s+k+7 → origin u+5≤c := by
    intro u hku huk
    have hu := ho u (by omega) (by omega)
    dsimp [c]
    omega
  have hzero : phase (a k)%2=0 := by
    have hp := (hmatch 0 (by decide)).2.1 rfl
    simpa only [Nat.add_zero] using hp
  have heven : (s+k)%2=0 :=
    (hphase k (by omega)).symm.trans hzero
  have w (j : Nat) (hj : j<8) :
      Fields.column E (s+k+j) (c-1)=wordValue variant j := by
    have hw := (hmatch j hj).1
    rw [hcolumn (k+j) (by omega) d] at hw
    simpa only [hcol,Nat.add_assoc] using hw
  cases variant with
  | false =>
    have low2 : Fields.inlet E (s+k+2) (c-1)=0 := by
      have hl := (hmatch 2 (by decide)).2.2 ⟨rfl,rfl⟩
      rw [hinlet (k+2) (by omega) d] at hl
      simpa only [hcol,Nat.add_assoc] using hl
    have values :
        Fields.column E (s+k) (c-1)=11 ∧
        Fields.column E (s+k+1) (c-1)=8 ∧
        Fields.column E (s+k+2) (c-1)=17 ∧
        Fields.column E (s+k+3) (c-1)=16 ∧
        Fields.column E (s+k+4) (c-1)=14 ∧
        Fields.column E (s+k+5) (c-1)=9 ∧
        Fields.column E (s+k+6) (c-1)=0 ∧
        Fields.column E (s+k+7) (c-1)=0 :=
      ⟨by simpa only [Nat.add_zero,wordValue] using w 0 (by decide),
       by simpa only [wordValue] using w 1 (by decide),
       by simpa only [wordValue] using w 2 (by decide),
       by simpa only [wordValue] using w 3 (by decide),
       by simpa only [wordValue] using w 4 (by decide),
       by simpa only [wordValue] using w 5 (by decide),
       by simpa only [wordValue] using w 6 (by decide),
       by simpa only [wordValue] using w 7 (by decide)⟩
    exact LinkedEightRowLowTwo.no_eight_row_low_two
      E h (s+k) c ht' hc heven ho' values low2
  | true =>
    exact
      EvenElevenTwoFourSixFreeInlets.no_even_eleven_two_four_six_fourteen_nine_zero_zero
        E h (s+k) c ht' hc heven ho'
        (by simpa only [Nat.add_zero,wordValue] using w 0 (by decide))
        (by simpa only [wordValue] using w 1 (by decide))
        (by simpa only [wordValue] using w 2 (by decide))
        (by simpa only [wordValue] using w 3 (by decide))
        (by simpa only [wordValue] using w 4 (by decide))
        (by simpa only [wordValue] using w 5 (by decide))
        (by simpa only [wordValue] using w 6 (by decide))
        (by simpa only [wordValue] using w 7 (by decide))

/-- A finite encoded family of these exact physical words is admissible at
every consumed observation. All bit-decoder and transition identities remain
explicit inputs; there is no actual-window or pointwise admissibility input. -/
theorem fields_family_monitorOK {α : Type u} {M T qCount pCount : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (s K n : Nat)
    (ht : s+n≤T) (hK : K+5<M)
    (ho : ∀ u, s≤u → u<s+n → origin u+4≤K)
    (a : Nat → α) (phase : α → Nat)
    (coefficient low : α → Fin 3 → Nat)
    (hphase : ∀ j, j<n → phase (a j)%2=(s+j)%2)
    (hcolumn : ∀ j, j<n → ∀ d : Fin 3,
      coefficient (a j) d=Fields.column E (s+j) (K+d.val))
    (hinlet : ∀ j, j<n → ∀ d : Fin 3,
      low (a j) d=Fields.inlet E (s+j) (K+d.val))
    (variant : Fin pCount → Bool) (columnIndex : Fin pCount → Fin 3)
    (delta : Fin qCount → α → Fin qCount) (seed : Fin qCount)
    (decode : Fin qCount → Fin pCount → Nat → Prop)
    (monitorOK : Fin qCount → α → Prop)
    (hseed : ∀ i, decode seed i=FinitePrefixMonitor.empty)
    (hstep : ∀ q x i,
      decode (delta q x) i=FinitePrefixMonitor.step 8
        (token (variant i) (columnIndex i) phase coefficient low) (decode q i) x)
    (hallow : ∀ q x, monitorOK q x ↔ ∀ i,
      ¬FinitePrefixMonitor.hit 8
        (token (variant i) (columnIndex i) phase coefficient low) (decode q i) x) :
    ∀ t, t<n →
      monitorOK (FinitePrefixMonitor.encodedScan delta seed a t) (a t) := by
  apply FinitePrefixMonitor.encoded_family_monitorOK
    (fun _ => 8)
    (fun i => token (variant i) (columnIndex i) phase coefficient low)
    delta seed decode monitorOK a n
    (fun _ => (by decide : 2 ≤ (8 : Nat))) hseed hstep hallow
  intro i
  exact fields_no_eight_word E h s K n ht hK ho a phase coefficient low
    hphase hcolumn hinlet (variant i) (columnIndex i)

/-- The same finite monitor necessity for the genuine First228 stream.
The caller must still provide the exact encoding of its actual rows. -/
theorem first228_family_monitorOK {α : Type u} {qCount pCount : Nat}
    (Q : Nat → List Nat) (hQ : First228 Q) (s K n : Nat)
    (hK : K+5<(Q 0).length)
    (ho : ∀ u, s≤u → u<s+n → origin u+4≤K)
    (a : Nat → α) (phase : α → Nat)
    (coefficient low : α → Fin 3 → Nat)
    (hphase : ∀ j, j<n → phase (a j)%2=(s+j)%2)
    (hcolumn : ∀ j, j<n → ∀ d : Fin 3,
      coefficient (a j) d=Fields.column (edge228 Q) (s+j) (K+d.val))
    (hinlet : ∀ j, j<n → ∀ d : Fin 3,
      low (a j) d=Fields.inlet (edge228 Q) (s+j) (K+d.val))
    (variant : Fin pCount → Bool) (columnIndex : Fin pCount → Fin 3)
    (delta : Fin qCount → α → Fin qCount) (seed : Fin qCount)
    (decode : Fin qCount → Fin pCount → Nat → Prop)
    (monitorOK : Fin qCount → α → Prop)
    (hseed : ∀ i, decode seed i=FinitePrefixMonitor.empty)
    (hstep : ∀ q x i,
      decode (delta q x) i=FinitePrefixMonitor.step 8
        (token (variant i) (columnIndex i) phase coefficient low) (decode q i) x)
    (hallow : ∀ q x, monitorOK q x ↔ ∀ i,
      ¬FinitePrefixMonitor.hit 8
        (token (variant i) (columnIndex i) phase coefficient low) (decode q i) x) :
    ∀ t, t<n →
      monitorOK (FinitePrefixMonitor.encodedScan delta seed a t) (a t) := by
  exact fields_family_monitorOK (edge228 Q)
    (First228Fields.first228_column_laws Q hQ (s+n)) s K n
    (Nat.le_refl _) hK ho a phase coefficient low hphase hcolumn hinlet
    variant columnIndex delta seed decode monitorOK hseed hstep hallow

#print axioms fields_no_eight_word
#print axioms fields_family_monitorOK
#print axioms first228_family_monitorOK

end UniformSixRelaxationProbe.FinitePhysicalEightWordMonitors
