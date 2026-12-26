import P196.UniformSixRelaxationProbe.FiniteInheritedEightAdmission

/-! A finite carrier for the eight exact inherited component codes.
The mixed-radix orientation is first component least significant. Each digit
is one unchanged three-column code. Encoding is a retraction onto the full
typed tuple, not a physical or retained-table existence assertion.
The scan transport below connects the tuple admission theorem directly to
the Fin-valued carrier required by FiniteRetainedHistoryFold. -/
namespace UniformSixRelaxationProbe.FiniteInheritedEightEncoding
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

abbrev Observation := FiniteInheritedEightAdmission.Observation
abbrev State := FiniteInheritedEightAdmission.State
abbrev Column := FiniteInheritedEightAdmission.Column

def carrierCount : Nat := 273864006404871618662823870484979908608
abbrev Code := Fin carrierCount

def encode (q : State) : Code :=
  ⟨1*q.first.val +
    512*q.second.val +
    262144*q.twelve.val +
    452984832*q.binary.val +
    330225942528*q.triple.val +
    692533995824480256*q.ninth.val +
    47590573814949492091483324416*q.high.val +
    99804667057168957238638436765663232*q.fourteen.val,by
    have h_first := q.first.isLt
    have h_second := q.second.isLt
    have h_twelve := q.twelve.isLt
    have h_binary := q.binary.isLt
    have h_triple := q.triple.isLt
    have h_ninth := q.ninth.isLt
    have h_high := q.high.isLt
    have h_fourteen := q.fourteen.isLt
    change _ < 273864006404871618662823870484979908608
    omega⟩

def decode (q : Code) : State :=
  ⟨⟨(q.val/1)%512,Nat.mod_lt _ (by decide)⟩,
    ⟨(q.val/512)%512,Nat.mod_lt _ (by decide)⟩,
    ⟨(q.val/262144)%1728,Nat.mod_lt _ (by decide)⟩,
    ⟨(q.val/452984832)%729,Nat.mod_lt _ (by decide)⟩,
    ⟨(q.val/330225942528)%2097152,Nat.mod_lt _ (by decide)⟩,
    ⟨(q.val/692533995824480256)%68719476736,Nat.mod_lt _ (by decide)⟩,
    ⟨(q.val/47590573814949492091483324416)%2097152,Nat.mod_lt _ (by decide)⟩,
    ⟨q.val/99804667057168957238638436765663232,by have hq := q.isLt; change q.val<273864006404871618662823870484979908608 at hq; omega⟩⟩

private theorem state_ext {a b : State}
    (h_first : a.first=b.first)
    (h_second : a.second=b.second)
    (h_twelve : a.twelve=b.twelve)
    (h_binary : a.binary=b.binary)
    (h_triple : a.triple=b.triple)
    (h_ninth : a.ninth=b.ninth)
    (h_high : a.high=b.high)
    (h_fourteen : a.fourteen=b.fourteen) : a=b := by
  cases a
  cases b
  cases h_first
  cases h_second
  cases h_twelve
  cases h_binary
  cases h_triple
  cases h_ninth
  cases h_high
  cases h_fourteen
  rfl

/-- Every original component, including all three columns, survives packing. -/
theorem decode_encode (q : State) : decode (encode q)=q := by
  have h_first := q.first.isLt
  have h_second := q.second.isLt
  have h_twelve := q.twelve.isLt
  have h_binary := q.binary.isLt
  have h_triple := q.triple.isLt
  have h_ninth := q.ninth.isLt
  have h_high := q.high.isLt
  have h_fourteen := q.fourteen.isLt
  apply state_ext
  · apply Fin.eq_of_val_eq
    dsimp [decode,encode]
    omega
  · apply Fin.eq_of_val_eq
    dsimp [decode,encode]
    omega
  · apply Fin.eq_of_val_eq
    dsimp [decode,encode]
    omega
  · apply Fin.eq_of_val_eq
    dsimp [decode,encode]
    omega
  · apply Fin.eq_of_val_eq
    dsimp [decode,encode]
    omega
  · apply Fin.eq_of_val_eq
    dsimp [decode,encode]
    omega
  · apply Fin.eq_of_val_eq
    dsimp [decode,encode]
    omega
  · apply Fin.eq_of_val_eq
    dsimp [decode,encode]
    omega

def reset : Code := encode FiniteInheritedEightAdmission.reset

def delta (q : Code) (x : Observation) : Code :=
  encode (FiniteInheritedEightAdmission.step (decode q) x)

def Allowed (q : Code) (x : Observation) : Prop :=
  FiniteInheritedEightAdmission.Allowed (decode q) x

/-- This induction transports the new finite representation only.
All forbidden-word and physical scan arguments are reused. -/
theorem decoded_scan (a : Nat → Observation) (t : Nat) :
    decode (FinitePrefixMonitor.encodedScan delta reset a t)=
      FiniteInheritedEightAdmission.stateAt a t := by
  induction t with
  | zero =>
    change decode (encode FiniteInheritedEightAdmission.reset)=FiniteInheritedEightAdmission.stateAt a 0
    rw [decode_encode,FiniteInheritedEightAdmission.stateAt_zero]
  | succ t ih =>
    change decode (encode (FiniteInheritedEightAdmission.step
      (decode (FinitePrefixMonitor.encodedScan delta reset a t)) (a t)))=
        FiniteInheritedEightAdmission.stateAt a (t+1)
    rw [decode_encode,ih,FiniteInheritedEightAdmission.stateAt_step]

/-- Exact reset after the first five supplied observations. Later positions
continue the same full scan and are not substituted by this initial state. -/
theorem decoded_seed_after_five (a : Nat → Observation) :
    decode (FinitePrefixMonitor.encodedScan delta reset a 5)=
      FiniteInheritedEightAdmission.step
        (FiniteInheritedEightAdmission.step
          (FiniteInheritedEightAdmission.step
            (FiniteInheritedEightAdmission.step
              (FiniteInheritedEightAdmission.step FiniteInheritedEightAdmission.reset (a 0)) (a 1))
            (a 2)) (a 3)) (a 4) := by
  rw [decoded_scan,FiniteInheritedEightAdmission.stateAt_five]

theorem fields_encoded_admitted {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (s K n : Nat)
    (ht : s+n≤T) (hK : K+5<M)
    (ho : ∀ u, s≤u → u<s+n → origin u+6≤K)
    (a : Nat → Observation)
    (hphase : ∀ j, j<n → (a j).phase.val%2=(s+j)%2)
    (hcolumn : ∀ j, j<n → ∀ d : Column,
      ((a j).value d).val=Fields.column E (s+j) (K+d.val))
    (hinlet : ∀ j, j<n → ∀ d : Column,
      ((a j).low d).val=Fields.inlet E (s+j) (K+d.val)) :
    ∀ t, t<n →
      Allowed (FinitePrefixMonitor.encodedScan delta reset a t) (a t) := by
  intro t ht'
  unfold Allowed
  rw [decoded_scan]
  exact FiniteInheritedEightAdmission.fields_all_admitted E h s K n ht hK ho
    a hphase hcolumn hinlet t ht'

theorem first228_encoded_admitted
    (Q : Nat → List Nat) (hQ : First228 Q) (s K n : Nat)
    (hK : K+5<(Q 0).length)
    (ho : ∀ u, s≤u → u<s+n → origin u+6≤K)
    (a : Nat → Observation)
    (hphase : ∀ j, j<n → (a j).phase.val%2=(s+j)%2)
    (hcolumn : ∀ j, j<n → ∀ d : Column,
      ((a j).value d).val=Fields.column (edge228 Q) (s+j) (K+d.val))
    (hinlet : ∀ j, j<n → ∀ d : Column,
      ((a j).low d).val=Fields.inlet (edge228 Q) (s+j) (K+d.val)) :
    ∀ t, t<n →
      Allowed (FinitePrefixMonitor.encodedScan delta reset a t) (a t) := by
  exact fields_encoded_admitted (edge228 Q)
    (First228Fields.first228_column_laws Q hQ (s+n)) s K n
    (Nat.le_refl _) hK ho a hphase hcolumn hinlet

#print axioms decode_encode
#print axioms decoded_scan
#print axioms decoded_seed_after_five
#print axioms fields_encoded_admitted
#print axioms first228_encoded_admitted
end UniformSixRelaxationProbe.FiniteInheritedEightEncoding
