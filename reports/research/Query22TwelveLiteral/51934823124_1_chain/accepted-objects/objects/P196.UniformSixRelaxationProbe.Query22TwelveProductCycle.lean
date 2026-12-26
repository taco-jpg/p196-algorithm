import P196.UniformSixRelaxationProbe.SeventeenEightTwelveProductCycle
import P196.UniformSixRelaxationProbe.FiniteSeventeenEightSixteenTwelveMonitor

/-! One exact returned Query22 literal, rotated to phase0 using only its saved rows.
Result SHA256: 2bc37f5a93edf9ee8e1f84f6aa38a35c4fffcb50a677382d1168a62725bf7d02.
The entire accepted SeventeenEightTwelveProductCycle.Certificate is retained.
Every twenty-one-value hidden witness is an exact original Query11 cache lookup.
All eleven monitor streams preserve their saved states across every closing seam.
The inherited eight-eight overlap state10={1,2} remains unchanged.
The inherited seventh monitor retains overlap18={1,12} in Fin6859.
The eighth monitor uses Fin19 with spare18 empty, also packed in Fin6859.
The ninth sparse monitor uses Fin14 with states8..13 empty, packed in Fin2744.
Only sparse inlet offsets2 and6 are fixed; the target7 inlet remains free.
The tenth monitor uses Fin12, packed in Fin1728; states3 and5 also retain length1.
Its source inlets0..10 and every offset parity remain fixed; target11 is free.
The eleventh monitor is FiniteSeventeenEightSixteenTwelveMonitor with the same
Fin12 carrier and overlap3/5 convention, independently preserving its saved seam.
Original offsets/IDs, inherited contexts and original five-row labels are retained.
No graph coverage, physical realization, hidden period or minimal period is claimed.
-/
namespace UniformSixRelaxationProbe.Query22TwelveProductCycle
open StationaryTripleCycle
open IntervalProductTwelveCycle (Column phase6 A L H FourSupport SixSupport)

abbrev period : Nat := 12
abbrev Index := Fin period

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def cycle (t : Nat) : Row :=
  [⟨17,15,11,0,0⟩,
   ⟨8,14,8,9,0⟩,
   ⟨17,8,17,13,0⟩,
   ⟨12,16,16,2,0⟩,
   ⟨5,14,14,13,0⟩,
   ⟨9,10,10,9,1⟩,
   ⟨0,2,2,0,0⟩,
   ⟨0,2,4,0,0⟩,
   ⟨0,4,8,8,0⟩,
   ⟨8,4,12,18,0⟩,
   ⟨17,9,5,0,0⟩,
   ⟨8,7,15,18,0⟩].getD (t%period) ⟨0,0,0,0,0⟩
def recordedInlet (t : Nat) : Nat :=
  [0,0,1,0,1,1,0,0,0,1,0,1].getD (t%period) 0

def window (t : Nat) : Nat → Row := fun i => cycle (t+i)

abbrev GapSupport := ElevenSixteenHighTailProductCycle.GapSupport
abbrev LocalChecks := ElevenSixteenHighTailProductCycle.LocalChecks
abbrev BaseCertificate := ElevenSixteenHighTailProductCycle.BaseCertificate
abbrev NoZero := ElevenSixteenHighTailProductCycle.NoZero
abbrev NoEleven := ElevenSixteenHighTailProductCycle.NoEleven
abbrev NinthChecks := ElevenSixteenHighTailProductCycle.NinthChecks
abbrev NoSixteen := ElevenSixteenHighTailProductCycle.NoSixteen
abbrev NoHighTail := ElevenSixteenHighTailProductCycle.NoHighTail

abbrev LinkedSupport := LinkedSixProductCycle.LinkedSupport
abbrev InheritedCertificate := LinkedSixProductCycle.Certificate

abbrev NoEightWords := TwoEightWordsProductCycle.NoEightWords
abbrev OldCertificate := SeventeenEightTwelveProductCycle.Certificate
abbrev NoTenRowGap := TenRowGapProductCycle.NoTenRowGap

abbrev NoSeventeenTenRowGap := SeventeenTenRowGapProductCycle.NoSeventeenTenRowGap

abbrev NoEightEightTenRowGap := EightEightTenRowGapProductCycle.NoEightEightTenRowGap

abbrev NoSeventeenTwelveLowOne := SeventeenTwelveLowOneProductCycle.NoSeventeenTwelveLowOne

abbrev NoSeventeenSixteenFourteenTwelve :=
  SeventeenSixteenFourteenTwelveProductCycle.NoSeventeenSixteenFourteenTwelve

abbrev NoFourSixEighteen := FourSixEighteenProductCycle.NoFourSixEighteen

abbrev NoThirteenSixEighteen := ThirteenSixEighteenProductCycle.NoThirteenSixEighteen

abbrev NoSeventeenSixteenFourteenSparse :=
  SeventeenSixteenFourteenSparseProductCycle.NoSeventeenSixteenFourteenSparse

/-- Exact new twelve-row word at every even start and observed column.
Every source inlet0..10 is fixed; the terminal inlet11 remains free. -/
def NoSeventeenEightTwelve (p : Phase) (W : Nat → Row) : Prop :=
  p.val%2=0 → ∀ c : Column,
    ¬(∀ j : Fin 12,
      A W c j.val=FiniteSeventeenEightTwelveMonitor.wordValue j.val ∧
      (j.val<11 → L W c j.val=FiniteSeventeenEightTwelveMonitor.lowValue j.val))

def NoSeventeenEightSixteenTwelve (p : Phase) (W : Nat → Row) : Prop :=
  p.val%2=0 → ∀ c : Column,
    ¬(∀ j : Fin 12,
      A W c j.val=FiniteSeventeenEightSixteenTwelveMonitor.wordValue j.val ∧
      (j.val<11 → L W c j.val=FiniteSeventeenEightSixteenTwelveMonitor.lowValue j.val))

def Certificate (p : Phase) (W : Nat → Row) : Prop :=
  OldCertificate p W ∧ NoSeventeenEightSixteenTwelve p W

/-- Exact cached order: v0,k0,...,v4,k4,v5,n0,j0,...,n4,j4. -/
def linkedWitnessData : List (List Nat) :=
  [[0,0,6,1,13,0,6,0,13,0,10,6,0,11,0,2,0,3,0,6,0],
   [17,0,8,0,17,0,12,0,5,0,14,0,0,2,0,4,0,4,0,9,0],
   [15,0,14,0,8,1,16,1,14,0,5,8,0,8,0,17,0,9,1,0,0],
   [13,0,6,0,13,0,9,1,0,0,0,2,0,2,1,5,0,9,1,0,0],
   [17,0,12,0,5,1,9,1,0,0,0,4,0,6,0,13,0,9,1,0,0],
   [8,0,16,1,14,0,10,1,2,0,2,8,0,12,0,5,0,9,1,0,0],
   [13,0,9,1,0,0,4,0,8,0,16,5,0,11,1,4,0,4,0,8,0],
   [5,0,9,1,0,0,0,0,0,0,0,4,0,9,1,0,0,0,0,0,0],
   [14,0,10,1,2,0,2,0,4,0,4,5,0,9,1,0,0,0,0,0,0],
   [0,0,4,0,8,1,10,0,0,0,3,4,0,5,1,11,0,1,0,3,0],
   [0,0,0,0,0,0,8,1,17,0,7,0,0,4,0,8,0,9,1,9,0],
   [2,0,2,0,4,0,4,0,9,1,9,0,0,0,0,0,0,4,1,9,1],
   [8,0,10,0,0,1,10,0,0,0,1,2,0,4,0,9,1,0,0,1,0],
   [0,0,8,1,17,0,8,1,17,0,7,8,0,10,0,0,0,9,1,9,0],
   [4,0,4,0,9,1,7,0,15,1,11,0,0,8,1,17,0,7,0,14,0],
   [0,1,10,0,0,0,6,1,13,0,3,9,1,2,1,6,0,9,1,9,0],
   [17,0,8,1,17,0,8,0,17,0,10,0,1,10,0,0,0,1,0,2,0],
   [9,1,7,0,15,1,14,0,8,0,17,17,0,8,1,17,0,9,0,9,0]]

def linkedWitnessRow (p : Index) (c : Column) : List Nat :=
  linkedWitnessData.getD ((p.val/2)*3+c.val) []
def linkedValue (p : Index) (c : Column) (i : Nat) : Nat :=
  (linkedWitnessRow p c).getD i 0

/-- Closed checks at supplied values; no existential decision procedure. -/
def LinkedWitnessFacts (p : Index) (c : Column) : Prop :=
  let W := window p.val
  let a := A W c
  let l := L W c
  let h := H (phase6 p.val) W c
  let w := linkedValue p c
  SharedPredecessorSixLinked.WitnessBounds
    (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)
    (w 6) (w 7) (w 8) (w 9) (w 10)
    (w 11) (w 12) (w 13) (w 14) (w 15)
    (w 16) (w 17) (w 18) (w 19) (w 20) ∧
  SharedPredecessorSixLinked.WitnessBody
    (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
    (l 0) (l 1) (l 2) (l 3) (l 4)
    (h 0) (h 1) (h 2) (h 3) (h 4)
    (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)
    (w 6) (w 7) (w 8) (w 9) (w 10)
    (w 11) (w 12) (w 13) (w 14) (w 15)
    (w 16) (w 17) (w 18) (w 19) (w 20)

instance (p : Index) (c : Column) : Decidable (LinkedWitnessFacts p c) := by
  dsimp only [LinkedWitnessFacts,SharedPredecessorSixLinked.WitnessBounds,
    SharedPredecessorSixWithGap.WitnessBounds]
  infer_instance

private theorem literal_local_checks (p : Index) :
    LocalChecks (phase6 p.val) (window p.val) := by
  have checks : ∀ q : Index, LocalChecks (phase6 q.val) (window q.val) := by
    decide +kernel
  exact checks p

private theorem literal_linked_witness_facts (p : Index) (c : Column)
    (he : p.val%2=0) : LinkedWitnessFacts p c := by
  have checks : ∀ q : Index, ∀ d : Column,
      q.val%2=0 → LinkedWitnessFacts q d := by
    decide +kernel
  exact checks p c he

private theorem literal_linked_support (p : Index) (c : Column)
    (he : p.val%2=0) : LinkedSupport (phase6 p.val) (window p.val) c := by
  have hf := literal_linked_witness_facts p c he
  dsimp only [LinkedWitnessFacts] at hf
  rcases hf with ⟨hb,hbody⟩
  rcases hb with ⟨hv,hv5,hn⟩
  rcases hv with ⟨hv0,hk0,hv1,hk1,hv2,hk2,hv3,hk3,hv4,hk4⟩
  rcases hn with ⟨hn0,hj0,hn1,hj1,hn2,hj2,hn3,hj3,hn4,hj4⟩
  exact ⟨linkedValue p c 0,hv0,linkedValue p c 1,hk0,
    linkedValue p c 2,hv1,linkedValue p c 3,hk1,
    linkedValue p c 4,hv2,linkedValue p c 5,hk2,
    linkedValue p c 6,hv3,linkedValue p c 7,hk3,
    linkedValue p c 8,hv4,linkedValue p c 9,hk4,
    linkedValue p c 10,hv5,
    linkedValue p c 11,hn0,linkedValue p c 12,hj0,
    linkedValue p c 13,hn1,linkedValue p c 14,hj1,
    linkedValue p c 15,hn2,linkedValue p c 16,hj2,
    linkedValue p c 17,hn3,linkedValue p c 18,hj3,
    linkedValue p c 19,hn4,linkedValue p c 20,hj4,hbody⟩

/-- The same linked witness supplies the older outer body and gap guard. -/
private theorem literal_gap_support (p : Index) (c : Column)
    (he : p.val%2=0) : GapSupport (phase6 p.val) (window p.val) c := by
  exact SharedPredecessorSixLinked.supported_implies_outer
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (literal_linked_support p c he)

private theorem literal_six_support (p : Index) (c : Column)
    (he : p.val%2=0) : SixSupport (phase6 p.val) (window p.val) c := by
  exact SharedPredecessorSixWithGap.supported_implies_old
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (literal_gap_support p c he)

/-- The older four-row support uses the first three states of this same
saved six-row witness; no older support solver is repeated. -/
private theorem literal_four_support (p : Index) (c : Column)
    (he : p.val%2=0) : FourSupport (phase6 p.val) (window p.val) c := by
  have hs := literal_six_support p c he
  rcases hs with ⟨v0,hv0,k0,hk0,v1,hv1,k1,hk1,v2,hv2,k2,hk2,
    _v3,_hv3,_k3,_hk3,_v4,_hv4,_k4,_hk4,hrest⟩
  rcases hrest with ⟨hl0,hl1,hl2,_hl3,_hl4,he0,he2,_he4,hi0,hi1,ho1,_rest⟩
  exact ⟨⟨v0,hv0⟩,⟨k0,hk0⟩,⟨v1,hv1⟩,⟨k1,hk1⟩,
    ⟨v2,hv2⟩,⟨k2,hk2⟩,hl0,hl1,hl2,he0,he2,hi0,hi1,ho1⟩

private theorem literal_recorded_inlets (p : Index) :
    lowWCarry (cycle p.val)=recordedInlet p.val := by
  have checks : ∀ q : Index, lowWCarry (cycle q.val)=recordedInlet q.val := by
    decide +kernel
  exact checks p

private theorem phase6_parity (t : Nat) : (phase6 t).val%2=t%2 := by
  change (t%6)%2=t%2
  exact Nat.mod_mod_of_dvd t (by decide : 2∣6)

/-- Every start, column, inherited predicate, and closing wrap. -/
private theorem literal_gap_certificate (p : Index) :
    TripleZeroProductCycle.BaseCertificate (phase6 p.val) (window p.val) := by
  have hold : TwelveHiddenProductCycle.Certificate (phase6 p.val) (window p.val) := by
    refine ⟨⟨⟨(literal_local_checks p).1.1.1,?_⟩,?_⟩,?_⟩
    · intro he c
      rw [phase6_parity] at he
      exact ⟨literal_four_support p c he,literal_six_support p c he⟩
    · intro he c
      exact (literal_local_checks p).1.1.2 c he
    · intro he c
      exact (literal_local_checks p).1.2 c he
  refine ⟨hold,?_⟩
  intro he c
  have hp : p.val%2=0 := by simpa only [phase6_parity] using he
  exact ⟨literal_gap_support p c hp,(literal_local_checks p).2 c he⟩

private theorem literal_base_certificate (p : Index) :
    BaseCertificate (phase6 p.val) (window p.val) := by
  have checks : ∀ q : Index, NoZero (phase6 q.val) (window q.val) := by
    decide +kernel
  exact ⟨literal_gap_certificate p,checks p⟩

private theorem literal_old_certificate (p : Index) :
    ElevenSixteenHighTailProductCycle.Certificate (phase6 p.val) (window p.val) := by
  have checks : ∀ q : Index,
      NoEleven (phase6 q.val) (window q.val) ∧
      NinthChecks (phase6 q.val) (window q.val) ∧
      NoSixteen (phase6 q.val) (window q.val) ∧
      NoHighTail (phase6 q.val) (window q.val) := by
    decide +kernel
  exact ⟨⟨⟨literal_base_certificate p,(checks p).1,(checks p).2.1⟩,
      (checks p).2.2.1⟩,(checks p).2.2.2⟩

private theorem literal_inherited_certificate (p : Index) :
    InheritedCertificate (phase6 p.val) (window p.val) := by
  refine ⟨literal_old_certificate p,?_⟩
  intro he c
  have hp : p.val%2=0 := by
    simpa only [phase6_parity] using he
  exact literal_linked_support p c hp

open FiniteFourteenStateEightWordMonitor
  (PackedState Observation packedDelta packedDecode packedMonitorOK
   familyPredicate familyIndex)

/- General arbitrary-seed path results are imported from the accepted
eight-row certificate and the reviewed ten-row monitor. No monitor theorem
is re-proved for this new finite literal. -/

/-- Saved ID tables are literal provenance. Only the original base-code
identity below is asserted as a theorem; full product membership is separate. -/
def originalCycleOffset (t : Nat) : Nat :=
  [2,3,4,5,6,7,8,9,10,11,0,1].getD (t%period) 0
def originalID (t : Nat) : Nat := [12866,20042,40049,50458,59043,75489,80,13802,27604,47107,67498,74663].getD (t%period) 0
def savedProductID (t : Nat) : Nat := [1189,1978,2470,2725,733,976,1858,2969,2970,2739,4,762].getD (t%period) 0
def savedParentID (t : Nat) : Nat := [1189,1978,2470,2725,733,976,1858,2969,2970,2739,4,762].getD (t%period) 0
def savedAfterCode (t : Nat) : Nat := [196,392,588,784,980,0,0,0,0,0,0,0].getD (t%period) 0
def savedGapAfterCode (t : Nat) : Nat := [0,0,0,0,0,0,0,0,196,392,588,0].getD (t%period) 0
def savedSeventeenAfterCode (t : Nat) : Nat := [1,0,196,0,0,0,0,0,0,0,1,0].getD (t%period) 0
def savedEightEightAfterCode (t : Nat) : Nat := [0,0,0,0,0,0,0,0,196,0,0,0].getD (t%period) 0
def savedTwelveAfterCode (t : Nat) : Nat := [0,0,1,2,3,4,5,6,7,0,0,0].getD (t%period) 0
def savedNextTwelveAfterCode (t : Nat) : Nat := [0,0,1,0,0,0,0,0,0,0,0,0].getD (t%period) 0
def savedFourSixAfterCode (t : Nat) : Nat := [0,0,0,0,0,0,0,0,19,0,0,0].getD (t%period) 0
def savedThirteenAfterCode (t : Nat) : Nat := [0,0,0,0,0,0,0,0,0,0,0,0].getD (t%period) 0
def savedSparseAfterCode (t : Nat) : Nat := [1,0,197,392,0,0,0,0,0,0,1,0].getD (t%period) 0
def savedW12AfterCode (t : Nat) : Nat := [3,4,144,0,0,0,0,0,0,0,1,2].getD (t%period) 0
def savedNextW12AfterCode (t : Nat) : Nat := [3,4,144,0,0,0,0,0,0,0,1,2].getD (t%period) 0
def savedAncestorContext (t : Nat) : List Nat :=
  [[1189,1189,3,1189,1189,3,1189,1189,1,1189,1189,0,1189,1189,0,1189,1189,0,1189,1189,0,1189,1189,0,1189,1189,1,1189,1189,0,1189,1189,196,1189,1189,1189,1189,0,1189,1189,1189,1189,0,1189,1189,0,1189,1189,0,1189,1189,0,1189,1189,0,1189,1189,0,1189,60,103,133,146,39],
   [1978,1978,4,1978,1978,4,1978,1978,0,1978,1978,0,1978,1978,0,1978,1978,0,1978,1978,0,1978,1978,0,1978,1978,0,1978,1978,0,1978,1978,392,1978,1978,1978,1978,0,1978,1978,1978,1978,0,1978,1978,0,1978,1978,0,1978,1978,0,1978,1978,0,1978,1978,0,1978,103,133,146,39,50],
   [2470,2470,144,2470,2470,144,2470,2470,197,2470,2470,0,2470,2470,0,2470,2470,1,2470,2470,1,2470,2470,0,2470,2470,196,2470,2470,0,2470,2470,588,2470,2470,2470,2470,0,2470,2470,2470,2470,4096,2470,2470,0,2470,2470,9,2470,2470,12,2470,2470,0,2470,2470,0,2470,133,146,39,50,92],
   [2725,2725,0,2725,2725,0,2725,2725,392,2725,2725,0,2725,2725,0,2725,2725,0,2725,2725,2,2725,2725,0,2725,2725,0,2725,2725,0,2725,2725,784,2725,2725,2725,2725,0,2725,2725,2725,2725,8192,2725,2725,0,2725,2725,18,2725,2725,0,2725,2725,0,2725,2725,0,2725,146,39,50,92,107],
   [733,733,0,733,733,0,733,733,0,733,733,0,733,733,0,733,733,0,733,733,3,733,733,0,733,733,0,733,733,0,733,733,980,733,733,733,733,0,733,733,733,733,16384,733,733,0,733,733,27,733,733,0,733,733,0,733,733,0,733,39,50,92,107,114],
   [976,976,0,976,976,0,976,976,0,976,976,0,976,976,0,976,976,0,976,976,4,976,976,0,976,976,0,976,976,0,976,976,0,976,976,976,976,0,976,976,976,976,0,976,976,0,976,976,0,976,976,0,976,976,0,976,976,0,976,50,92,107,114,148],
   [1858,1858,0,1858,1858,0,1858,1858,0,1858,1858,0,1858,1858,0,1858,1858,0,1858,1858,5,1858,1858,0,1858,1858,0,1858,1858,0,1858,1858,0,1858,1858,1858,1858,0,1858,1858,1858,1858,0,1858,1858,1,1858,1858,0,1858,1858,0,1858,1858,0,1858,1858,0,1858,92,107,114,148,0],
   [2969,2969,0,2969,2969,0,2969,2969,0,2969,2969,0,2969,2969,0,2969,2969,0,2969,2069,6,2069,2069,0,2069,2069,0,2069,2069,0,2069,2069,0,2069,2069,2069,2069,0,2069,2069,2069,2069,0,2069,2069,2,2069,2069,0,2069,2069,0,2069,2069,0,2069,2069,0,2069,107,114,148,0,41],
   [2970,2970,0,2970,2970,0,2970,2970,0,2970,2970,0,2970,2970,19,2970,2970,0,2970,2235,7,2235,2235,196,2235,2235,0,2235,2235,196,2235,2235,0,2235,2235,2235,2235,0,2235,2235,2235,2235,16777216,2235,2235,5,2235,2235,81,2235,2235,0,2235,2235,64,2235,2235,0,2235,114,148,0,41,60],
   [2739,2739,0,2739,2739,0,2739,2739,0,2739,2739,0,2739,2739,0,2739,2739,0,2739,2739,0,2739,2739,0,2739,2739,0,2739,2739,392,2739,2739,0,2739,2739,2739,2739,0,2739,2739,2739,2739,0,2739,2739,0,2739,2739,0,2739,2739,0,2739,2739,0,2739,2739,0,2739,148,0,41,60,103],
   [4,4,1,4,4,1,4,4,1,4,4,0,4,4,0,4,4,0,4,4,0,4,4,0,4,4,1,4,4,588,4,4,0,4,4,4,4,0,4,4,4,4,0,4,4,0,4,4,0,4,4,0,4,4,0,4,4,0,4,0,41,60,103,133],
   [762,762,2,762,762,2,762,762,0,762,762,0,762,762,0,762,762,0,762,762,0,762,762,0,762,762,0,762,762,0,762,762,0,762,762,762,762,0,762,762,762,762,0,762,762,0,762,762,0,762,762,0,762,762,0,762,762,0,762,41,60,103,133,146]].getD (t%period) []
def savedFiveRowHistory (t : Nat) : List Nat :=
  [[60,103,133,146,39],
   [103,133,146,39,50],
   [133,146,39,50,92],
   [146,39,50,92,107],
   [39,50,92,107,114],
   [50,92,107,114,148],
   [92,107,114,148,0],
   [107,114,148,0,41],
   [114,148,0,41,60],
   [148,0,41,60,103],
   [0,41,60,103,133],
   [41,60,103,133,146]].getD (t%period) []

/-- Every incoming monitor state is the preceding saved outgoing state,
including the original closing seam after the phase-zero rotation. -/
def monitorState (t : Nat) : PackedState :=
  [⟨0,by decide⟩,⟨196,by decide⟩,⟨392,by decide⟩,⟨588,by decide⟩,⟨784,by decide⟩,⟨980,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩].getD (t%period)
    FiniteFourteenStateEightWordMonitor.packedReset

def gapState (t : Nat) : PackedState :=
  [⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨196,by decide⟩,⟨392,by decide⟩,⟨588,by decide⟩].getD (t%period)
    FiniteTenRowGapMonitor.packedReset

def seventeenState (t : Nat) : PackedState :=
  [⟨0,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩,⟨196,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩].getD (t%period)
    FiniteSeventeenTenRowGapMonitor.packedReset

def eightEightState (t : Nat) : PackedState :=
  [⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨196,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩].getD (t%period)
    FiniteEightEightTenRowGapMonitor.packedReset

def twelveState (t : Nat) : PackedState :=
  [⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩,⟨6,by decide⟩,⟨7,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩].getD (t%period)
    FiniteSeventeenTwelveLowOneMonitor.packedReset

def nextTwelveState (t : Nat) : PackedState :=
  [⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩].getD (t%period)
    FiniteSeventeenSixteenFourteenTwelveMonitor.packedReset

def fourSixState (t : Nat) : FiniteSparseFourSixEighteenMonitor.PackedState :=
  [⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨19,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩].getD (t%period)
    FiniteSparseFourSixEighteenMonitor.packedReset

def thirteenState (t : Nat) : FiniteThirteenSixEighteenMonitor.PackedState :=
  [⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩].getD (t%period)
    FiniteThirteenSixEighteenMonitor.packedReset

def sparseState (t : Nat) : FiniteFourteenStateEightWordMonitor.PackedState :=
  [⟨0,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩,⟨197,by decide⟩,⟨392,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩].getD (t%period)
    FiniteSeventeenSixteenFourteenSparseMonitor.packedReset

def w12State (t : Nat) : FiniteSeventeenEightTwelveMonitor.PackedState :=
  [⟨2,by decide⟩,⟨3,by decide⟩,⟨4,by decide⟩,⟨144,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩].getD (t%period)
    FiniteSeventeenEightTwelveMonitor.packedReset

def nextW12State (t : Nat) : FiniteSeventeenEightSixteenTwelveMonitor.PackedState :=
  [⟨2,by decide⟩,⟨3,by decide⟩,⟨4,by decide⟩,⟨144,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩].getD (t%period)
    FiniteSeventeenEightSixteenTwelveMonitor.packedReset

/-- Total bounded readout. The exact, untruncated ports are separately
proved in RowBindings, so modular constructors do not weaken the claim. -/
def rowObservation (p : Phase) (r : Row) : Observation :=
  ⟨p,
    fun c => ⟨IntervalProductTwelveCycle.value r c%19,
      Nat.mod_lt _ (by decide)⟩,
    fun c => ⟨IntervalProductTwelveCycle.low r c%2,
      Nat.mod_lt _ (by decide)⟩⟩

def observation (t : Nat) : Observation :=
  rowObservation (phase6 t) (cycle t)

def RowBindings (t : Nat) : Prop :=
  originalID t=StationaryGraphCertificate.encode (phase6 t)
      (StationaryTripleProjection.project (cycle t)) ∧
  (monitorState (t+1)).val=savedAfterCode t ∧
  (gapState (t+1)).val=savedGapAfterCode t ∧
  (seventeenState (t+1)).val=savedSeventeenAfterCode t ∧
  (eightEightState (t+1)).val=savedEightEightAfterCode t ∧
  (twelveState (t+1)).val=savedTwelveAfterCode t ∧
  (nextTwelveState (t+1)).val=savedNextTwelveAfterCode t ∧
  (fourSixState (t+1)).val=savedFourSixAfterCode t ∧
  (thirteenState (t+1)).val=savedThirteenAfterCode t ∧
  (sparseState (t+1)).val=savedSparseAfterCode t ∧
  (w12State (t+1)).val=savedW12AfterCode t ∧
  (nextW12State (t+1)).val=savedNextW12AfterCode t ∧
  ∀ c : Column,
    ((observation t).value c).val=A (window t) c 0 ∧
    ((observation t).low c).val=L (window t) c 0

instance (t : Nat) : Decidable (RowBindings t) := by
  unfold RowBindings
  infer_instance

def MonitorChecks (t : Nat) : Prop :=
  (packedDelta (monitorState t) (observation t)=monitorState (t+1) ∧
    packedMonitorOK (monitorState t) (observation t)) ∧
  (FiniteTenRowGapMonitor.packedDelta (gapState t) (observation t)=gapState (t+1) ∧
    FiniteTenRowGapMonitor.packedMonitorOK (gapState t) (observation t)) ∧
  (FiniteSeventeenTenRowGapMonitor.packedDelta (seventeenState t) (observation t)=seventeenState (t+1) ∧
    FiniteSeventeenTenRowGapMonitor.packedMonitorOK (seventeenState t) (observation t)) ∧
  (FiniteEightEightTenRowGapMonitor.packedDelta (eightEightState t) (observation t)=eightEightState (t+1) ∧
    FiniteEightEightTenRowGapMonitor.packedMonitorOK (eightEightState t) (observation t)) ∧
  (FiniteSeventeenTwelveLowOneMonitor.packedDelta (twelveState t) (observation t)=twelveState (t+1) ∧
    FiniteSeventeenTwelveLowOneMonitor.packedMonitorOK (twelveState t) (observation t)) ∧
  (FiniteSeventeenSixteenFourteenTwelveMonitor.packedDelta (nextTwelveState t) (observation t)=nextTwelveState (t+1) ∧
    FiniteSeventeenSixteenFourteenTwelveMonitor.packedMonitorOK (nextTwelveState t) (observation t)) ∧
  (FiniteSparseFourSixEighteenMonitor.packedDelta (fourSixState t) (observation t)=fourSixState (t+1) ∧
    FiniteSparseFourSixEighteenMonitor.packedMonitorOK (fourSixState t) (observation t)) ∧
  (FiniteThirteenSixEighteenMonitor.packedDelta (thirteenState t) (observation t)=thirteenState (t+1) ∧
    FiniteThirteenSixEighteenMonitor.packedMonitorOK (thirteenState t) (observation t)) ∧
  (FiniteSeventeenSixteenFourteenSparseMonitor.packedDelta (sparseState t) (observation t)=sparseState (t+1) ∧
    FiniteSeventeenSixteenFourteenSparseMonitor.packedMonitorOK (sparseState t) (observation t)) ∧
  (FiniteSeventeenEightTwelveMonitor.packedDelta (w12State t) (observation t)=w12State (t+1) ∧
    FiniteSeventeenEightTwelveMonitor.packedMonitorOK (w12State t) (observation t)) ∧
  (FiniteSeventeenEightSixteenTwelveMonitor.packedDelta (nextW12State t) (observation t)=nextW12State (t+1) ∧
    FiniteSeventeenEightSixteenTwelveMonitor.packedMonitorOK (nextW12State t) (observation t))

instance (t : Nat) : Decidable (MonitorChecks t) := by
  unfold MonitorChecks FiniteSeventeenEightSixteenTwelveMonitor.packedMonitorOK
    FiniteSeventeenEightSixteenTwelveMonitor.monitorOK
    FiniteSeventeenEightTwelveMonitor.packedMonitorOK
    FiniteSeventeenEightTwelveMonitor.monitorOK
    FiniteSeventeenSixteenFourteenSparseMonitor.packedMonitorOK
    FiniteSeventeenSixteenFourteenSparseMonitor.monitorOK
    FiniteThirteenSixEighteenMonitor.packedMonitorOK
    FiniteThirteenSixEighteenMonitor.monitorOK
    FiniteSparseFourSixEighteenMonitor.packedMonitorOK
    FiniteSparseFourSixEighteenMonitor.monitorOK
    FiniteSeventeenSixteenFourteenTwelveMonitor.packedMonitorOK
    FiniteSeventeenSixteenFourteenTwelveMonitor.monitorOK
    FiniteSeventeenTwelveLowOneMonitor.packedMonitorOK
    FiniteSeventeenTwelveLowOneMonitor.monitorOK
    FiniteEightEightTenRowGapMonitor.packedMonitorOK
    FiniteEightEightTenRowGapMonitor.monitorOK
    FiniteSeventeenTenRowGapMonitor.packedMonitorOK
    FiniteFourteenStateEightWordMonitor.packedMonitorOK
    FiniteFourteenStateEightWordMonitor.monitorOK
    FiniteTenRowGapMonitor.packedMonitorOK FiniteTenRowGapMonitor.monitorOK
  infer_instance

private theorem literal_row_bindings (p : Index) : RowBindings p.val := by
  have checks : ∀ q : Index, RowBindings q.val := by
    decide +kernel
  exact checks p

private theorem literal_monitor_checks (p : Index) : MonitorChecks p.val := by
  have checks : ∀ q : Index, MonitorChecks q.val := by
    decide +kernel
  exact checks p

private theorem cycle_mod_add (t i : Nat) :
    cycle (t%period+i)=cycle (t+i) := by
  simp only [cycle,Nat.add_mod,Nat.mod_mod]

private theorem cycle_mod (t : Nat) : cycle (t%period)=cycle t := by
  simp only [cycle,Nat.mod_mod]

private theorem window_mod (t : Nat) : window (t%period)=window t := by
  funext i
  exact cycle_mod_add t i

private theorem phase6_mod (t : Nat) : phase6 (t%period)=phase6 t := by
  apply Fin.eq_of_val_eq
  exact Nat.mod_mod_of_dvd t (by decide : 6∣period)

private theorem state_mod_add (t i : Nat) :
    monitorState (t%period+i)=monitorState (t+i) := by
  simp only [monitorState,Nat.add_mod,Nat.mod_mod]

private theorem state_mod (t : Nat) :
    monitorState (t%period)=monitorState t := by
  simp only [monitorState,Nat.mod_mod]

private theorem gap_state_mod_add (t i : Nat) :
    gapState (t%period+i)=gapState (t+i) := by
  simp only [gapState,Nat.add_mod,Nat.mod_mod]

private theorem gap_state_mod (t : Nat) :
    gapState (t%period)=gapState t := by
  simp only [gapState,Nat.mod_mod]

private theorem seventeen_state_mod_add (t i : Nat) :
    seventeenState (t%period+i)=seventeenState (t+i) := by
  simp only [seventeenState,Nat.add_mod,Nat.mod_mod]

private theorem seventeen_state_mod (t : Nat) :
    seventeenState (t%period)=seventeenState t := by
  simp only [seventeenState,Nat.mod_mod]

private theorem seventeen_afterCode_mod (t : Nat) :
    savedSeventeenAfterCode (t%period)=savedSeventeenAfterCode t := by
  simp only [savedSeventeenAfterCode,Nat.mod_mod]

private theorem eight_eight_state_mod_add (t i : Nat) :
    eightEightState (t%period+i)=eightEightState (t+i) := by
  simp only [eightEightState,Nat.add_mod,Nat.mod_mod]

private theorem eight_eight_state_mod (t : Nat) :
    eightEightState (t%period)=eightEightState t := by
  simp only [eightEightState,Nat.mod_mod]

private theorem eight_eight_afterCode_mod (t : Nat) :
    savedEightEightAfterCode (t%period)=savedEightEightAfterCode t := by
  simp only [savedEightEightAfterCode,Nat.mod_mod]

private theorem twelve_state_mod_add (t i : Nat) :
    twelveState (t%period+i)=twelveState (t+i) := by
  simp only [twelveState,Nat.add_mod,Nat.mod_mod]

private theorem twelve_state_mod (t : Nat) :
    twelveState (t%period)=twelveState t := by
  simp only [twelveState,Nat.mod_mod]

private theorem twelve_afterCode_mod (t : Nat) :
    savedTwelveAfterCode (t%period)=savedTwelveAfterCode t := by
  simp only [savedTwelveAfterCode,Nat.mod_mod]

private theorem next_twelve_state_mod_add (t i : Nat) :
    nextTwelveState (t%period+i)=nextTwelveState (t+i) := by
  simp only [nextTwelveState,Nat.add_mod,Nat.mod_mod]

private theorem next_twelve_state_mod (t : Nat) :
    nextTwelveState (t%period)=nextTwelveState t := by
  simp only [nextTwelveState,Nat.mod_mod]

private theorem next_twelve_afterCode_mod (t : Nat) :
    savedNextTwelveAfterCode (t%period)=savedNextTwelveAfterCode t := by
  simp only [savedNextTwelveAfterCode,Nat.mod_mod]

private theorem four_six_state_mod_add (t i : Nat) :
    fourSixState (t%period+i)=fourSixState (t+i) := by
  simp only [fourSixState,Nat.add_mod,Nat.mod_mod]

private theorem four_six_state_mod (t : Nat) :
    fourSixState (t%period)=fourSixState t := by
  simp only [fourSixState,Nat.mod_mod]

private theorem four_six_afterCode_mod (t : Nat) :
    savedFourSixAfterCode (t%period)=savedFourSixAfterCode t := by
  simp only [savedFourSixAfterCode,Nat.mod_mod]

private theorem thirteen_state_mod_add (t i : Nat) :
    thirteenState (t%period+i)=thirteenState (t+i) := by
  simp only [thirteenState,Nat.add_mod,Nat.mod_mod]

private theorem thirteen_state_mod (t : Nat) :
    thirteenState (t%period)=thirteenState t := by
  simp only [thirteenState,Nat.mod_mod]

private theorem thirteen_afterCode_mod (t : Nat) :
    savedThirteenAfterCode (t%period)=savedThirteenAfterCode t := by
  simp only [savedThirteenAfterCode,Nat.mod_mod]

private theorem sparse_state_mod_add (t i : Nat) :
    sparseState (t%period+i)=sparseState (t+i) := by
  simp only [sparseState,Nat.add_mod,Nat.mod_mod]

private theorem sparse_state_mod (t : Nat) :
    sparseState (t%period)=sparseState t := by
  simp only [sparseState,Nat.mod_mod]

private theorem sparse_afterCode_mod (t : Nat) :
    savedSparseAfterCode (t%period)=savedSparseAfterCode t := by
  simp only [savedSparseAfterCode,Nat.mod_mod]

private theorem w12_state_mod_add (t i : Nat) :
    w12State (t%period+i)=w12State (t+i) := by
  simp only [w12State,Nat.add_mod,Nat.mod_mod]

private theorem w12_state_mod (t : Nat) :
    w12State (t%period)=w12State t := by
  simp only [w12State,Nat.mod_mod]

private theorem w12_afterCode_mod (t : Nat) :
    savedW12AfterCode (t%period)=savedW12AfterCode t := by
  simp only [savedW12AfterCode,Nat.mod_mod]

private theorem next_w12_state_mod_add (t i : Nat) :
    nextW12State (t%period+i)=nextW12State (t+i) := by
  simp only [nextW12State,Nat.add_mod,Nat.mod_mod]

private theorem next_w12_state_mod (t : Nat) :
    nextW12State (t%period)=nextW12State t := by
  simp only [nextW12State,Nat.mod_mod]

private theorem next_w12_afterCode_mod (t : Nat) :
    savedNextW12AfterCode (t%period)=savedNextW12AfterCode t := by
  simp only [savedNextW12AfterCode,Nat.mod_mod]

private theorem gap_afterCode_mod (t : Nat) :
    savedGapAfterCode (t%period)=savedGapAfterCode t := by
  simp only [savedGapAfterCode,Nat.mod_mod]

private theorem observation_mod (t : Nat) :
    observation (t%period)=observation t := by
  unfold observation
  rw [phase6_mod,cycle_mod]

private theorem originalID_mod (t : Nat) : originalID (t%period)=originalID t := by
  simp only [originalID,Nat.mod_mod]

private theorem afterCode_mod (t : Nat) :
    savedAfterCode (t%period)=savedAfterCode t := by
  simp only [savedAfterCode,Nat.mod_mod]

theorem infinite_recorded_inlets (t : Nat) :
    lowWCarry (cycle t)=recordedInlet t := by
  have hf := literal_recorded_inlets ⟨t%period,Nat.mod_lt _ (by decide)⟩
  simpa only [cycle,recordedInlet,Nat.mod_mod] using hf

theorem infinite_row_bindings (t : Nat) : RowBindings t := by
  have hf := literal_row_bindings ⟨t%period,Nat.mod_lt _ (by decide)⟩
  change RowBindings (t%period) at hf
  simpa only [RowBindings,originalID_mod,phase6_mod,cycle_mod,state_mod_add,
    afterCode_mod,gap_state_mod_add,gap_afterCode_mod,seventeen_state_mod_add,
    seventeen_afterCode_mod,eight_eight_state_mod_add,eight_eight_afterCode_mod,
    twelve_state_mod_add,twelve_afterCode_mod,next_twelve_state_mod_add,
    next_twelve_afterCode_mod,four_six_state_mod_add,four_six_afterCode_mod,
    thirteen_state_mod_add,thirteen_afterCode_mod,sparse_state_mod_add,
    sparse_afterCode_mod,w12_state_mod_add,w12_afterCode_mod,
    next_w12_state_mod_add,next_w12_afterCode_mod,
    observation_mod,window_mod] using hf

theorem infinite_monitor_steps (t : Nat) : MonitorChecks t := by
  have hf := literal_monitor_checks ⟨t%period,Nat.mod_lt _ (by decide)⟩
  change MonitorChecks (t%period) at hf
  simpa only [MonitorChecks,state_mod,state_mod_add,gap_state_mod,
    gap_state_mod_add,seventeen_state_mod,seventeen_state_mod_add,
    eight_eight_state_mod,eight_eight_state_mod_add,twelve_state_mod,
    twelve_state_mod_add,next_twelve_state_mod,next_twelve_state_mod_add,
    four_six_state_mod,four_six_state_mod_add,thirteen_state_mod,
    thirteen_state_mod_add,sparse_state_mod,sparse_state_mod_add,
    w12_state_mod,w12_state_mod_add,next_w12_state_mod,next_w12_state_mod_add,
    observation_mod] using hf

private theorem infinite_inherited_certificate (t : Nat) :
    InheritedCertificate (phase6 t) (window t) := by
  have hf := literal_inherited_certificate ⟨t%period,Nat.mod_lt _ (by decide)⟩
  change InheritedCertificate (phase6 (t%period)) (window (t%period)) at hf
  simpa only [phase6_mod,window_mod] using hf

/-- The exact coefficient/inlet exclusions follow from the monitor proof,
not from an independent existential search or a reset on each window. -/
private theorem infinite_no_eight_words (t : Nat) :
    NoEightWords (phase6 t) (window t) := by
  intro he c variant hword
  have hmatch : FinitePrefixMonitor.Matches 8
      (familyPredicate (familyIndex variant c)) observation t := by
    intro j hj
    have hw := hword ⟨j,hj⟩
    have hr := (infinite_row_bindings (t+j)).2.2.2.2.2.2.2.2.2.2.2.2 c
    unfold familyPredicate
    rw [FiniteFourteenStateEightWordMonitor.family_variant_index,
      FiniteFourteenStateEightWordMonitor.family_column_index]
    change ((observation (t+j)).value c).val=
        FinitePhysicalEightWordMonitors.wordValue variant j ∧
      (j=0 → (observation (t+j)).phase.val%2=0) ∧
      (variant=false ∧ j=2 → ((observation (t+j)).low c).val=0)
    refine ⟨?_,?_,?_⟩
    · have hs : A (window (t+j)) c 0=A (window t) c j := by rfl
      exact hr.1.trans (hs.trans hw.1)
    · intro hj0
      subst j
      simpa only [observation,rowObservation,Nat.add_zero] using he
    · intro hl
      have hs : L (window (t+j)) c 0=L (window t) c j := by rfl
      exact hr.2.trans (hs.trans (hw.2 hl))
  exact TwoEightWordsProductCycle.packed_path_excludes_word observation monitorState
    (fun u => (infinite_monitor_steps u).1.1)
    (fun u => (infinite_monitor_steps u).1.2)
    (familyIndex variant c) t hmatch

/-- Complete ten-row windows are excluded by the SAME saved new monitor
stream. The imported path theorem allows an arbitrary initial state. -/
theorem infinite_no_ten_row_gap (t : Nat) :
    NoTenRowGap (phase6 t) (window t) := by
  intro he c hword
  have hmatch : FinitePrefixMonitor.Matches 10
      (FiniteTenRowGapMonitor.familyPredicate c) observation t := by
    intro j hj
    have hw := hword ⟨j,hj⟩
    have hr := (infinite_row_bindings (t+j)).2.2.2.2.2.2.2.2.2.2.2.2 c
    change ((observation (t+j)).value c).val=
        FiniteTenRowGapMonitor.wordValue j ∧
      (j=0 → (observation (t+j)).phase.val%2=0) ∧
      (j<9 → ((observation (t+j)).low c).val=FiniteTenRowGapMonitor.lowValue j)
    refine ⟨?_,?_,?_⟩
    · have hs : A (window (t+j)) c 0=A (window t) c j := by rfl
      exact hr.1.trans (hs.trans hw.1)
    · intro hj0
      subst j
      simpa only [observation,rowObservation,Nat.add_zero] using he
    · intro hj9
      have hs : L (window (t+j)) c 0=L (window t) c j := by rfl
      exact hr.2.trans (hs.trans (hw.2 hj9))
  exact FiniteTenRowGapMonitor.packed_path_excludes_word observation gapState
    (fun u => (infinite_monitor_steps u).2.1.1.symm)
    (fun u => (infinite_monitor_steps u).2.1.2) c t hmatch

/-- The third SAME saved state stream excludes every new complete word,
using the accepted arbitrary-initial-state theorem without a seam reset. -/
theorem infinite_no_seventeen_ten_row_gap (t : Nat) :
    NoSeventeenTenRowGap (phase6 t) (window t) := by
  intro he c hword
  have hmatch : FinitePrefixMonitor.Matches 10
      (FiniteSeventeenTenRowGapMonitor.familyPredicate c) observation t := by
    intro j hj
    have hw := hword ⟨j,hj⟩
    have hr := (infinite_row_bindings (t+j)).2.2.2.2.2.2.2.2.2.2.2.2 c
    apply (FiniteSeventeenTenRowGapMonitor.family_predicate_iff
      c j (observation (t+j))).2
    refine ⟨?_,?_,?_⟩
    · have hs : A (window (t+j)) c 0=A (window t) c j := by rfl
      exact hr.1.trans (hs.trans hw.1)
    · intro hj0
      subst j
      simpa only [observation,rowObservation,Nat.add_zero] using he
    · intro hj9
      have hs : L (window (t+j)) c 0=L (window t) c j := by rfl
      exact hr.2.trans (hs.trans (hw.2 hj9))
  exact FiniteSeventeenTenRowGapMonitor.packed_path_excludes_word
    observation seventeenState
    (fun u => (infinite_monitor_steps u).2.2.1.1.symm)
    (fun u => (infinite_monitor_steps u).2.2.1.2) c t hmatch

/-- The fourth saved state stream retains every overlap and excludes the
new word from arbitrary initial states, including every closing seam. -/
theorem infinite_no_eight_eight_ten_row_gap (t : Nat) :
    NoEightEightTenRowGap (phase6 t) (window t) := by
  intro he c hword
  have hmatch : FinitePrefixMonitor.Matches 10
      (FiniteEightEightTenRowGapMonitor.familyPredicate c) observation t := by
    intro j hj
    have hw := hword ⟨j,hj⟩
    have hr := (infinite_row_bindings (t+j)).2.2.2.2.2.2.2.2.2.2.2.2 c
    change ((observation (t+j)).value c).val=
        FiniteEightEightTenRowGapMonitor.wordValue j ∧
      (j=0 → (observation (t+j)).phase.val%2=0) ∧
      (j<9 → ((observation (t+j)).low c).val=FiniteEightEightTenRowGapMonitor.lowValue j)
    refine ⟨?_,?_,?_⟩
    · have hs : A (window (t+j)) c 0=A (window t) c j := by rfl
      exact hr.1.trans (hs.trans hw.1)
    · intro hj0
      subst j
      simpa only [observation,rowObservation,Nat.add_zero] using he
    · intro hj9
      have hs : L (window (t+j)) c 0=L (window t) c j := by rfl
      exact hr.2.trans (hs.trans (hw.2 hj9))
  exact FiniteEightEightTenRowGapMonitor.packed_path_excludes_word observation eightEightState
    (fun u => (infinite_monitor_steps u).2.2.2.1.1.symm)
    (fun u => (infinite_monitor_steps u).2.2.2.1.2) c t hmatch

/-- The fifth saved state stream excludes the complete twelve-row word
from arbitrary initial states, with the same closing seam. -/
theorem infinite_no_seventeen_twelve_low_one (t : Nat) :
    NoSeventeenTwelveLowOne (phase6 t) (window t) := by
  intro he c hword
  have hmatch : FinitePrefixMonitor.Matches 12
      (FiniteSeventeenTwelveLowOneMonitor.familyPredicate c) observation t := by
    intro j hj
    have hw := hword ⟨j,hj⟩
    have hr := (infinite_row_bindings (t+j)).2.2.2.2.2.2.2.2.2.2.2.2 c
    change ((observation (t+j)).value c).val=
        FiniteSeventeenTwelveLowOneMonitor.wordValue j ∧
      (j=0 → (observation (t+j)).phase.val%2=0) ∧
      (j<11 → ((observation (t+j)).low c).val=FiniteSeventeenTwelveLowOneMonitor.lowValue j)
    refine ⟨?_,?_,?_⟩
    · have hs : A (window (t+j)) c 0=A (window t) c j := by rfl
      exact hr.1.trans (hs.trans hw.1)
    · intro hj0
      subst j
      simpa only [observation,rowObservation,Nat.add_zero] using he
    · intro hj11
      have hs : L (window (t+j)) c 0=L (window t) c j := by rfl
      exact hr.2.trans (hs.trans (hw.2 hj11))
  exact FiniteSeventeenTwelveLowOneMonitor.packed_path_excludes_word observation twelveState
    (fun u => (infinite_monitor_steps u).2.2.2.2.1.1.symm)
    (fun u => (infinite_monitor_steps u).2.2.2.2.1.2) c t hmatch

/-- The sixth saved state stream excludes the complete twelve-row word
from arbitrary initial states, with the same closing seam. -/
theorem infinite_no_seventeen_sixteen_fourteen_twelve (t : Nat) :
    NoSeventeenSixteenFourteenTwelve (phase6 t) (window t) := by
  intro he c hword
  have hmatch : FinitePrefixMonitor.Matches 12
      (FiniteSeventeenSixteenFourteenTwelveMonitor.familyPredicate c) observation t := by
    intro j hj
    have hw := hword ⟨j,hj⟩
    have hr := (infinite_row_bindings (t+j)).2.2.2.2.2.2.2.2.2.2.2.2 c
    change ((observation (t+j)).value c).val=
        FiniteSeventeenSixteenFourteenTwelveMonitor.wordValue j ∧
      (j=0 → (observation (t+j)).phase.val%2=0) ∧
      (j<11 → ((observation (t+j)).low c).val=FiniteSeventeenSixteenFourteenTwelveMonitor.lowValue j)
    refine ⟨?_,?_,?_⟩
    · have hs : A (window (t+j)) c 0=A (window t) c j := by rfl
      exact hr.1.trans (hs.trans hw.1)
    · intro hj0
      subst j
      simpa only [observation,rowObservation,Nat.add_zero] using he
    · intro hj11
      have hs : L (window (t+j)) c 0=L (window t) c j := by rfl
      exact hr.2.trans (hs.trans (hw.2 hj11))
  exact FiniteSeventeenSixteenFourteenTwelveMonitor.packed_path_excludes_word observation nextTwelveState
    (fun u => (infinite_monitor_steps u).2.2.2.2.2.1.1.symm)
    (fun u => (infinite_monitor_steps u).2.2.2.2.2.1.2) c t hmatch

/-- The seventh saved state stream excludes the eighteen-row word with inlet6=0.
The imported arbitrary-state theorem preserves overlap18 and every cyclic seam. -/
theorem infinite_no_four_six_eighteen (t : Nat) :
    NoFourSixEighteen (phase6 t) (window t) := by
  intro he c hword
  have hmatch : FinitePrefixMonitor.Matches 18
      (FiniteSparseFourSixEighteenMonitor.familyPredicate c) observation t := by
    intro j hj
    have hw := hword ⟨j,hj⟩
    have hr := (infinite_row_bindings (t+j)).2.2.2.2.2.2.2.2.2.2.2.2 c
    change ((observation (t+j)).value c).val=
        FiniteSparseFourSixEighteenMonitor.wordValue j ∧
      (j=0 → (observation (t+j)).phase.val%2=0) ∧
      (j=6 → ((observation (t+j)).low c).val=0)
    refine ⟨?_,?_,?_⟩
    · have hs : A (window (t+j)) c 0=A (window t) c j := by rfl
      exact hr.1.trans (hs.trans hw.1)
    · intro hj0
      subst j
      simpa only [observation,rowObservation,Nat.add_zero] using he
    · intro hj17
      have hs : L (window (t+j)) c 0=L (window t) c j := by rfl
      exact hr.2.trans (hs.trans (hw.2 hj17))
  exact FiniteSparseFourSixEighteenMonitor.packed_path_excludes_word observation fourSixState
    (fun u => (infinite_monitor_steps u).2.2.2.2.2.2.1.1.symm)
    (fun u => (infinite_monitor_steps u).2.2.2.2.2.2.1.2) c t hmatch

/-- The eighth saved stream excludes the new word from arbitrary incoming
states. No reset or special closing-state assumption is introduced. -/
theorem infinite_no_thirteen_six_eighteen (t : Nat) :
    NoThirteenSixEighteen (phase6 t) (window t) := by
  intro he c hword
  have hmatch : FinitePrefixMonitor.Matches 18
      (FiniteThirteenSixEighteenMonitor.familyPredicate c) observation t := by
    intro j hj
    have hw := hword ⟨j,hj⟩
    have hr := (infinite_row_bindings (t+j)).2.2.2.2.2.2.2.2.2.2.2.2 c
    change ((observation (t+j)).value c).val=
        FiniteThirteenSixEighteenMonitor.wordValue j ∧
      (j=0 → (observation (t+j)).phase.val%2=0) ∧
      (j=6 → ((observation (t+j)).low c).val=0)
    refine ⟨?_,?_,?_⟩
    · have hs : A (window (t+j)) c 0=A (window t) c j := by rfl
      exact hr.1.trans (hs.trans hw.1)
    · intro hj0
      subst j
      simpa only [observation,rowObservation,Nat.add_zero] using he
    · intro hj17
      have hs : L (window (t+j)) c 0=L (window t) c j := by rfl
      exact hr.2.trans (hs.trans (hw.2 hj17))
  exact FiniteThirteenSixEighteenMonitor.packed_path_excludes_word observation thirteenState
    (fun u => (infinite_monitor_steps u).2.2.2.2.2.2.2.1.1.symm)
    (fun u => (infinite_monitor_steps u).2.2.2.2.2.2.2.1.2) c t hmatch

theorem infinite_no_seventeen_sixteen_fourteen_sparse (t : Nat) :
    NoSeventeenSixteenFourteenSparse (phase6 t) (window t) := by
  intro he c hword
  have hmatch : FinitePrefixMonitor.Matches 8
      (FiniteSeventeenSixteenFourteenSparseMonitor.familyPredicate c) observation t := by
    intro j hj
    have hw := hword ⟨j,hj⟩
    have hr := (infinite_row_bindings (t+j)).2.2.2.2.2.2.2.2.2.2.2.2 c
    change ((observation (t+j)).value c).val=
        FiniteSeventeenSixteenFourteenSparseMonitor.wordValue j ∧
      (j=0 → (observation (t+j)).phase.val%2=0) ∧
      (j=2 ∨ j=6 → ((observation (t+j)).low c).val=0)
    refine ⟨?_,?_,?_⟩
    · have hs : A (window (t+j)) c 0=A (window t) c j := by rfl
      exact hr.1.trans (hs.trans hw.1)
    · intro hj0
      subst j
      simpa only [observation,rowObservation,Nat.add_zero] using he
    · intro hj26
      have hs : L (window (t+j)) c 0=L (window t) c j := by rfl
      exact hr.2.trans (hs.trans (hw.2 hj26))
  exact FiniteSeventeenSixteenFourteenSparseMonitor.packed_path_excludes_word observation sparseState
    (fun u => (infinite_monitor_steps u).2.2.2.2.2.2.2.2.1.1.symm)
    (fun u => (infinite_monitor_steps u).2.2.2.2.2.2.2.2.1.2) c t hmatch

/-- The empty-prefix scan is contained in any saved state path. This uses
the accepted local decoding identity and does not reset the saved path. -/
private theorem w12_empty_scan_in_saved_path (xs : Nat → Observation)
    (states : Nat → FiniteSeventeenEightTwelveMonitor.PackedState)
    (hstep : ∀ t, states (t+1)=
      FiniteSeventeenEightTwelveMonitor.packedDelta (states t) (xs t))
    (d : Column) (t : Nat) :
    ∀ k, FinitePrefixMonitor.scan 12
        (FiniteSeventeenEightTwelveMonitor.familyPredicate d) xs t k →
      FiniteSeventeenEightTwelveMonitor.packedDecode (states t) d k := by
  induction t with
  | zero =>
    intro k hk
    exact False.elim hk
  | succ t ih =>
    rw [hstep t,FiniteSeventeenEightTwelveMonitor.packed_decode_step]
    intro k hk
    change FinitePrefixMonitor.step 12
      (FiniteSeventeenEightTwelveMonitor.familyPredicate d)
      (FinitePrefixMonitor.scan 12
        (FiniteSeventeenEightTwelveMonitor.familyPredicate d) xs t) (xs t) k at hk
    rcases hk with ⟨hk0,hk12,hpred,hprev⟩
    refine ⟨hk0,hk12,hpred,?_⟩
    rcases hprev with hunit | hactive
    · exact Or.inl hunit
    · exact Or.inr (ih (k-1) hactive)

private theorem w12_path_excludes_word (xs : Nat → Observation)
    (states : Nat → FiniteSeventeenEightTwelveMonitor.PackedState)
    (hstep : ∀ t, states (t+1)=
      FiniteSeventeenEightTwelveMonitor.packedDelta (states t) (xs t))
    (hallow : ∀ t, FiniteSeventeenEightTwelveMonitor.packedMonitorOK (states t) (xs t))
    (d : Column) (s : Nat) :
    ¬FinitePrefixMonitor.Matches 12
      (FiniteSeventeenEightTwelveMonitor.familyPredicate d) xs s := by
  intro hmatch
  have hhit := (FinitePrefixMonitor.hit_scan_iff_occurrence
    12 (FiniteSeventeenEightTwelveMonitor.familyPredicate d) xs
    (by decide : 2≤(12 : Nat)) (s+11)).2 ⟨s,by omega,hmatch⟩
  apply ((FiniteSeventeenEightTwelveMonitor.packed_monitorOK_iff
    (states (s+11)) (xs (s+11))).1 (hallow (s+11))) d
  exact ⟨w12_empty_scan_in_saved_path xs states hstep d (s+11) 11 hhit.1,hhit.2⟩

theorem infinite_no_seventeen_eight_twelve (t : Nat) :
    NoSeventeenEightTwelve (phase6 t) (window t) := by
  intro he c hword
  have hmatch : FinitePrefixMonitor.Matches 12
      (FiniteSeventeenEightTwelveMonitor.familyPredicate c) observation t := by
    intro j hj
    have hw := hword ⟨j,hj⟩
    have hr := (infinite_row_bindings (t+j)).2.2.2.2.2.2.2.2.2.2.2.2 c
    change ((observation (t+j)).value c).val=
        FiniteSeventeenEightTwelveMonitor.wordValue j ∧
      (observation (t+j)).phase.val%2=j%2 ∧
      (j<11 → ((observation (t+j)).low c).val=
        FiniteSeventeenEightTwelveMonitor.lowValue j)
    refine ⟨?_,?_,?_⟩
    · have hs : A (window (t+j)) c 0=A (window t) c j := by rfl
      exact hr.1.trans (hs.trans hw.1)
    · have ht : t%2=0 := by simpa only [phase6_parity] using he
      change (phase6 (t+j)).val%2=j%2
      simp only [phase6_parity,Nat.add_mod,ht,Nat.zero_add,Nat.mod_mod]
    · intro hj11
      have hs : L (window (t+j)) c 0=L (window t) c j := by rfl
      exact hr.2.trans (hs.trans (hw.2 hj11))
  exact w12_path_excludes_word observation w12State
    (fun u => (infinite_monitor_steps u).2.2.2.2.2.2.2.2.2.1.1.symm)
    (fun u => (infinite_monitor_steps u).2.2.2.2.2.2.2.2.2.1.2) c t hmatch

private theorem next_w12_empty_scan_in_saved_path (xs : Nat → Observation)
    (states : Nat → FiniteSeventeenEightSixteenTwelveMonitor.PackedState)
    (hstep : ∀ t, states (t+1)=
      FiniteSeventeenEightSixteenTwelveMonitor.packedDelta (states t) (xs t))
    (d : Column) (t : Nat) :
    ∀ k, FinitePrefixMonitor.scan 12
        (FiniteSeventeenEightSixteenTwelveMonitor.familyPredicate d) xs t k →
      FiniteSeventeenEightSixteenTwelveMonitor.packedDecode (states t) d k := by
  induction t with
  | zero =>
    intro k hk
    exact False.elim hk
  | succ t ih =>
    rw [hstep t,FiniteSeventeenEightSixteenTwelveMonitor.packed_decode_step]
    intro k hk
    change FinitePrefixMonitor.step 12
      (FiniteSeventeenEightSixteenTwelveMonitor.familyPredicate d)
      (FinitePrefixMonitor.scan 12
        (FiniteSeventeenEightSixteenTwelveMonitor.familyPredicate d) xs t) (xs t) k at hk
    rcases hk with ⟨hk0,hk12,hpred,hprev⟩
    refine ⟨hk0,hk12,hpred,?_⟩
    rcases hprev with hunit | hactive
    · exact Or.inl hunit
    · exact Or.inr (ih (k-1) hactive)

private theorem next_w12_path_excludes_word (xs : Nat → Observation)
    (states : Nat → FiniteSeventeenEightSixteenTwelveMonitor.PackedState)
    (hstep : ∀ t, states (t+1)=
      FiniteSeventeenEightSixteenTwelveMonitor.packedDelta (states t) (xs t))
    (hallow : ∀ t, FiniteSeventeenEightSixteenTwelveMonitor.packedMonitorOK (states t) (xs t))
    (d : Column) (s : Nat) :
    ¬FinitePrefixMonitor.Matches 12
      (FiniteSeventeenEightSixteenTwelveMonitor.familyPredicate d) xs s := by
  intro hmatch
  have hhit := (FinitePrefixMonitor.hit_scan_iff_occurrence
    12 (FiniteSeventeenEightSixteenTwelveMonitor.familyPredicate d) xs
    (by decide : 2≤(12 : Nat)) (s+11)).2 ⟨s,by omega,hmatch⟩
  apply ((FiniteSeventeenEightSixteenTwelveMonitor.packed_monitorOK_iff
    (states (s+11)) (xs (s+11))).1 (hallow (s+11))) d
  exact ⟨next_w12_empty_scan_in_saved_path xs states hstep d (s+11) 11 hhit.1,hhit.2⟩

theorem infinite_no_seventeen_eight_sixteen_twelve (t : Nat) :
    NoSeventeenEightSixteenTwelve (phase6 t) (window t) := by
  intro he c hword
  have hmatch : FinitePrefixMonitor.Matches 12
      (FiniteSeventeenEightSixteenTwelveMonitor.familyPredicate c) observation t := by
    intro j hj
    have hw := hword ⟨j,hj⟩
    have hr := (infinite_row_bindings (t+j)).2.2.2.2.2.2.2.2.2.2.2.2 c
    change ((observation (t+j)).value c).val=
        FiniteSeventeenEightSixteenTwelveMonitor.wordValue j ∧
      (observation (t+j)).phase.val%2=j%2 ∧
      (j<11 → ((observation (t+j)).low c).val=
        FiniteSeventeenEightSixteenTwelveMonitor.lowValue j)
    refine ⟨?_,?_,?_⟩
    · have hs : A (window (t+j)) c 0=A (window t) c j := by rfl
      exact hr.1.trans (hs.trans hw.1)
    · have ht : t%2=0 := by simpa only [phase6_parity] using he
      change (phase6 (t+j)).val%2=j%2
      simp only [phase6_parity,Nat.add_mod,ht,Nat.zero_add,Nat.mod_mod]
    · intro hj11
      have hs : L (window (t+j)) c 0=L (window t) c j := by rfl
      exact hr.2.trans (hs.trans (hw.2 hj11))
  exact next_w12_path_excludes_word observation nextW12State
    (fun u => (infinite_monitor_steps u).2.2.2.2.2.2.2.2.2.2.1.symm)
    (fun u => (infinite_monitor_steps u).2.2.2.2.2.2.2.2.2.2.2) c t hmatch

theorem literal_certificate (p : Index) :
    Certificate (phase6 p.val) (window p.val) :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨literal_inherited_certificate p,infinite_no_eight_words p.val⟩,
    infinite_no_ten_row_gap p.val⟩,infinite_no_seventeen_ten_row_gap p.val⟩,
    infinite_no_eight_eight_ten_row_gap p.val⟩,infinite_no_seventeen_twelve_low_one p.val⟩,
    infinite_no_seventeen_sixteen_fourteen_twelve p.val⟩,infinite_no_four_six_eighteen p.val⟩,
    infinite_no_thirteen_six_eighteen p.val⟩,infinite_no_seventeen_sixteen_fourteen_sparse p.val⟩,
    infinite_no_seventeen_eight_twelve p.val⟩,
    infinite_no_seventeen_eight_sixteen_twelve p.val⟩

theorem infinite_certificate (t : Nat) :
    Certificate (phase6 t) (fun i => cycle (t+i)) :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨infinite_inherited_certificate t,infinite_no_eight_words t⟩,
    infinite_no_ten_row_gap t⟩,infinite_no_seventeen_ten_row_gap t⟩,
    infinite_no_eight_eight_ten_row_gap t⟩,infinite_no_seventeen_twelve_low_one t⟩,
    infinite_no_seventeen_sixteen_fourteen_twelve t⟩,infinite_no_four_six_eighteen t⟩,
    infinite_no_thirteen_six_eighteen t⟩,infinite_no_seventeen_sixteen_fourteen_sparse t⟩,
    infinite_no_seventeen_eight_twelve t⟩,
    infinite_no_seventeen_eight_sixteen_twelve t⟩

theorem cycle_periodic (t : Nat) : cycle (t+period)=cycle t := by
  simp only [cycle,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

private theorem monitor_periodic (t : Nat) :
    monitorState (t+period)=monitorState t := by
  simp only [monitorState,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

private theorem gap_periodic (t : Nat) :
    gapState (t+period)=gapState t := by
  simp only [gapState,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

private theorem seventeen_periodic (t : Nat) :
    seventeenState (t+period)=seventeenState t := by
  simp only [seventeenState,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

private theorem eight_eight_periodic (t : Nat) :
    eightEightState (t+period)=eightEightState t := by
  simp only [eightEightState,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

private theorem twelve_periodic (t : Nat) :
    twelveState (t+period)=twelveState t := by
  simp only [twelveState,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

private theorem next_twelve_periodic (t : Nat) :
    nextTwelveState (t+period)=nextTwelveState t := by
  simp only [nextTwelveState,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

private theorem four_six_periodic (t : Nat) :
    fourSixState (t+period)=fourSixState t := by
  simp only [fourSixState,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

private theorem thirteen_periodic (t : Nat) :
    thirteenState (t+period)=thirteenState t := by
  simp only [thirteenState,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

private theorem sparse_periodic (t : Nat) :
    sparseState (t+period)=sparseState t := by
  simp only [sparseState,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

private theorem w12_periodic (t : Nat) :
    w12State (t+period)=w12State t := by
  simp only [w12State,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

private theorem next_w12_periodic (t : Nat) :
    nextW12State (t+period)=nextW12State t := by
  simp only [nextW12State,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

abbrev nonreferenceOffset : Nat := 0

theorem recurrent_nonreference (k : Nat) :
    (cycle (period*k+nonreferenceOffset)).x≠
      uniform (period*k+nonreferenceOffset) := by
  have hm : (period*k+nonreferenceOffset)%period=nonreferenceOffset := by
    simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,
      Nat.zero_mod,Nat.zero_add,
      show nonreferenceOffset%period=nonreferenceOffset by decide]
  have hu : (period*k+nonreferenceOffset)%6=nonreferenceOffset%6 := by
    simp only [Nat.add_mod,Nat.mul_mod,show period%6=0 by decide,
      Nat.zero_mul,Nat.zero_mod,Nat.zero_add]
  have h0 : (cycle nonreferenceOffset).x≠uniform nonreferenceOffset := by
    decide +kernel
  simpa only [cycle,uniform,hm,hu,
    show nonreferenceOffset%period=nonreferenceOffset by decide] using h0

/-- One abstract recurrent row stream with all eleven exact saved monitor
streams. Linked hidden witnesses remain local to each old six-row window;
no hidden physical period or realization is inferred. -/
theorem recurrent_relaxation_witness :
    ∃ W : Nat → Row, ∃ q : Nat → PackedState, ∃ g : Nat → PackedState,
    ∃ z : Nat → PackedState, ∃ e : Nat → PackedState,
    ∃ v : Nat → PackedState, ∃ h : Nat → PackedState,
    ∃ f : Nat → FiniteSparseFourSixEighteenMonitor.PackedState,
    ∃ y : Nat → FiniteThirteenSixEighteenMonitor.PackedState,
    ∃ s : Nat → FiniteFourteenStateEightWordMonitor.PackedState,
    ∃ a : Nat → FiniteSeventeenEightTwelveMonitor.PackedState,
    ∃ b : Nat → FiniteSeventeenEightSixteenTwelveMonitor.PackedState,
      (∀ t, Certificate (phase6 t) (fun i => W (t+i))) ∧
      (∀ t, packedDelta (q t) (rowObservation (phase6 t) (W t))=q (t+1) ∧
        packedMonitorOK (q t) (rowObservation (phase6 t) (W t))) ∧
      (∀ t, FiniteTenRowGapMonitor.packedDelta (g t)
          (rowObservation (phase6 t) (W t))=g (t+1) ∧
        FiniteTenRowGapMonitor.packedMonitorOK (g t)
          (rowObservation (phase6 t) (W t))) ∧
      (∀ t, FiniteSeventeenTenRowGapMonitor.packedDelta (z t)
          (rowObservation (phase6 t) (W t))=z (t+1) ∧
        FiniteSeventeenTenRowGapMonitor.packedMonitorOK (z t)
          (rowObservation (phase6 t) (W t))) ∧
      (∀ t, FiniteEightEightTenRowGapMonitor.packedDelta (e t)
          (rowObservation (phase6 t) (W t))=e (t+1) ∧
        FiniteEightEightTenRowGapMonitor.packedMonitorOK (e t)
          (rowObservation (phase6 t) (W t))) ∧
      (∀ t, FiniteSeventeenTwelveLowOneMonitor.packedDelta (v t)
          (rowObservation (phase6 t) (W t))=v (t+1) ∧
        FiniteSeventeenTwelveLowOneMonitor.packedMonitorOK (v t)
          (rowObservation (phase6 t) (W t))) ∧
      (∀ t, FiniteSeventeenSixteenFourteenTwelveMonitor.packedDelta (h t)
          (rowObservation (phase6 t) (W t))=h (t+1) ∧
        FiniteSeventeenSixteenFourteenTwelveMonitor.packedMonitorOK (h t)
          (rowObservation (phase6 t) (W t))) ∧
      (∀ t, FiniteSparseFourSixEighteenMonitor.packedDelta (f t)
          (rowObservation (phase6 t) (W t))=f (t+1) ∧
        FiniteSparseFourSixEighteenMonitor.packedMonitorOK (f t)
          (rowObservation (phase6 t) (W t))) ∧
      (∀ t, FiniteThirteenSixEighteenMonitor.packedDelta (y t)
          (rowObservation (phase6 t) (W t))=y (t+1) ∧
        FiniteThirteenSixEighteenMonitor.packedMonitorOK (y t)
          (rowObservation (phase6 t) (W t))) ∧
      (∀ t, FiniteSeventeenSixteenFourteenSparseMonitor.packedDelta (s t)
          (rowObservation (phase6 t) (W t))=s (t+1) ∧
        FiniteSeventeenSixteenFourteenSparseMonitor.packedMonitorOK (s t)
          (rowObservation (phase6 t) (W t))) ∧
      (∀ t, FiniteSeventeenEightTwelveMonitor.packedDelta (a t)
          (rowObservation (phase6 t) (W t))=a (t+1) ∧
        FiniteSeventeenEightTwelveMonitor.packedMonitorOK (a t)
          (rowObservation (phase6 t) (W t))) ∧
      (∀ t, FiniteSeventeenEightSixteenTwelveMonitor.packedDelta (b t)
          (rowObservation (phase6 t) (W t))=b (t+1) ∧
        FiniteSeventeenEightSixteenTwelveMonitor.packedMonitorOK (b t)
          (rowObservation (phase6 t) (W t))) ∧
      (∀ t, W (t+period)=W t) ∧
      (∀ t, q (t+period)=q t) ∧
      (∀ t, g (t+period)=g t) ∧
      (∀ t, z (t+period)=z t) ∧
      (∀ t, e (t+period)=e t) ∧
      (∀ t, v (t+period)=v t) ∧
      (∀ t, h (t+period)=h t) ∧
      (∀ t, f (t+period)=f t) ∧
      (∀ t, y (t+period)=y t) ∧
      (∀ t, s (t+period)=s t) ∧
      (∀ t, a (t+period)=a t) ∧
      (∀ t, b (t+period)=b t) ∧
      (∀ t, lowWCarry (W t)=recordedInlet t) ∧
      (∀ t, originalID t=StationaryGraphCertificate.encode (phase6 t)
        (StationaryTripleProjection.project (W t))) ∧
      ∀ k, (W (period*k+nonreferenceOffset)).x≠
        uniform (period*k+nonreferenceOffset) :=
  ⟨cycle,monitorState,gapState,seventeenState,eightEightState,twelveState,nextTwelveState,fourSixState,thirteenState,sparseState,w12State,nextW12State,infinite_certificate,
    fun t => (infinite_monitor_steps t).1,
    fun t => (infinite_monitor_steps t).2.1,
    fun t => (infinite_monitor_steps t).2.2.1,
    fun t => (infinite_monitor_steps t).2.2.2.1,
    fun t => (infinite_monitor_steps t).2.2.2.2.1,
    fun t => (infinite_monitor_steps t).2.2.2.2.2.1,
    fun t => (infinite_monitor_steps t).2.2.2.2.2.2.1,
    fun t => (infinite_monitor_steps t).2.2.2.2.2.2.2.1,
    fun t => (infinite_monitor_steps t).2.2.2.2.2.2.2.2.1,
    fun t => (infinite_monitor_steps t).2.2.2.2.2.2.2.2.2.1,
    fun t => (infinite_monitor_steps t).2.2.2.2.2.2.2.2.2.2,
    cycle_periodic,monitor_periodic,gap_periodic,seventeen_periodic,eight_eight_periodic,twelve_periodic,next_twelve_periodic,four_six_periodic,thirteen_periodic,sparse_periodic,w12_periodic,next_w12_periodic,
    infinite_recorded_inlets,fun t => (infinite_row_bindings t).1,
    recurrent_nonreference⟩

#print axioms infinite_no_seventeen_eight_sixteen_twelve
#print axioms infinite_no_seventeen_eight_twelve
#print axioms infinite_no_seventeen_sixteen_fourteen_sparse
#print axioms infinite_no_thirteen_six_eighteen
#print axioms infinite_no_four_six_eighteen
#print axioms infinite_no_seventeen_sixteen_fourteen_twelve
#print axioms infinite_no_seventeen_twelve_low_one
#print axioms infinite_no_eight_eight_ten_row_gap
#print axioms infinite_no_seventeen_ten_row_gap
#print axioms infinite_no_ten_row_gap
#print axioms literal_certificate
#print axioms infinite_certificate
#print axioms infinite_recorded_inlets
#print axioms infinite_row_bindings
#print axioms infinite_monitor_steps
#print axioms cycle_periodic
#print axioms recurrent_nonreference
#print axioms recurrent_relaxation_witness

end UniformSixRelaxationProbe.Query22TwelveProductCycle
