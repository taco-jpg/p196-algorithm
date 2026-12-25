import P196.UniformSixRelaxationProbe.TenRowGapProductCycle
import P196.UniformSixRelaxationProbe.FiniteSeventeenTenRowGapMonitor

/-! One exact returned Query14 eighteen-row literal, rotated from the original
offset2 to phase0. Result SHA256: 9ed8dd1df013dd0fcfb5a927920c3167ed4f655d83f87fc2d3f1b294dcdba36e.
The entire accepted TenRowGapProductCycle.Certificate is retained.
Every twenty-one-value hidden witness is an exact original Query11 cache lookup.
The inherited eight-row, ten-row and seventeen-start ten-row monitors preserve
their saved states across every closing seam. No window resets are introduced.
Original offsets/IDs, inherited contexts and original five-row labels are retained.
No graph coverage, physical realization, hidden period or minimal period is claimed.
-/
namespace UniformSixRelaxationProbe.SeventeenTenRowGapProductCycle
open StationaryTripleCycle
open IntervalProductTwelveCycle (Column phase6 A L H FourSupport SixSupport)

abbrev period : Nat := 18
abbrev Index := Fin period

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def cycle (t : Nat) : Row :=
  [⟨11,11,11,0,0⟩,
   ⟨2,4,4,2,0⟩,
   ⟨4,8,8,3,0⟩,
   ⟨7,12,16,18,0⟩,
   ⟨16,5,14,6,0⟩,
   ⟨13,12,10,13,0⟩,
   ⟨8,6,2,0,0⟩,
   ⟨8,14,8,9,0⟩,
   ⟨17,8,17,8,0⟩,
   ⟨16,16,16,16,0⟩,
   ⟨14,14,14,4,0⟩,
   ⟨9,10,10,9,1⟩,
   ⟨0,2,2,0,0⟩,
   ⟨0,2,4,0,0⟩,
   ⟨0,4,8,7,0⟩,
   ⟨7,4,12,17,0⟩,
   ⟨15,9,5,9,0⟩,
   ⟨5,5,15,15,0⟩].getD (t%period) ⟨0,0,0,0,0⟩
def recordedInlet (t : Nat) : Nat :=
  [0,0,0,1,0,1,0,0,0,1,0,1,0,0,0,1,0,1].getD (t%period) 0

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
abbrev OldCertificate := TenRowGapProductCycle.Certificate
abbrev NoTenRowGap := TenRowGapProductCycle.NoTenRowGap

/-- Exact new seventeen-start ten-row word at every even start and column.
The tenth observation's inlet remains free. -/
def NoSeventeenTenRowGap (p : Phase) (W : Nat → Row) : Prop :=
  p.val%2=0 → ∀ c : Column,
    ¬(∀ j : Fin 10,
      A W c j.val=FiniteSeventeenTenRowGapMonitor.wordValue j.val ∧
      (j.val<9 → L W c j.val=FiniteSeventeenTenRowGapMonitor.lowValue j.val))

def Certificate (p : Phase) (W : Nat → Row) : Prop :=
  OldCertificate p W ∧ NoSeventeenTenRowGap p W

/-- Exact cached order: v0,k0,...,v4,k4,v5,n0,j0,...,n4,j4. -/
def linkedWitnessData : List (List Nat) :=
  [[0,0,1,1,3,1,13,0,6,0,7,1,0,9,1,9,1,0,0,1,0],
   [11,0,2,0,4,0,7,1,16,0,6,0,0,1,1,3,0,9,1,9,0],
   [11,0,4,0,8,0,12,0,5,0,14,2,0,2,0,4,0,4,0,9,0],
   [3,1,13,0,6,0,9,1,0,0,0,9,1,1,0,3,0,9,1,0,0],
   [4,0,7,1,16,0,13,1,8,0,8,3,1,13,0,6,0,9,1,0,0],
   [8,0,12,0,5,1,12,1,6,0,6,4,0,7,1,16,0,9,1,0,0],
   [6,0,9,1,0,0,4,0,8,0,16,3,0,11,1,4,0,4,0,8,0],
   [16,0,13,1,8,0,8,0,17,0,8,6,0,9,1,0,0,0,0,0,0],
   [5,0,12,1,6,0,14,0,8,0,17,7,0,13,1,8,0,9,0,9,0],
   [0,0,4,0,8,1,11,1,4,0,4,4,0,6,0,12,0,9,1,0,0],
   [8,0,8,0,17,0,16,1,14,0,5,0,0,4,0,8,0,9,1,0,0],
   [6,0,14,0,8,1,16,1,14,0,5,8,0,8,0,17,0,9,1,0,0],
   [8,0,11,1,4,0,9,1,0,0,7,3,0,12,0,5,0,13,0,7,0],
   [17,0,16,1,14,0,9,1,0,0,0,8,0,11,1,4,0,9,1,0,0],
   [8,0,16,1,14,0,10,1,2,0,2,8,0,12,0,5,0,9,1,0,0],
   [4,0,9,1,0,0,3,1,7,0,16,5,0,11,0,3,0,9,1,9,0],
   [14,0,9,1,0,0,0,0,0,0,0,4,0,9,1,0,0,0,0,0,0],
   [14,0,10,1,2,0,2,0,4,0,4,5,0,9,1,0,0,0,0,0,0],
   [0,0,3,1,7,0,9,1,9,0,9,3,0,11,0,2,0,9,1,9,0],
   [0,0,0,0,0,0,7,1,15,0,5,0,0,3,1,7,0,9,1,9,0],
   [2,0,2,0,4,0,4,0,9,1,9,0,0,0,0,0,0,4,1,9,1],
   [7,0,9,1,9,0,10,0,0,0,9,2,0,10,0,0,0,9,0,9,0],
   [0,0,7,1,15,0,5,1,11,0,1,7,0,9,1,9,0,9,1,9,0],
   [4,0,4,0,9,1,5,0,11,1,3,0,0,7,1,15,0,5,0,10,0],
   [9,0,10,0,0,0,1,1,3,0,12,0,0,0,0,1,0,9,1,9,0],
   [15,0,5,1,11,0,2,0,4,0,6,9,0,10,0,0,0,1,0,2,0],
   [9,1,5,0,11,1,4,0,8,0,10,15,0,5,1,11,0,1,0,2,0]]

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
  [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,0,1].getD (t%period) 0
def originalID (t : Nat) : Nat := [8382,15322,30644,46697,66642,78453,6008,20042,40048,53347,65540,75489,80,13802,27604,46385,66054,72421].getD (t%period) 0
def savedProductID (t : Nat) : Nat := [2931,1956,2433,2561,523,795,1305,1973,2451,2852,317,967,1840,2097,2379,2738,2,2929].getD (t%period) 0
def savedParentID (t : Nat) : Nat := [2931,1956,2433,2561,523,795,1305,1973,2451,2852,317,967,1840,2097,2379,2738,2,2929].getD (t%period) 0
def savedAfterCode (t : Nat) : Nat := [211,8,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0].getD (t%period) 0
def savedGapAfterCode (t : Nat) : Nat := [0,0,210,28,42,0,1,0,0,0,0,0,0,0,196,392,588,0].getD (t%period) 0
def savedSeventeenAfterCode (t : Nat) : Nat := [0,0,0,0,0,0,0,0,197,0,0,0,0,0,0,0,0,0].getD (t%period) 0
def savedAncestorContext (t : Nat) : List Nat :=
  [[2931,2931,0,2931,2931,0,2931,2931,211,2931,2931,2931,2931,1,2931,2931,2931,2931,0,2931,1177,64,1177,1177,0,1177,1177,0,1177,1177,0,1177,1177,1,1177,60,100,127,139,25],
   [1956,1956,0,1956,1956,0,1956,1956,8,1956,1956,1956,1956,0,1956,1956,1956,1956,0,1956,1956,0,1956,1956,0,1956,1956,0,1956,1956,0,1956,1956,2,1956,100,127,139,25,44],
   [2433,2433,0,2433,2433,210,2433,2433,9,2433,2433,2433,2433,0,2433,2433,2433,2433,16781312,2433,2433,0,2433,2433,90,2433,2433,0,2433,2433,72,2433,2433,3,2433,127,139,25,44,68],
   [2561,2561,0,2561,2561,28,2561,2561,0,2561,2561,2561,2561,0,2561,2561,2561,2561,33554432,2561,2561,0,2561,2561,162,2561,2561,0,2561,2561,128,2561,2561,0,2561,139,25,44,68,102],
   [523,523,0,523,523,42,523,523,0,523,523,523,523,0,523,523,523,523,67108864,523,523,0,523,523,243,523,523,0,523,523,192,523,523,0,523,25,44,68,102,129],
   [795,795,0,795,795,0,795,795,0,795,795,795,795,0,795,795,795,795,0,795,795,0,795,795,0,795,795,0,795,795,0,795,795,0,795,44,68,102,129,155],
   [1305,1305,0,1305,1305,1,1305,1305,0,1305,1305,1305,1305,0,1305,1305,1305,1305,1,1305,1305,0,1305,1305,1,1305,1305,0,1305,1305,1,1305,1305,0,1305,68,102,129,155,17],
   [1973,1973,0,1973,1973,0,1973,1973,0,1973,1973,1973,1973,0,1973,1973,1973,1973,0,1973,1973,0,1973,1973,0,1973,1973,0,1973,1973,0,1973,1973,0,1973,102,129,155,17,50],
   [2451,2451,197,2451,2451,0,2451,2451,0,2451,2451,2451,2451,0,2451,2451,2451,2451,4096,2451,2451,0,2451,2451,9,2451,2451,12,2451,2451,0,2451,2451,0,2451,129,155,17,50,91],
   [2852,2852,0,2852,2852,0,2852,2852,0,2852,2852,2852,2852,0,2852,2852,2852,2852,8192,2852,2852,0,2852,2852,18,2852,2852,0,2852,2852,0,2852,2852,0,2852,155,17,50,91,109],
   [317,317,0,317,317,0,317,317,0,317,317,317,317,0,317,317,317,317,16384,317,317,0,317,317,27,317,317,0,317,317,0,317,317,0,317,17,50,91,109,125],
   [967,967,0,967,967,0,967,967,0,967,967,967,967,0,967,967,967,967,0,967,967,0,967,967,0,967,967,0,967,967,0,967,967,0,967,50,91,109,125,148],
   [1840,1840,0,1840,1840,0,1840,1840,0,1840,1840,1840,1840,0,1840,1840,1840,1840,0,1840,1840,1,1840,1840,0,1840,1840,0,1840,1840,0,1840,1840,0,1840,91,109,125,148,0],
   [2097,2097,0,2097,2097,0,2097,2097,0,2097,2097,2097,2097,0,2097,2097,2097,2097,0,2097,2097,2,2097,2097,0,2097,2097,0,2097,2097,0,2097,2097,0,2097,109,125,148,0,41],
   [2379,2379,0,2379,2379,196,2379,2379,0,2379,2379,2379,2379,0,2379,2379,2379,2379,16777216,2379,2379,5,2379,2379,81,2379,2379,0,2379,2379,64,2379,2379,0,2379,125,148,0,41,60],
   [2738,2738,0,2738,2738,392,2738,2738,0,2738,2738,2738,2738,0,2738,2738,2738,2738,0,2738,2738,8,2738,2738,0,2738,2738,0,2738,2738,0,2738,2738,0,2738,148,0,41,60,100],
   [2,2,0,2,2,588,2,2,0,2,2,2,2,0,2,2,2,2,0,2,2,16,2,2,0,2,2,0,2,2,0,2,2,0,2,0,41,60,100,127],
   [2929,2929,0,2929,2929,0,2929,2929,0,2929,2929,2929,2929,0,2929,2929,2929,2929,0,2929,756,32,756,756,0,756,756,0,756,756,0,756,756,0,756,41,60,100,127,139]].getD (t%period) []
def savedFiveRowHistory (t : Nat) : List Nat :=
  [[60,100,127,139,25],
   [100,127,139,25,44],
   [127,139,25,44,68],
   [139,25,44,68,102],
   [25,44,68,102,129],
   [44,68,102,129,155],
   [68,102,129,155,17],
   [102,129,155,17,50],
   [129,155,17,50,91],
   [155,17,50,91,109],
   [17,50,91,109,125],
   [50,91,109,125,148],
   [91,109,125,148,0],
   [109,125,148,0,41],
   [125,148,0,41,60],
   [148,0,41,60,100],
   [0,41,60,100,127],
   [41,60,100,127,139]].getD (t%period) []

/-- Every incoming monitor state is the preceding saved outgoing state,
including the original closing seam after the phase-zero rotation. -/
def monitorState (t : Nat) : PackedState :=
  [⟨0,by decide⟩,⟨211,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩].getD (t%period)
    FiniteFourteenStateEightWordMonitor.packedReset

def gapState (t : Nat) : PackedState :=
  [⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨210,by decide⟩,⟨28,by decide⟩,⟨42,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨196,by decide⟩,⟨392,by decide⟩,⟨588,by decide⟩].getD (t%period)
    FiniteTenRowGapMonitor.packedReset

def seventeenState (t : Nat) : PackedState :=
  [⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨197,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩].getD (t%period)
    FiniteSeventeenTenRowGapMonitor.packedReset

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
    FiniteSeventeenTenRowGapMonitor.packedMonitorOK (seventeenState t) (observation t))

instance (t : Nat) : Decidable (MonitorChecks t) := by
  unfold MonitorChecks FiniteSeventeenTenRowGapMonitor.packedMonitorOK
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
    seventeen_afterCode_mod,observation_mod,window_mod] using hf

theorem infinite_monitor_steps (t : Nat) : MonitorChecks t := by
  have hf := literal_monitor_checks ⟨t%period,Nat.mod_lt _ (by decide)⟩
  change MonitorChecks (t%period) at hf
  simpa only [MonitorChecks,state_mod,state_mod_add,gap_state_mod,
    gap_state_mod_add,seventeen_state_mod,seventeen_state_mod_add,observation_mod] using hf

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
    have hr := (infinite_row_bindings (t+j)).2.2.2.2 c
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
    have hr := (infinite_row_bindings (t+j)).2.2.2.2 c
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
    have hr := (infinite_row_bindings (t+j)).2.2.2.2 c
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
    (fun u => (infinite_monitor_steps u).2.2.1.symm)
    (fun u => (infinite_monitor_steps u).2.2.2) c t hmatch

theorem literal_certificate (p : Index) :
    Certificate (phase6 p.val) (window p.val) :=
  ⟨⟨⟨literal_inherited_certificate p,infinite_no_eight_words p.val⟩,
    infinite_no_ten_row_gap p.val⟩,infinite_no_seventeen_ten_row_gap p.val⟩

theorem infinite_certificate (t : Nat) :
    Certificate (phase6 t) (fun i => cycle (t+i)) :=
  ⟨⟨⟨infinite_inherited_certificate t,infinite_no_eight_words t⟩,
    infinite_no_ten_row_gap t⟩,infinite_no_seventeen_ten_row_gap t⟩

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

/-- One abstract recurrent row stream with all three exact saved monitor
streams. Linked hidden witnesses remain local to each old six-row window;
no hidden physical period or realization is inferred. -/
theorem recurrent_relaxation_witness :
    ∃ W : Nat → Row, ∃ q : Nat → PackedState, ∃ g : Nat → PackedState,
    ∃ z : Nat → PackedState,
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
      (∀ t, W (t+period)=W t) ∧
      (∀ t, q (t+period)=q t) ∧
      (∀ t, g (t+period)=g t) ∧
      (∀ t, z (t+period)=z t) ∧
      (∀ t, lowWCarry (W t)=recordedInlet t) ∧
      (∀ t, originalID t=StationaryGraphCertificate.encode (phase6 t)
        (StationaryTripleProjection.project (W t))) ∧
      ∀ k, (W (period*k+nonreferenceOffset)).x≠
        uniform (period*k+nonreferenceOffset) :=
  ⟨cycle,monitorState,gapState,seventeenState,infinite_certificate,
    fun t => (infinite_monitor_steps t).1,
    fun t => (infinite_monitor_steps t).2.1,
    fun t => (infinite_monitor_steps t).2.2,
    cycle_periodic,monitor_periodic,gap_periodic,seventeen_periodic,
    infinite_recorded_inlets,fun t => (infinite_row_bindings t).1,
    recurrent_nonreference⟩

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

end UniformSixRelaxationProbe.SeventeenTenRowGapProductCycle
