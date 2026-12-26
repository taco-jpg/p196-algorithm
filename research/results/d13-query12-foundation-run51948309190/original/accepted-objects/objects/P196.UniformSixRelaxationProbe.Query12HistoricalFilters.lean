import P196.UniformSixRelaxationProbe.Query12ParentSuccessor.Checker
import P196.UniformSixRelaxationProbe.EvenEightSixteenHighInlet
import P196.UniformSixRelaxationProbe.SharedPredecessorSixWithGap

/-! Two historical physical filters missing from the five-way successor
contract. The old Checker, Recorded data and Pilot statements are unchanged.
The new row contract keeps both extra guards explicit. No monitor Allowed
negation is asserted for the eight arrows: their original monitor fallback
was only LEAN_CHECK_PENDING.

The gap corollary uses one SAME witness from the accepted guarded collector.
It does not decide existential support or repeat a finite support search.
All concrete source/target IDs below are original saved records. -/
namespace UniformSixRelaxationProbe.Query12HistoricalFilters

open OriginalSeedQuery12Successor SavedSixSuccessorCoverage
open OriginalSeedQuery12Tuple
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def HighInletHit (p : SixPorts) : Prop :=
  p.a0=8 ∧ p.a1=16 ∧ p.a2=14 ∧ p.a3=9 ∧ p.a4=0 ∧ p.a5=0 ∧
  p.l0=0 ∧ p.l1=1 ∧ p.l2=1 ∧ p.l3=1 ∧ p.l4=0

def GapHit (p : SixPorts) : Prop :=
  p.a0=9 ∧ p.a1=0 ∧ p.a2=2 ∧ p.a3=2 ∧ p.a4=4 ∧ p.a5≤9 ∧
  p.l0=1 ∧ p.l1=1 ∧ p.l2=0 ∧ p.l3=0 ∧
  p.h0=0 ∧ p.h1=0 ∧ p.h2=0 ∧ p.h3=0 ∧ p.h4=0

def GapOK (p : SixPorts) : Prop :=
  SharedPredecessorSixWithGap.Supported
    p.a0 p.a1 p.a2 p.a3 p.a4 p.a5
    p.l0 p.l1 p.l2 p.l3 p.l4 p.h0 p.h1 p.h2 p.h3 p.h4

def HighInletClear (s t : Original) : Prop :=
  EvenStart s → ∀ k : Fin 3, ¬ HighInletHit (edgePorts s t k)

def GapClear (s t : Original) : Prop :=
  EvenStart s → ∀ k : Fin 3, GapOK (edgePorts s t k)

instance highInletHitDecidable (p : SixPorts) : Decidable (HighInletHit p) := by
  unfold HighInletHit
  infer_instance

instance gapHitDecidable (p : SixPorts) : Decidable (GapHit p) := by
  unfold GapHit
  infer_instance

/-- A new arithmetic corollary of the accepted SAME-witness gap relation.
The first four observed inlets are fixed; the fifth remains arbitrary.
The old accepted relation and generic gap theorem are not reproved. -/
theorem gap_terminal_lower (a5 l4 : Nat)
    (hs : SharedPredecessorSixWithGap.Supported
      9 0 2 2 4 a5 1 1 0 0 l4 0 0 0 0 0) : 11≤a5 := by
  rcases hs with ⟨v0,hv0,k0,hk0,v1,hv1,k1,hk1,v2,hv2,k2,hk2,
    v3,hv3,k3,hk3,v4,hv4,k4,hk4,hbody,hgap⟩
  rcases hbody with ⟨hl0,hl1,hl2,hl3,hl4,he0,he2,he4,
    hlo0,hhi0,hu1,hlo2,hhi2,hu3,_hoddLow,_hoddHigh⟩
  have hv0ten : v0=10 := by omega
  have hv2zero : v2=0 := by omega
  have hv1ten : v1=10 := by omega
  have hk1zero : k1=0 := by omega
  have hv3lower : 8≤v3 := by
    rw [hv0ten,hv1ten,hv2zero,hk1zero] at hgap
    change (1≤1 → 6≤9 → 9≤9 → 10≤10 → 10≤13 → 0=0 →
      8≤v3 ∧ v3≤10) at hgap
    exact (hgap (by omega) (by omega) (by omega)
      (by omega) (by omega) rfl).1
  have hv4lower : 16≤v4 := by omega
  have hl4one : l4=1 := by omega
  omega

theorem gap_hit_not_supported (p : SixPorts) (hp : GapHit p) : ¬ GapOK p := by
  rcases hp with ⟨ha0,ha1,ha2,ha3,ha4,ha5,hl0,hl1,hl2,hl3,
    hh0,hh1,hh2,hh3,hh4⟩
  intro hs
  have hbound := gap_terminal_lower p.a5 p.l4
    (by simpa only [GapOK,ha0,ha1,ha2,ha3,ha4,hl0,hl1,hl2,hl3,
      hh0,hh1,hh2,hh3,hh4] using hs)
  omega

/-- Actual six-row values and five source ports of one fixed physical column. -/
def physicalPorts (E : Nat → MWEdge) (t c : Nat) : SixPorts :=
  ⟨Fields.column E t (c-1),Fields.column E (t+1) (c-1),
    Fields.column E (t+2) (c-1),Fields.column E (t+3) (c-1),
    Fields.column E (t+4) (c-1),Fields.column E (t+5) (c-1),
    Fields.inlet E t (c-1),Fields.inlet E (t+1) (c-1),
    Fields.inlet E (t+2) (c-1),Fields.inlet E (t+3) (c-1),
    Fields.inlet E (t+4) (c-1),
    Fields.high E t (c-1),Fields.high E (t+1) (c-1),
    Fields.high E (t+2) (c-1),Fields.high E (t+3) (c-1),
    Fields.high E (t+4) (c-1)⟩

theorem fields_high_inlet_clear {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+5≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+5 → origin u+4≤c) :
    ¬ HighInletHit (physicalPorts E t c) := by
  intro hp
  rcases hp with ⟨ha0,ha1,ha2,ha3,ha4,ha5,hl0,hl1,hl2,hl3,hl4⟩
  exact EvenEightSixteenHighInlet.no_even_eight_sixteen_fourteen_nine_zero_zero_high
    E h t c ht hc heven ho ha0 ha1 ha2 ha3 ha4 ha5 hl0 hl1 hl2 hl3 hl4

theorem fields_gap_ok {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+5≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+5 → origin u+4≤c) :
    GapOK (physicalPorts E t c) := by
  exact SharedPredecessorSixWithGap.fields_supported E h t c ht hc heven ho

/-- Exact source history and the SAME incoming row must supply every port.
No independent existential witness is substituted for the physical one.
The common K guard covers W/Z/X at c=K+1,K+2,K+3. -/
theorem fields_historical_clear {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (time K : Nat)
    (ht : time+5≤T) (hc : K+5<M) (heven : time%2=0)
    (ho : ∀ u, time≤u → u≤time+5 → origin u+3≤K)
    (s t : Original)
    (hports : ∀ k : Fin 3, edgePorts s t k=physicalPorts E time (K+k.val+1)) :
    HighInletClear s t ∧ GapClear s t := by
  constructor
  · intro _hstart k
    have hk : k.val<3 := k.isLt
    rw [hports k]
    exact fields_high_inlet_clear E h time (K+k.val+1) ht
      (by omega) heven (fun u hu hv => by have hku := ho u hu hv; omega)
  · intro _hstart k
    have hk : k.val<3 := k.isLt
    rw [hports k]
    exact fields_gap_ok E h time (K+k.val+1) ht
      (by omega) heven (fun u hu hv => by have hku := ho u hu hv; omega)

/-- The original five-way disposition is embedded without changing its type. -/
inductive Disposition where
  | inherited (old : Query12ParentSuccessor.Checker.Disposition)
  | highInlet (column : Fin 3)
  | gap (column : Fin 3)

def Checked (p : Parent) (t : Original) : Disposition → Prop
  | .inherited old => Query12ParentSuccessor.Checker.Checked p t old
  | .highInlet k =>
      EvenStart (Query12ParentSuccessor.origin p) ∧
      HighInletHit (edgePorts (Query12ParentSuccessor.origin p) t k)
  | .gap k =>
      EvenStart (Query12ParentSuccessor.origin p) ∧
      GapHit (edgePorts (Query12ParentSuccessor.origin p) t k)

instance checkedDecidable (p : Parent) (t : Original) (d : Disposition) :
    Decidable (Checked p t d) := by
  cases d <;>
    dsimp only [Checked,EvenStart,HighInletHit,GapHit] <;>
    infer_instance

def RowComplete (p : Parent) : Prop :=
  ∀ t : Original, t ∈ SavedSixSuccessorTables.S.outgoing
      (Query12ParentSuccessor.origin p) →
    ElevenClear (Query12ParentSuccessor.origin p) t →
    SixteenClear (Query12ParentSuccessor.origin p) t →
    LinkedClear (Query12ParentSuccessor.origin p) t →
    HighInletClear (Query12ParentSuccessor.origin p) t →
    GapClear (Query12ParentSuccessor.origin p) t →
    FiniteInheritedEightAdmission.Allowed (parentState p) (incoming t) →
    ∃ v : Parent, v ∈ SavedQuery13ProductCoverage.parentOutgoing p ∧
      Query12ParentSuccessor.origin v=t ∧
      parentState v=FiniteInheritedEightAdmission.step (parentState p) (incoming t)

/-- Every already-established old Pilot row retains its exact statement. -/
theorem row_complete_of_old (p : Parent)
    (h : OriginalSeedQuery12Successor.RowComplete Query12ParentSuccessor.origin p) :
    RowComplete p := by
  intro t ht h11 h16 hlinked _hhigh _hgap ha
  exact h t ht h11 h16 hlinked ha

theorem checked_sound (p : Parent) (t : Original) (d : Disposition)
    (h : Checked p t d)
    (h11 : ElevenClear (Query12ParentSuccessor.origin p) t)
    (h16 : SixteenClear (Query12ParentSuccessor.origin p) t)
    (hlinked : LinkedClear (Query12ParentSuccessor.origin p) t)
    (hhigh : HighInletClear (Query12ParentSuccessor.origin p) t)
    (hgap : GapClear (Query12ParentSuccessor.origin p) t)
    (ha : FiniteInheritedEightAdmission.Allowed (parentState p) (incoming t)) :
    ∃ v : Parent, v ∈ SavedQuery13ProductCoverage.parentOutgoing p ∧
      Query12ParentSuccessor.origin v=t ∧
      parentState v=FiniteInheritedEightAdmission.step (parentState p) (incoming t) := by
  cases d with
  | inherited old =>
    have hd := Query12ParentSuccessor.Checker.checked_disposition p t old h
    rcases hd with hbad | hbad | hbad | hbad | hgood
    · obtain ⟨k,he,hh⟩ := hbad
      exact False.elim (h11 he k hh)
    · obtain ⟨k,he,hh⟩ := hbad
      exact False.elim (h16 he k hh)
    · obtain ⟨k,he,hh⟩ := hbad
      exact False.elim (hh (hlinked he k))
    · exact False.elim (hbad ha)
    · exact hgood
  | highInlet k =>
    exact False.elim (hhigh h.1 k h.2)
  | gap k =>
    exact False.elim
      (gap_hit_not_supported (edgePorts (Query12ParentSuccessor.origin p) t k)
        h.2 (hgap h.1 k))

def RowCheck (p : Parent) (entries : List (Original × Disposition)) : Prop :=
  (SavedSixSuccessorTables.S.outgoing (Query12ParentSuccessor.origin p)).all (fun t =>
    entries.any (fun q => decide (q.1=t ∧ Checked p t q.2)))=true

instance rowCheckDecidable (p : Parent) (entries : List (Original × Disposition)) :
    Decidable (RowCheck p entries) := by
  unfold RowCheck
  infer_instance

theorem row_complete_of_check (p : Parent)
    (entries : List (Original × Disposition)) (h : RowCheck p entries) :
    RowComplete p := by
  intro t ht h11 h16 hlinked hhigh hgap ha
  have he := List.all_eq_true.mp h t ht
  obtain ⟨q,_hq,hchecked⟩ := List.any_eq_true.mp he
  have hc : q.1=t ∧ Checked p t q.2 := of_decide_eq_true hchecked
  exact checked_sound p t q.2 hc.2 h11 h16 hlinked hhigh hgap ha

structure Certificate : Prop where
  rows : ∀ p : Parent, RowComplete p

theorem exact_parent_successor (C : Certificate) (p : Parent) (t : Original)
    (harr : t ∈ SavedSixSuccessorTables.S.outgoing (Query12ParentSuccessor.origin p))
    (h11 : ElevenClear (Query12ParentSuccessor.origin p) t)
    (h16 : SixteenClear (Query12ParentSuccessor.origin p) t)
    (hlinked : LinkedClear (Query12ParentSuccessor.origin p) t)
    (hhigh : HighInletClear (Query12ParentSuccessor.origin p) t)
    (hgap : GapClear (Query12ParentSuccessor.origin p) t)
    (hallow : FiniteInheritedEightEncoding.Allowed (parentMonitor p) (incoming t)) :
    ∃ v : Parent, v ∈ SavedQuery13ProductCoverage.parentOutgoing p ∧
      Query12ParentSuccessor.origin v=t ∧
      SavedQuery13ProductCoverage.parentHistory v=(SavedFourHistoryTables.D.seed t).word.at ∧
      parentMonitor v=FiniteInheritedEightEncoding.delta (parentMonitor p) (incoming t) := by
  have ha : FiniteInheritedEightAdmission.Allowed (parentState p) (incoming t) := by
    simpa only [FiniteInheritedEightEncoding.Allowed,parentMonitor,
      FiniteInheritedEightEncoding.decode_encode] using hallow
  obtain ⟨v,hv,hproject,hstep⟩ := C.rows p t harr h11 h16 hlinked hhigh hgap ha
  refine ⟨v,hv,hproject,?_,?_⟩
  · rw [Query12ParentSuccessor.history_binding v,hproject]
  · simp only [parentMonitor,FiniteInheritedEightEncoding.delta,
      FiniteInheritedEightEncoding.decode_encode,hstep]

/-- The strengthened row certificate yields the same original ID, history
and entire encoded eight-state successor under the full physical guards. -/
theorem fields_exact_parent_successor {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (time K : Nat)
    (ht : time+5≤T) (hc : K+5<M) (heven : time%2=0)
    (ho : ∀ u, time≤u → u≤time+5 → origin u+3≤K)
    (C : Certificate) (p : Parent) (t : Original)
    (hports : ∀ k : Fin 3,
      edgePorts (Query12ParentSuccessor.origin p) t k=physicalPorts E time (K+k.val+1))
    (harr : t ∈ SavedSixSuccessorTables.S.outgoing (Query12ParentSuccessor.origin p))
    (h11 : ElevenClear (Query12ParentSuccessor.origin p) t)
    (h16 : SixteenClear (Query12ParentSuccessor.origin p) t)
    (hlinked : LinkedClear (Query12ParentSuccessor.origin p) t)
    (hallow : FiniteInheritedEightEncoding.Allowed (parentMonitor p) (incoming t)) :
    ∃ v : Parent, v ∈ SavedQuery13ProductCoverage.parentOutgoing p ∧
      Query12ParentSuccessor.origin v=t ∧
      SavedQuery13ProductCoverage.parentHistory v=(SavedFourHistoryTables.D.seed t).word.at ∧
      parentMonitor v=FiniteInheritedEightEncoding.delta (parentMonitor p) (incoming t) := by
  have hh := fields_historical_clear E h time K ht hc heven ho
    (Query12ParentSuccessor.origin p) t hports
  exact exact_parent_successor C p t harr h11 h16 hlinked hh.1 hh.2 hallow

/-- These finite decisions read only original literal row/port equalities.
They never decide monitor Allowed or existential six-row support. -/
theorem parent1443_target2117 :
    Checked 1443 2117 (.highInlet 0) := by decide +kernel

theorem parent1519_target2117 :
    Checked 1519 2117 (.highInlet 0) := by decide +kernel

theorem parent2293_target2475 :
    Checked 2293 2475 (.gap 0) := by decide +kernel

theorem parent2293_target2476 :
    Checked 2293 2476 (.gap 0) := by decide +kernel

theorem parent2293_target2477 :
    Checked 2293 2477 (.gap 0) := by decide +kernel

theorem parent2294_target2478 :
    Checked 2294 2478 (.gap 0) := by decide +kernel

theorem parent2294_target2479 :
    Checked 2294 2479 (.gap 0) := by decide +kernel

theorem parent2294_target2480 :
    Checked 2294 2480 (.gap 0) := by decide +kernel

end UniformSixRelaxationProbe.Query12HistoricalFilters

#print axioms UniformSixRelaxationProbe.Query12HistoricalFilters.gap_terminal_lower
#print axioms UniformSixRelaxationProbe.Query12HistoricalFilters.gap_hit_not_supported
#print axioms UniformSixRelaxationProbe.Query12HistoricalFilters.fields_high_inlet_clear
#print axioms UniformSixRelaxationProbe.Query12HistoricalFilters.fields_gap_ok
#print axioms UniformSixRelaxationProbe.Query12HistoricalFilters.fields_historical_clear
#print axioms UniformSixRelaxationProbe.Query12HistoricalFilters.row_complete_of_old
#print axioms UniformSixRelaxationProbe.Query12HistoricalFilters.checked_sound
#print axioms UniformSixRelaxationProbe.Query12HistoricalFilters.row_complete_of_check
#print axioms UniformSixRelaxationProbe.Query12HistoricalFilters.exact_parent_successor
#print axioms UniformSixRelaxationProbe.Query12HistoricalFilters.fields_exact_parent_successor
#print axioms UniformSixRelaxationProbe.Query12HistoricalFilters.parent1443_target2117
#print axioms UniformSixRelaxationProbe.Query12HistoricalFilters.parent1519_target2117
#print axioms UniformSixRelaxationProbe.Query12HistoricalFilters.parent2293_target2475
#print axioms UniformSixRelaxationProbe.Query12HistoricalFilters.parent2293_target2476
#print axioms UniformSixRelaxationProbe.Query12HistoricalFilters.parent2293_target2477
#print axioms UniformSixRelaxationProbe.Query12HistoricalFilters.parent2294_target2478
#print axioms UniformSixRelaxationProbe.Query12HistoricalFilters.parent2294_target2479
#print axioms UniformSixRelaxationProbe.Query12HistoricalFilters.parent2294_target2480
