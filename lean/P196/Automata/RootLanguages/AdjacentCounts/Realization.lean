import P196.Automata.RootLanguages.AdjacentCounts.Concatenation

/-! Two-way realization in the actual source and TStep prefix models.
Only finite original-time coefficient/carry data are counted; unused fields
outside the period and mismatch flags introduce no artificial multiplicity. -/
namespace P196.PaperAdjacentCounts

open PaperAdjacentOnes MultiCounterJunction

theorem takeFn_getD_self {α : Type} (xs : List α) (d : α) :
    takeFn xs.length (fun t => xs.getD t d)=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x::takeFn xs.length (fun t => xs.getD t d)=x::xs
    rw [ih]

theorem realizes_traceFn {gs : List Bool} {ss : List Port} {x : Nat} {tr : Trace}
    (h : Realizes gs ss x tr) :
    traceFn gs.length (value tr) (fun t => tr.carries.getD t false)
      (fun t => tr.ports.getD t ⟨0,0,0⟩)=tr := by
  obtain ⟨_,hx,hc,hp⟩ := realizes_lengths h
  refine trace_ext ((value_start h).trans h.start_eq.symm) (value_final h) ?_ ?_ ?_
  · change takeFn gs.length (fun t => tr.coefficients.getD t tr.stop)=tr.coefficients
    rw [← hx]
    exact takeFn_getD_self _ _
  · change takeFn gs.length (fun t => tr.carries.getD t false)=tr.carries
    rw [← hc]
    exact takeFn_getD_self _ _
  · change takeFn gs.length (fun t => tr.ports.getD t ⟨0,0,0⟩)=tr.ports
    rw [← hp]
    exact takeFn_getD_self _ _

def packColumn {p width : Nat} {g : Nat → Bool} (P : PortPrefix p width g) (i : Nat) : Trace :=
  traceFn p (P.coefficient i) (P.carry i) (P.port (i+1))

theorem packColumn_realizes {p width : Nat} {g : Nat → Bool} (P : PortPrefix p width g)
    (i : Nat) (hi : i < width) :
    Realizes (takeFn p g) (takeFn p (P.port i)) (P.coefficient i 0) (packColumn P i) :=
  PaperAdjacentOnes.realizes_pointwise p g (P.port i) (P.coefficient i) (P.carry i)
    (P.port (i+1)) (P.bounded i hi p (Nat.le_refl p)) (P.steps i hi)

def packRoot {p width : Nat} {g : Nat → Bool} (P : PortPrefix p width g) : Trace := packColumn P 0
def packThree {p width : Nat} {g : Nat → Bool} (P : PortPrefix p width g) : Three :=
  ⟨packColumn P 0,packColumn P 1,packColumn P 2⟩

theorem packRoot_history {k width : Nat} (P : PortPrefix (5*k) width overflow)
    (hk : 0 < k) (hw : 1 ≤ width) : RootHistory k (packRoot P) := by
  have hr := packColumn_realizes P 0 (by omega)
  have hin : takeFn (5*k) (P.port 0)=rootSchedule k :=
    takeFn_congr _ _ _ P.canonical
  rw [hin] at hr
  have hp := first_boundaries P.toActual hw 0 hk
  change P.coefficient 0 0=9 at hp
  exact ⟨by change 0 < P.coefficient 0 0; omega,hr,P.closed 0 (by omega)⟩

theorem packThree_history {k width : Nat} (P : PortPrefix (5*k) width overflow)
    (hk : 0 < k) (hw : 3 ≤ width) : ThreeHistory k (packThree P) := by
  have h0 := packColumn_realizes P 0 (by omega)
  have h1 := packColumn_realizes P 1 (by omega)
  have h2 := packColumn_realizes P 2 (by omega)
  have hin : takeFn (5*k) (P.port 0)=rootSchedule k :=
    takeFn_congr _ _ _ P.canonical
  rw [hin] at h0
  have hp := first_boundaries P.toActual (by omega) 0 hk
  change P.coefficient 0 0=9 at hp
  exact ⟨by change 0 < P.coefficient 0 0; omega,h0,P.closed 0 (by omega),
    h1,P.closed 1 (by omega),h2,P.closed 2 (by omega),trivial⟩

theorem root_pack_roundtrip (k : Nat) (tr : Trace) (h : RootHistory k tr) :
    packRoot (rootPrefix k tr h)=tr := by
  have he := realizes_traceFn h.2.1
  rw [schedule_length] at he
  exact he

theorem three_pack_roundtrip (k : Nat) (h : Three) (hh : ThreeHistory k h) :
    packThree (threePrefix k h hh)=h := by
  obtain ⟨_,h0,_,h1,_,h2,_,_⟩ := hh
  apply three_ext
  · have he := realizes_traceFn h0
    rw [schedule_length] at he
    exact he
  · have he := realizes_traceFn h1
    rw [schedule_length] at he
    exact he
  · have he := realizes_traceFn h2
    rw [schedule_length] at he
    exact he

/-- Every original source prefix supplies one of the counted histories,
after completing only its unrecorded nonoverflow partner digits. -/
theorem source_prefix_root_counted {k width : Nat} (P : SourcePrefix (5*k) width overflow)
    (hk : 0 < k) (hw : 1 ≤ width) : packRoot P.toPorts ∈ rootHistories k :=
  (mem_rootHistories k hk _).mpr (packRoot_history P.toPorts hk hw)

theorem source_prefix_three_counted {k width : Nat} (P : SourcePrefix (5*k) width overflow)
    (hk : 0 < k) (hw : 3 ≤ width) : packThree P.toPorts ∈ threeHistories k :=
  (mem_threeHistories k hk _).mpr (packThree_history P.toPorts hk hw)

theorem source_pack_preserves {p width : Nat} {g : Nat → Bool}
    (P : SourcePrefix p width g) (i : Nat) :
    (packColumn P.toPorts i).coefficients=takeFn p (P.coefficient i) ∧
      (packColumn P.toPorts i).carries=takeFn p (P.carry i) := ⟨rfl,rfl⟩

/-- Every exact port realization is also a literal source realization;
the source simply does not inspect nonoverflow partner digits. -/
def sourceOfPorts {p width : Nat} {g : Nat → Bool} (P : PortPrefix p width g) :
    SourcePrefix p width g where
  coefficient := P.coefficient
  port := P.port
  carry := P.carry
  bounded := P.bounded
  closed := P.closed
  steps := fun i hi t ht => sourceStep_of_step (P.steps i hi t ht)
  canonical := P.canonical

theorem sourceOfPorts_pack {p width : Nat} {g : Nat → Bool} (P : PortPrefix p width g)
    (i : Nat) (hi : i < width) :
    packColumn (sourceOfPorts P).toPorts i=packColumn P i := by
  refine trace_ext (a := packColumn (sourceOfPorts P).toPorts i)
    (b := packColumn P i) rfl rfl rfl rfl ?_
  change takeFn p ((sourceOfPorts P).restorePort (i+1))=takeFn p (P.port (i+1))
  apply takeFn_congr
  intro t ht
  dsimp only [SourcePrefix.restorePort,sourceOfPorts]
  cases hg : g t
  · have he := (P.steps i hi t ht).2.2.2.2
    rw [he]
    rfl
  · rfl

/-- Every enumerated root history is realized in the original source
model, with exactly the enumerated finite coefficient/carry data. -/
theorem source_root_realization (k : Nat) (hk : 0 < k) {tr : Trace}
    (hm : tr ∈ rootHistories k) :
    ∃ P : SourcePrefix (5*k) 1 overflow, packRoot P.toPorts=tr := by
  have hh := (mem_rootHistories k hk tr).mp hm
  refine ⟨sourceOfPorts (rootPrefix k tr hh),?_⟩
  exact (sourceOfPorts_pack _ 0 (by decide)).trans (root_pack_roundtrip k tr hh)

/-- Every enumerated three-column history is realized by all three
adjacent original source columns, without a fourth-column premise. -/
theorem source_three_realization (k : Nat) (hk : 0 < k) {h : Three}
    (hm : h ∈ threeHistories k) :
    ∃ P : SourcePrefix (5*k) 3 overflow, packThree P.toPorts=h := by
  have hh := (mem_threeHistories k hk h).mp hm
  refine ⟨sourceOfPorts (threePrefix k h hh),?_⟩
  have he : packThree (sourceOfPorts (threePrefix k h hh)).toPorts=
      packThree (threePrefix k h hh) :=
    three_ext (sourceOfPorts_pack _ 0 (by decide)) (sourceOfPorts_pack _ 1 (by decide))
      (sourceOfPorts_pack _ 2 (by decide))
  exact he.trans (three_pack_roundtrip k h hh)

/-- Recover the actual high-carry choices already present in a TStep
prefix.  This is a semantic extraction, not a recurrence hypothesis. -/
noncomputable def actualPorts {p width : Nat} {g : Nat → Bool} (P : Prefix p width g) :
    PortPrefix p width g := by
  classical
  have hs : ∀ i, i < width → ∀ t, t < p → ∃ c : Bool,
      Step (g t) (project (P.state i t)) (P.coefficient i t) c
        (P.coefficient i (t+1)) (project (P.state (i+1) t)) := by
    intro i hi t ht
    exact step_of_tstep (P.bounded i hi t (by omega)) (P.bounded i hi (t+1) (by omega))
      (P.steps i hi t ht)
  let c : Nat → Nat → Bool := fun i t =>
    if hi : i < width then if ht : t < p then Classical.choose (hs i hi t ht) else false else false
  refine ⟨P.coefficient,fun i t => project (P.state i t),c,P.bounded,P.closed,?_,?_⟩
  · intro i hi t ht
    simpa only [c,dif_pos hi,dif_pos ht] using Classical.choose_spec (hs i hi t ht)
  · intro t ht
    change project (P.state 0 t)=rootPort (g t)
    rw [P.canonical t ht]
    rfl

theorem actual_carry_preserved {p width : Nat} {g : Nat → Bool} (P : Prefix p width g)
    (i t : Nat) (hi : i < width) (ht : t < p) :
    bit ((actualPorts P).carry i t)=(P.state (i+1) t).h := by
  have hs := (actualPorts P).steps i hi t ht
  have he := congrArg Port.high hs.2.2.2.2
  exact he.symm

theorem actual_prefix_three_counted {k width : Nat} (P : Prefix (5*k) width overflow)
    (hk : 0 < k) (hw : 3 ≤ width) : packThree (actualPorts P) ∈ threeHistories k :=
  (mem_threeHistories k hk _).mpr (packThree_history (actualPorts P) hk hw)

theorem actual_prefix_root_counted {k width : Nat} (P : Prefix (5*k) width overflow)
    (hk : 0 < k) (hw : 1 ≤ width) : packRoot (actualPorts P) ∈ rootHistories k :=
  (mem_rootHistories k hk _).mpr (packRoot_history (actualPorts P) hk hw)

end P196.PaperAdjacentCounts
