import P196.Automata.RootLanguages.AdjacentTransferCounts.Counts

/-! Two-way source and actual-TStep realization of the counted histories.
Only observed coefficient/carry data are counted, with exact round trips. -/
namespace P196.PaperAdjacentTransferCounts

open PaperAdjacentOnes PaperAdjacentCounts

def fourPrefix (k : Nat) (h : Four) (hh : FourHistory k h) : PortPrefix (5*k) 4 overflow :=
  columnsPrefix k [h.base.one,h.base.two,h.base.three,h.fourth] (by
    obtain ⟨h3,h4,c4⟩ := hh
    obtain ⟨_,h0,c0,h1,c1,h2,c2,_⟩ := h3
    exact ⟨h0,c0,h1,c1,h2,c2,h4,c4,trivial⟩)

def fivePrefix (k : Nat) (h : Five) (hh : FiveHistory k h) : PortPrefix (5*k) 5 overflow :=
  columnsPrefix k [h.base.base.one,h.base.base.two,h.base.base.three,h.base.fourth,h.fifth] (by
    obtain ⟨⟨h3,h4,c4⟩,h5,c5⟩ := hh
    obtain ⟨_,h0,c0,h1,c1,h2,c2,_⟩ := h3
    exact ⟨h0,c0,h1,c1,h2,c2,h4,c4,h5,c5,trivial⟩)

def packFour {p width : Nat} {g : Nat → Bool} (P : PortPrefix p width g) : Four :=
  ⟨packThree P,packColumn P 3⟩
def packFive {p width : Nat} {g : Nat → Bool} (P : PortPrefix p width g) : Five :=
  ⟨packFour P,packColumn P 4⟩

theorem packFour_history {k width : Nat} (P : PortPrefix (5*k) width overflow)
    (hk : 0 < k) (hw : 4 ≤ width) : FourHistory k (packFour P) :=
  ⟨packThree_history P hk (by omega),packColumn_realizes P 3 (by omega),P.closed 3 (by omega)⟩

theorem packFive_history {k width : Nat} (P : PortPrefix (5*k) width overflow)
    (hk : 0 < k) (hw : 5 ≤ width) : FiveHistory k (packFive P) :=
  ⟨packFour_history P hk (by omega),packColumn_realizes P 4 (by omega),P.closed 4 (by omega)⟩

theorem four_pack_roundtrip (k : Nat) (h : Four) (hh : FourHistory k h) :
    packFour (fourPrefix k h hh)=h := by
  apply four_ext
  · exact three_pack_roundtrip k h.base hh.1
  · have he := realizes_traceFn hh.2.1
    rw [schedule_length] at he
    exact he

theorem five_pack_roundtrip (k : Nat) (h : Five) (hh : FiveHistory k h) :
    packFive (fivePrefix k h hh)=h := by
  apply five_ext
  · exact four_pack_roundtrip k h.base hh.1
  · have he := realizes_traceFn hh.2.1
    rw [schedule_length] at he
    exact he

theorem packFour_sourceOfPorts {p width : Nat} {g : Nat → Bool} (P : PortPrefix p width g)
    (hw : 4 ≤ width) : packFour (sourceOfPorts P).toPorts=packFour P :=
  four_ext (three_ext (sourceOfPorts_pack P 0 (by omega)) (sourceOfPorts_pack P 1 (by omega))
    (sourceOfPorts_pack P 2 (by omega))) (sourceOfPorts_pack P 3 (by omega))

theorem packFive_sourceOfPorts {p width : Nat} {g : Nat → Bool} (P : PortPrefix p width g)
    (hw : 5 ≤ width) : packFive (sourceOfPorts P).toPorts=packFive P :=
  five_ext (packFour_sourceOfPorts P (by omega)) (sourceOfPorts_pack P 4 (by omega))

theorem source_prefix_four_counted {k width : Nat} (P : SourcePrefix (5*k) width overflow)
    (hk : 0 < k) (hw : 4 ≤ width) : packFour P.toPorts ∈ fourHistories k :=
  (mem_fourHistories k hk _).mpr (packFour_history P.toPorts hk hw)

theorem source_prefix_five_counted {k width : Nat} (P : SourcePrefix (5*k) width overflow)
    (hk : 0 < k) (hw : 5 ≤ width) : packFive P.toPorts ∈ fiveHistories k :=
  (mem_fiveHistories k hk _).mpr (packFive_history P.toPorts hk hw)

theorem source_four_realization (k : Nat) (hk : 0 < k) {h : Four}
    (hm : h ∈ fourHistories k) :
    ∃ P : SourcePrefix (5*k) 4 overflow, packFour P.toPorts=h := by
  have hh := (mem_fourHistories k hk h).mp hm
  refine ⟨sourceOfPorts (fourPrefix k h hh),?_⟩
  exact (packFour_sourceOfPorts _ (by decide)).trans (four_pack_roundtrip k h hh)

theorem source_five_realization (k : Nat) (hk : 0 < k) {h : Five}
    (hm : h ∈ fiveHistories k) :
    ∃ P : SourcePrefix (5*k) 5 overflow, packFive P.toPorts=h := by
  have hh := (mem_fiveHistories k hk h).mp hm
  refine ⟨sourceOfPorts (fivePrefix k h hh),?_⟩
  exact (packFive_sourceOfPorts _ (by decide)).trans (five_pack_roundtrip k h hh)

theorem actual_prefix_four_counted {k width : Nat} (P : Prefix (5*k) width overflow)
    (hk : 0 < k) (hw : 4 ≤ width) : packFour (actualPorts P) ∈ fourHistories k :=
  (mem_fourHistories k hk _).mpr (packFour_history (actualPorts P) hk hw)

theorem actual_prefix_five_counted {k width : Nat} (P : Prefix (5*k) width overflow)
    (hk : 0 < k) (hw : 5 ≤ width) : packFive (actualPorts P) ∈ fiveHistories k :=
  (mem_fiveHistories k hk _).mpr (packFive_history (actualPorts P) hk hw)

end P196.PaperAdjacentTransferCounts
