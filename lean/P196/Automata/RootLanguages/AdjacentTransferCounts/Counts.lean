import P196.Automata.RootLanguages.AdjacentTransferCounts.Blocks
import P196.Automata.RootLanguages.AdjacentTransferCounts.Histories

/-! The abstract enumeration is instantiated with the literal four/five
column carry histories; no scalar recurrence is assumed at the endpoints. -/
namespace P196.PaperAdjacentTransferCounts

open PaperAdjacentOnes PaperAdjacentCounts

theorem fourStates_bound {x : Nat} (hx : x ∈ fourStates) : x ≤ 18 := by
  simp [fourStates] at hx
  omega

theorem fiveStates_bound {s : Nat × Nat} (hs : s ∈ fiveStates) : s.1 ≤ 18 ∧ s.2 ≤ 18 := by
  simp only [fiveStates,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl <;> decide

def fourModel : HistoryModel fourGraph Four where
  Run := OpenFour
  BlockValid := fun p => Realizes G (fourthInputs p.a p.b) p.fourth.start p.fourth
  empty := emptyFour
  glue := fun p h => joinFour (blockFour p) h
  first := fun h => h.fourth.start
  head := headFour
  tail := tailFour
  rank := rankFourth
  rank_value := 1
  zero_eq := by
    intro s t h hh
    have he := (openFour_zero s t h).mp hh
    exact he.2
  empty_run := fun s hs => (openFour_zero s s _).mpr ⟨fourStates_bound hs,rfl,rfl⟩
  first_run := fun _ _ _ _ hh => hh.2.1.start_eq
  glue_run := fun _ _ _ _ hp hh => openFour_join hp hh
  split_run := fun _ _ _ _ hh => openFour_split hh
  block_mem := mem_fourEdges
  block_rank := fun _ hp => fourth_rank hp
  vertex_rank := fun _ hs => rankFourth_active hs
  head_glue := fun _ _ _ _ hp hh => headFour_join hp hh
  tail_glue := fun _ _ _ _ hp hh => tailFour_join hp hh

def fiveModel : HistoryModel fiveGraph Five where
  Run := OpenFive
  BlockValid := fun p => Realizes G (fourthInputs p.a p.b) p.fourth.start p.fourth ∧
    Realizes G p.fourth.ports p.fifth.start p.fifth
  empty := emptyFive
  glue := fun p h => joinFive (blockFive p) h
  first := fun h => (h.base.fourth.start,h.fifth.start)
  head := headFive
  tail := tailFive
  rank := rankPair
  rank_value := 1
  zero_eq := by
    intro s t h hh
    exact ((openFive_zero s t h).mp hh).2.2
  empty_run := fun s hs => (openFive_zero s s _).mpr
    ⟨(fiveStates_bound hs).1,(fiveStates_bound hs).2,rfl,rfl⟩
  first_run := fun _ _ _ _ hh => Prod.ext hh.1.2.1.start_eq hh.2.1.start_eq
  glue_run := fun _ _ _ _ hp hh => openFive_join hp.1 hp.2 hh
  split_run := by
    intro k s t h hh
    obtain ⟨p,tail,h4,h5,hs,ht,he⟩ := openFive_split hh
    exact ⟨p,tail,⟨h4,h5⟩,hs,ht,he⟩
  block_mem := by
    intro p
    dsimp only [fiveGraph]
    rw [mem_fiveEdges]
    exact ⟨fun ⟨h4,h5,hs,ht⟩ => ⟨⟨h4,h5⟩,hs,ht⟩,
      fun ⟨⟨h4,h5⟩,hs,ht⟩ => ⟨h4,h5,hs,ht⟩⟩
  block_rank := fun _ hp => fifth_rank hp.1 hp.2
  vertex_rank := fun _ hs => rankPair_active hs
  head_glue := fun _ _ _ _ hp hh => headFive_join hp.1 hp.2 hh
  tail_glue := fun _ _ _ _ hp hh => tailFive_join hp.1 hp.2 hh

def fourHistories (k : Nat) : List Four := fourModel.histories k
def fiveHistories (k : Nat) : List Five := fiveModel.histories k

theorem mem_fourHistories (k : Nat) (hk : 0 < k) (h : Four) :
    h ∈ fourHistories k ↔ FourHistory k h :=
  (fourModel.mem_histories k hk h).trans (four_history_iff k hk h).symm

theorem mem_fiveHistories (k : Nat) (hk : 0 < k) (h : Five) :
    h ∈ fiveHistories k ↔ FiveHistory k h :=
  (fiveModel.mem_histories k hk h).trans (five_history_iff k hk h).symm

theorem fourHistories_length (k : Nat) :
    (fourHistories k).length=matrixTrace fourStates (matPower fourStates fourMatrix k) :=
  (fourModel.histories_length k).trans
    (tracePower_congr fourStates fourGraph.weight fourMatrix (fun _ hs _ ht => four_weights hs ht) k)

theorem fiveHistories_length (k : Nat) :
    (fiveHistories k).length=matrixTrace fiveStates (matPower fiveStates fiveMatrix k) :=
  (fiveModel.histories_length k).trans
    (tracePower_congr fiveStates fiveGraph.weight fiveMatrix (fun _ hs _ ht => five_weights hs ht) k)

theorem exact_four_trace_count (k : Nat) (hk : 0 < k) :
    (fourHistories k).Nodup ∧ (∀ h, h ∈ fourHistories k ↔ FourHistory k h) ∧
      (fourHistories k).length=matrixTrace fourStates (matPower fourStates fourMatrix k) :=
  ⟨fourModel.histories_nodup k,mem_fourHistories k hk,fourHistories_length k⟩

theorem exact_five_trace_count (k : Nat) (hk : 0 < k) :
    (fiveHistories k).Nodup ∧ (∀ h, h ∈ fiveHistories k ↔ FiveHistory k h) ∧
      (fiveHistories k).length=matrixTrace fiveStates (matPower fiveStates fiveMatrix k) :=
  ⟨fiveModel.histories_nodup k,mem_fiveHistories k hk,fiveHistories_length k⟩

end P196.PaperAdjacentTransferCounts
