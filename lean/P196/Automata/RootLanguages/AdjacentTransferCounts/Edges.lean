import P196.Automata.RootLanguages.AdjacentTransferCounts.Walks
import P196.Automata.RootLanguages.AdjacentCounts.Main

/-! Recurrent edges are full carry-labelled paths of the actual Step
relation. Their matrix weights are checked counts of distinct edge data. -/
namespace P196.PaperAdjacentTransferCounts

open PaperAdjacentOnes PaperAdjacentCounts

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

structure FourthPath where
  a : Bool
  b : Bool
  fourth : Trace
  deriving DecidableEq, Repr

def fourStates : List Nat := [6,7,8,9,15,16,17,18]
def fiveStates : List (Nat × Nat) := [(9,9),(15,0),(15,9)]

def rankFourth (x : Nat) : Nat := if x=0 then 2 else if x ∈ fourStates then 1 else 0

private theorem fourth_rank_check : ∀ a b : Bool,
    (allPaths G (fourthInputs a b)).all (fun tr => decide
      (rankFourth tr.stop ≤ rankFourth tr.start ∧
        (rankFourth tr.stop=rankFourth tr.start →
          tr.start ∈ fourStates ∧ tr.stop ∈ fourStates)))=true := by
  decide +kernel

theorem fourth_rank {a b : Bool} {x : Nat} {tr : Trace}
    (h : Realizes G (fourthInputs a b) x tr) :
    rankFourth tr.stop ≤ rankFourth tr.start ∧
      (rankFourth tr.stop=rankFourth tr.start →
        tr.start ∈ fourStates ∧ tr.stop ∈ fourStates) :=
  of_decide_eq_true ((List.all_eq_true.mp (fourth_rank_check a b)) tr (mem_allPaths h))

theorem rankFourth_active {x : Nat} (hx : x ∈ fourStates) : rankFourth x=1 := by
  have hn : x≠0 := by
    intro he
    subst x
    exact (by decide : ¬ 0 ∈ fourStates) hx
  simp [rankFourth,hn,hx]

def fourEdges : List FourthPath := [false,true].flatMap fun a =>
  [false,true].flatMap fun b => fourStates.flatMap fun x =>
    ((paths G (fourthInputs a b) x).filter fun tr => decide (tr.stop ∈ fourStates)).map
      fun tr => ⟨a,b,tr⟩

theorem mem_fourEdges (p : FourthPath) : p ∈ fourEdges ↔
    Realizes G (fourthInputs p.a p.b) p.fourth.start p.fourth ∧
      p.fourth.start ∈ fourStates ∧ p.fourth.stop ∈ fourStates := by
  constructor
  · intro hp
    obtain ⟨a,_,b,_,x,hx,tr,ht,he⟩ :=
      (by simpa only [fourEdges,List.mem_flatMap,List.mem_map] using hp :
        ∃ a, a ∈ [false,true] ∧ ∃ b, b ∈ [false,true] ∧ ∃ x, x ∈ fourStates ∧
        ∃ tr, tr ∈ (paths G (fourthInputs a b) x).filter (fun tr => decide (tr.stop ∈ fourStates)) ∧
          (⟨a,b,tr⟩ : FourthPath)=p)
    subst p
    obtain ⟨hr,hstop⟩ := List.mem_filter.mp ht
    have hreal := (mem_paths G (fourthInputs a b) x tr).mp hr
    exact ⟨by simpa only [hreal.start_eq] using hreal,
      by simpa only [hreal.start_eq] using hx,of_decide_eq_true hstop⟩
  · rintro ⟨hr,hstart,hstop⟩
    simp only [fourEdges,List.mem_flatMap,List.mem_map]
    refine ⟨p.a,by cases p.a <;> simp,p.b,by cases p.b <;> simp,
      p.fourth.start,hstart,p.fourth,?_,?_⟩
    · exact List.mem_filter.mpr ⟨(mem_paths _ _ _ _).mpr hr,decide_eq_true hstop⟩
    · cases p; rfl

theorem fourEdges_nodup : fourEdges.Nodup := by decide +kernel
theorem fourEdges_length : fourEdges.length=80 := by decide +kernel

def fourGraph : FiniteGraph Nat FourthPath where
  vertices := fourStates
  edges := fourEdges
  source := fun p => p.fourth.start
  target := fun p => p.fourth.stop
  vertices_nodup := by decide
  edges_nodup := fourEdges_nodup
  edge_vertices := fun p hp => (mem_fourEdges p).mp hp |>.2

def fiveEdges : List FifthPath := [false,true].flatMap fun a =>
  [false,true].flatMap fun b => fiveStates.flatMap fun xy =>
    (paths G (fourthInputs a b) xy.1).flatMap fun fourth =>
      ((paths G fourth.ports xy.2).filter fun fifth =>
        decide ((fourth.stop,fifth.stop) ∈ fiveStates)).map fun fifth => ⟨a,b,fourth,fifth⟩

theorem mem_fiveEdges (p : FifthPath) : p ∈ fiveEdges ↔
    Realizes G (fourthInputs p.a p.b) p.fourth.start p.fourth ∧
      Realizes G p.fourth.ports p.fifth.start p.fifth ∧
      (p.fourth.start,p.fifth.start) ∈ fiveStates ∧
      (p.fourth.stop,p.fifth.stop) ∈ fiveStates := by
  constructor
  · intro hp
    obtain ⟨a,_,b,_,xy,hxy,fourth,h4,fifth,h5,he⟩ :=
      (by simpa only [fiveEdges,List.mem_flatMap,List.mem_map] using hp :
        ∃ a, a ∈ [false,true] ∧ ∃ b, b ∈ [false,true] ∧ ∃ xy, xy ∈ fiveStates ∧
        ∃ fourth, fourth ∈ paths G (fourthInputs a b) xy.1 ∧
        ∃ fifth, fifth ∈ (paths G fourth.ports xy.2).filter
          (fun fifth => decide ((fourth.stop,fifth.stop) ∈ fiveStates)) ∧
          (⟨a,b,fourth,fifth⟩ : FifthPath)=p)
    subst p
    obtain ⟨h5,hstop⟩ := List.mem_filter.mp h5
    have hr4 := (mem_paths _ _ _ _).mp h4
    have hr5 := (mem_paths _ _ _ _).mp h5
    exact ⟨by simpa only [hr4.start_eq] using hr4,
      by simpa only [hr5.start_eq] using hr5,
      by simpa only [hr4.start_eq,hr5.start_eq] using hxy,of_decide_eq_true hstop⟩
  · rintro ⟨h4,h5,hs,ht⟩
    simp only [fiveEdges,List.mem_flatMap,List.mem_map]
    refine ⟨p.a,by cases p.a <;> simp,p.b,by cases p.b <;> simp,
      (p.fourth.start,p.fifth.start),hs,p.fourth,(mem_paths _ _ _ _).mpr h4,
      p.fifth,?_,?_⟩
    · exact List.mem_filter.mpr ⟨(mem_paths _ _ _ _).mpr h5,decide_eq_true ht⟩
    · cases p; rfl

theorem fiveEdges_nodup : fiveEdges.Nodup := by decide +kernel
theorem fiveEdges_length : fiveEdges.length=8 := by decide +kernel

theorem fiveStates_iff (x y : Nat) : (x,y) ∈ fiveStates ↔ inS x y := by
  simp only [fiveStates,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,inS]
  omega

def rankPair (s : Nat × Nat) : Nat := rankFifth s.1 s.2

theorem rankPair_active {s : Nat × Nat} (hs : s ∈ fiveStates) : rankPair s=1 := by
  simp only [fiveStates,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl <;> decide

theorem fifth_rank {a b : Bool} {x y : Nat} {fourth fifth : Trace}
    (h4 : Realizes G (fourthInputs a b) x fourth)
    (h5 : Realizes G fourth.ports y fifth) :
    rankPair (fourth.stop,fifth.stop) ≤ rankPair (fourth.start,fifth.start) ∧
      (rankPair (fourth.stop,fifth.stop)=rankPair (fourth.start,fifth.start) →
        (fourth.start,fifth.start) ∈ fiveStates ∧ (fourth.stop,fifth.stop) ∈ fiveStates) := by
  have hm : (⟨a,b,fourth,fifth⟩ : FifthPath) ∈ fifthPaths :=
    (mem_fifthPaths_iff _).mpr ⟨by simpa only [h4.start_eq] using h4,
      by simpa only [h5.start_eq] using h5⟩
  have hr := fifth_transfer hm
  exact ⟨hr.1,fun he => ⟨(fiveStates_iff _ _).mpr (hr.2 he).1,
    (fiveStates_iff _ _).mpr (hr.2 he).2⟩⟩

def fiveGraph : FiniteGraph (Nat × Nat) FifthPath where
  vertices := fiveStates
  edges := fiveEdges
  source := fun p => (p.fourth.start,p.fifth.start)
  target := fun p => (p.fourth.stop,p.fifth.stop)
  vertices_nodup := by decide
  edges_nodup := fiveEdges_nodup
  edge_vertices := fun p hp => (mem_fiveEdges p).mp hp |>.2.2

def fourRows : List (List Nat) :=
  [[0,0,0,4,0,0,0,0],
   [4,4,4,0,0,0,0,0],
   [0,0,0,4,4,4,0,0],
   [0,0,0,4,2,2,2,2],
   [0,0,0,4,0,0,0,0],
   [4,4,4,0,0,0,0,0],
   [0,0,0,4,4,4,0,0],
   [0,0,0,4,0,0,4,4]]

def fiveRows : List (List Nat) := [[0,1,1],[4,0,0],[2,0,0]]

def fourMatrix (s t : Nat) : Nat := (fourRows.getD (fourStates.idxOf s) []).getD (fourStates.idxOf t) 0
def fiveMatrix (s t : Nat × Nat) : Nat := (fiveRows.getD (fiveStates.idxOf s) []).getD (fiveStates.idxOf t) 0

private theorem four_weights_check : fourStates.all (fun s => fourStates.all
    (fun t => decide (fourGraph.weight s t=fourMatrix s t)))=true := by decide +kernel

private theorem five_weights_check : fiveStates.all (fun s => fiveStates.all
    (fun t => decide (fiveGraph.weight s t=fiveMatrix s t)))=true := by decide +kernel

theorem four_weights {s t : Nat} (hs : s ∈ fourStates) (ht : t ∈ fourStates) :
    fourGraph.weight s t=fourMatrix s t :=
  of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp four_weights_check) s hs)) t ht)

theorem five_weights {s t : Nat × Nat} (hs : s ∈ fiveStates) (ht : t ∈ fiveStates) :
    fiveGraph.weight s t=fiveMatrix s t :=
  of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp five_weights_check) s hs)) t ht)

end P196.PaperAdjacentTransferCounts
