import P196.V3ProtectedFront.PostContactOneCell

/-! The union of all24 saved prefixes has no coherent one-cell continuation.

Acceptance includes every saved row, including the row1-to-row10 jump.
The finite check derives the correct actual phase relation instead of imposing
a prescribed row order. The existing symmetric recut and ordinary width
preservation are imported unchanged from the compiled OneCell adapter.
-/
namespace V3ProtectedFront.PostContactUnion
open Agent120.Neutral LatticeBand P8UniversalPump P8SharpShield
open V3ProtectedFront.Window V3ProtectedFront.Observation
open V3ProtectedFront.AfterContact V3ProtectedFront.PostContactClockAbstract
open V3ProtectedFront.PostContactOneCell
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def identify (W : List Nat) : Option Nat :=
  (List.range 24).find? (fun j => (cycleRows.getD j [])==W)

def rankRows : List (List Nat) := [
  [3,3,3,3,3,5,2,2,2,2,0,0,0,0,0,0,0,0,0],
  [4,2,2,2,4,2,2,2,2,2,2,2,2,2,4,1,1,1,1],
  [11,3,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1],
  [2,2,10,10,2,2,10,10,10,2,0,0,0,0,0,0,0,0,0],
  [1,1,1,1,1,9,9,7,9,1,1,1,1,1,9,9,7,9,7],
  [0,0,0,0,0,0,0,0,0,8,8,6,8,6,8,6,4,8,6],
  [7,5,5,3,3,7,5,5,1,7,5,5,3,3,7,5,5,1,1],
  [2,2,6,4,4,2,2,6,4,4,0,0,0,0,0,0,0,0,0],
  [1,1,1,1,1,5,3,3,3,1,1,1,1,1,5,3,3,3,3],
  [0,0,0,0,0,0,0,0,0,4,2,2,2,2,4,1,1,1,1],
  [1,1,1,1,1,1,1,1,1,3,0,0,0,0,0,0,0,0,0],
  [13,4,2,2,13,8,4,2,2,2,0,0,0,0,0,0,0,0,0],
  [12,7,3,3,1,1,1,1,1,12,7,3,3,1,1,1,1,1,1],
  [11,11,6,4,11,11,11,6,2,2,0,0,0,0,0,0,0,0,0],
  [5,10,5,10,5,5,3,1,1,10,10,5,10,5,5,3,1,1,1],
  [4,5,9,4,9,4,9,4,4,2,0,0,0,0,0,0,0,0,0],
  [3,3,3,4,8,3,3,3,1,8,3,3,4,8,3,3,3,1,1],
  [3,7,2,2,2,3,7,2,2,2,0,0,0,0,0,0,0,0,0],
  [2,2,2,6,1,1,1,1,1,1,2,2,6,1,1,1,1,1,1],
  [2,2,2,2,5,1,1,1,1,5,0,0,0,0,0,0,0,0,0],
  [1,1,1,1,1,1,1,1,1,4,0,0,0,0,0,0,0,0,0],
  [6,8,5,3,3,8,5,3,3,3,0,0,0,0,0,0,0,0,0],
  [5,5,7,4,4,2,2,2,2,2,5,7,4,4,2,2,2,2,2],
  [4,4,6,3,3,1,1,1,1,1,0,0,0,0,0,0,0,0,0]]

def rankAt (i x : Nat) : Nat := (rankRows.getD i []).getD x 0

def PhaseCheck (i : Fin 24) : Prop :=
  identify (row i)=some i.val ∧
  ∀ x : Fin 19,
    rankAt i.val x.val≤13 ∧ (i.val=0 → rankAt i.val x.val≤5) ∧
    ∀ h : Fin 2,
      match identify ((output i x.val h.val).take 37) with
      | none => True
      | some j => j<24 ∧ j%8=(i.val+1)%8 ∧
          rankAt j (gv (output i x.val h.val) 37)<rankAt i.val x.val

/-- Computable decision for the target lookup; no classical instance. -/
private instance branch_decidable (i : Fin 24) (x h : Nat) :
    Decidable (match identify ((output i x h).take 37) with
      | none => True
      | some j => j<24 ∧ j%8=(i.val+1)%8 ∧
          rankAt j (gv (output i x h) 37)<rankAt i.val x) := by
  cases identify ((output i x h).take 37) <;> infer_instance

private theorem checked_0 : PhaseCheck ⟨0,by decide⟩ := by
  unfold PhaseCheck
  decide +kernel

private theorem checked_1 : PhaseCheck ⟨1,by decide⟩ := by
  unfold PhaseCheck
  decide +kernel

private theorem checked_2 : PhaseCheck ⟨2,by decide⟩ := by
  unfold PhaseCheck
  decide +kernel

private theorem checked_3 : PhaseCheck ⟨3,by decide⟩ := by
  unfold PhaseCheck
  decide +kernel

private theorem checked_4 : PhaseCheck ⟨4,by decide⟩ := by
  unfold PhaseCheck
  decide +kernel

private theorem checked_5 : PhaseCheck ⟨5,by decide⟩ := by
  unfold PhaseCheck
  decide +kernel

private theorem checked_6 : PhaseCheck ⟨6,by decide⟩ := by
  unfold PhaseCheck
  decide +kernel

private theorem checked_7 : PhaseCheck ⟨7,by decide⟩ := by
  unfold PhaseCheck
  decide +kernel

private theorem checked_8 : PhaseCheck ⟨8,by decide⟩ := by
  unfold PhaseCheck
  decide +kernel

private theorem checked_9 : PhaseCheck ⟨9,by decide⟩ := by
  unfold PhaseCheck
  decide +kernel

private theorem checked_10 : PhaseCheck ⟨10,by decide⟩ := by
  unfold PhaseCheck
  decide +kernel

private theorem checked_11 : PhaseCheck ⟨11,by decide⟩ := by
  unfold PhaseCheck
  decide +kernel

private theorem checked_12 : PhaseCheck ⟨12,by decide⟩ := by
  unfold PhaseCheck
  decide +kernel

private theorem checked_13 : PhaseCheck ⟨13,by decide⟩ := by
  unfold PhaseCheck
  decide +kernel

private theorem checked_14 : PhaseCheck ⟨14,by decide⟩ := by
  unfold PhaseCheck
  decide +kernel

private theorem checked_15 : PhaseCheck ⟨15,by decide⟩ := by
  unfold PhaseCheck
  decide +kernel

private theorem checked_16 : PhaseCheck ⟨16,by decide⟩ := by
  unfold PhaseCheck
  decide +kernel

private theorem checked_17 : PhaseCheck ⟨17,by decide⟩ := by
  unfold PhaseCheck
  decide +kernel

private theorem checked_18 : PhaseCheck ⟨18,by decide⟩ := by
  unfold PhaseCheck
  decide +kernel

private theorem checked_19 : PhaseCheck ⟨19,by decide⟩ := by
  unfold PhaseCheck
  decide +kernel

private theorem checked_20 : PhaseCheck ⟨20,by decide⟩ := by
  unfold PhaseCheck
  decide +kernel

private theorem checked_21 : PhaseCheck ⟨21,by decide⟩ := by
  unfold PhaseCheck
  decide +kernel

private theorem checked_22 : PhaseCheck ⟨22,by decide⟩ := by
  unfold PhaseCheck
  decide +kernel

private theorem checked_23 : PhaseCheck ⟨23,by decide⟩ := by
  unfold PhaseCheck
  decide +kernel

/-- The lookup identifies every saved row uniquely. Every one-cell branch
that reaches any saved row strictly decreases the union rank. -/
theorem data_checked (i : Fin 24) : PhaseCheck i := by
  rcases i with ⟨i,hi⟩
  have hs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked_0
  · exact checked_1
  · exact checked_2
  · exact checked_3
  · exact checked_4
  · exact checked_5
  · exact checked_6
  · exact checked_7
  · exact checked_8
  · exact checked_9
  · exact checked_10
  · exact checked_11
  · exact checked_12
  · exact checked_13
  · exact checked_14
  · exact checked_15
  · exact checked_16
  · exact checked_17
  · exact checked_18
  · exact checked_19
  · exact checked_20
  · exact checked_21
  · exact checked_22
  · exact checked_23

def Family (W : List Nat) : Prop := ∃ i : Fin 24,(row i).IsPrefix W

def actualRank (N : Nat) : Nat :=
  match identify ((sourceWord N).take 37) with
  | none => 0
  | some i => rankAt i (gv (sourceWord N) 37)

private theorem rank_of_row (N : Nat) (i : Fin 24)
    (hp : (row i).IsPrefix (sourceWord N)) :
    actualRank N=rankAt i.val (gv (sourceWord N) 37) := by
  have hl : (row i).length=37 := (cycle_checked i).1
  obtain ⟨R,hR⟩ := hp
  have ht : (sourceWord N).take 37=row i := by
    rw [←hR,←hl,List.take_left]
  unfold actualRank
  rw [ht,(data_checked i).1]

/-- Source and target may be any saved rows. The whole-centre actual inlet
is supplied by the existing branch factorization, not a selected port list. -/
theorem ordinary_rank_descent (N : Nat) (i j : Fin 24)
    (hN : 0<N) (hfit : 76≤(sourceWord N).length)
    (hp : (row i).IsPrefix (sourceWord N))
    (hn : (row j).IsPrefix (sourceWord (step 10 N))) :
    actualRank (step 10 N)<actualRank N := by
  obtain ⟨x,C,hC,hx⟩ := source_extension N i hN hfit hp
  have hd := PostContactOneCell.data_checked i x
  have hb : ∀ v∈C,v≤18 := frame_inner_bound (extended i x.val) C
    (by rw [←hC]; exact source_bounded N hN)
  obtain ⟨h,D,he⟩ := branch_factorization (extended i x.val) C
    hd.1.1 hd.1.2.1 hb hd.1.2.2
  have ha := word_iter_actual N 1
  change wordStep (sourceWord N)=sourceWord (step 10 N) at ha
  rw [hC] at ha
  have hf : sourceWord (step 10 N)=frame (output i x.val h.val) D :=
    ha.symm.trans he
  have hc := hd.2.2.2 h
  have hlen : (output i x.val h.val).length=38 := hc.1
  have ht : (sourceWord (step 10 N)).take 37=row j := by
    have hl : (row j).length=37 := (cycle_checked j).1
    obtain ⟨R,hR⟩ := hn
    rw [←hR,←hl,List.take_left]
  have ho : (output i x.val h.val).take 37=row j := by
    rw [hf] at ht
    have heq : (frame (output i x.val h.val) D).take 37=
        (output i x.val h.val).take 37 := by
      unfold frame
      rw [List.append_assoc]
      exact List.take_append_of_le_length (by omega)
    exact heq.symm.trans ht
  have hv : gv (sourceWord (step 10 N)) 37=gv (output i x.val h.val) 37 := by
    rw [hf]
    unfold frame
    rw [List.append_assoc]
    exact gv_append_left _ _ _ (by omega)
  have hk := ((data_checked i).2 x).2.2 h
  rw [ho,(data_checked j).1] at hk
  rw [rank_of_row N i hp,rank_of_row (step 10 N) j hn,hx,hv]
  exact hk.2.2

private theorem rank_bound_of_row (N : Nat) (i : Fin 24)
    (hN : 0<N) (hfit : 76≤(sourceWord N).length)
    (hp : (row i).IsPrefix (sourceWord N)) :
    actualRank N≤13 ∧ (i.val=0 → actualRank N≤5) := by
  obtain ⟨x,C,hC,hx⟩ := source_extension N i hN hfit hp
  rw [rank_of_row N i hp,hx]
  exact ⟨((data_checked i).2 x).1,((data_checked i).2 x).2.1⟩

/-- Every observation may choose a different row. No prescribed ordering,
period, or additional phase assumption is present. -/
theorem ordinary_family_bound (N T : Nat)
    (hN : 0<N) (hfit : 76≤(sourceWord N).length)
    (hp : ∀ t,t≤T → Family (sourceWord (orbit 10 N t))) :
    T≤13 ∧ ((row ⟨0,by decide⟩).IsPrefix (sourceWord N) → T≤5) := by
  have hsum : ∀ t,t≤T → t+actualRank (orbit 10 N t)≤actualRank N := by
    intro t
    induction t with
    | zero =>
        intro _
        simp only [Nat.zero_add,Agent120.Neutral.orbit,Nat.le_refl]
    | succ t ih =>
        intro ht
        obtain ⟨i,hi⟩ := hp t (by omega)
        obtain ⟨j,hj⟩ := hp (t+1) ht
        have hj' : (row j).IsPrefix (sourceWord (step 10 (orbit 10 N t))) := by
          simpa only [orbit_succ] using hj
        have hd := ordinary_rank_descent (orbit 10 N t) i j
          (MultiCounterJunction.NoGo.orbit_pos 10 N hN t)
          (source_fit_orbit N hN hfit t) hi hj'
        rw [←orbit_succ] at hd
        have hh := ih (by omega)
        omega
  have hzero : Family (sourceWord N) := by
    simpa only [Agent120.Neutral.orbit] using hp 0 (by omega)
  obtain ⟨i,hi⟩ := hzero
  have hb := (rank_bound_of_row N i hN hfit hi).1
  have ht := hsum T (Nat.le_refl T)
  refine ⟨by omega,?_⟩
  intro hz
  have hh := (rank_bound_of_row N ⟨0,by decide⟩ hN hfit hz).2 rfl
  omega

/-- Any actual visit leaves the entire24-row family within14 steps,
including every possible phase-compatible jump between saved rows. -/
theorem ordinary_family_exit (N : Nat)
    (hN : 0<N) (hfit : 76≤(sourceWord N).length)
    (hp : Family (sourceWord N)) :
    ∃ t,1≤t ∧ t≤14 ∧ ¬Family (sourceWord (orbit 10 N t)) := by
  apply Classical.byContradiction
  intro hn
  have hall : ∀ t,t≤14 → Family (sourceWord (orbit 10 N t)) := by
    intro t ht
    by_cases hz : t=0
    · subst t
      exact hp
    · apply Classical.byContradiction
      intro hf
      exact hn ⟨t,by omega,ht,hf⟩
  have hh := (ordinary_family_bound N 14 hN hfit hall).1
  omega

/-- Row-zero visits leave the entire family within6 steps. The old bound4
only excluded its prescribed successor order. -/
theorem ordinary_entry_exit (N : Nat)
    (hN : 0<N) (hfit : 76≤(sourceWord N).length)
    (hp : (row ⟨0,by decide⟩).IsPrefix (sourceWord N)) :
    ∃ t,1≤t ∧ t≤6 ∧ ¬Family (sourceWord (orbit 10 N t)) := by
  apply Classical.byContradiction
  intro hn
  have hall : ∀ t,t≤6 → Family (sourceWord (orbit 10 N t)) := by
    intro t ht
    by_cases hz : t=0
    · subst t
      exact ⟨⟨0,by decide⟩,hp⟩
    · apply Classical.byContradiction
      intro hf
      exact hn ⟨t,by omega,ht,hf⟩
  have hh := (ordinary_family_bound N 6 hN hfit hall).2 hp
  omega

/-- The established source capture discharges width at every later time
in either original source family. No visit to the saved rows is asserted. -/
theorem original_family_exit (neutral a inner start : Nat) (c : Fin 2)
    (hp : Family
      (sourceWord (orbit 10 (SourceCapture.originalValue neutral (a+1) inner c) start))) :
    ∃ t,1≤t ∧ t≤14 ∧ ¬Family
      (sourceWord (orbit 10 (SourceCapture.originalValue neutral (a+1) inner c) (start+t))) := by
  let N := SourceCapture.originalValue neutral (a+1) inner c
  have hN : 0<N := SourceCapture.original_value_positive neutral (a+1) inner c
  obtain ⟨D,_,hc⟩ := SourceCapture.original_value_capture neutral a inner c
  have hfit : 76≤(sourceWord N).length := by
    have hl := congrArg List.length hc
    have hp := SourceCapture.protectedPrefix_length a c
    simp only [frame,List.length_append,List.length_reverse] at hl
    change 76≤(sourceWord (SourceCapture.originalValue neutral (a+1) inner c)).length
    omega
  obtain ⟨t,ht,hT,hbad⟩ := ordinary_family_exit (orbit 10 N start)
    (MultiCounterJunction.NoGo.orbit_pos 10 N hN start)
    (source_fit_orbit N hN hfit start) hp
  refine ⟨t,ht,hT,?_⟩
  simpa only [orbit_add,N] using hbad

#print axioms data_checked
#print axioms ordinary_rank_descent
#print axioms ordinary_family_bound
#print axioms ordinary_family_exit
#print axioms ordinary_entry_exit
#print axioms original_family_exit
end V3ProtectedFront.PostContactUnion
