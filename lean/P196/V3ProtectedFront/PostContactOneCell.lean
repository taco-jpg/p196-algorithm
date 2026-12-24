import P196.V3ProtectedFront.PostContactClockAbstract

/-! One coherent boundary coefficient destroys the saved relaxed 24-cycle.

The source rows are imported unchanged. Every new 38-cell inward inlet is
allowed independently. A kernel-checked rank covers all 456 (phase, coefficient)
states, including paths whose coefficient period could exceed 24. The ordinary
adapter obtains the actual inlet from the complete bounded centre and retains
the first-half fit. No reachability from an original source is asserted.
-/
namespace V3ProtectedFront.PostContactOneCell
open Agent120.Neutral LatticeBand P8UniversalPump P8SharpShield
open V3ProtectedFront.Window V3ProtectedFront.Observation
open V3ProtectedFront.AfterContact V3ProtectedFront.PostContactClockAbstract
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def row (i : Fin 24) : List Nat := cycleRows.getD i.val []

def nextPhase (i : Fin 24) : Fin 24 :=
  ⟨(i.val+1)%24, Nat.mod_lt _ (by decide)⟩

def extended (i : Fin 24) (x : Nat) : List Nat := row i++[x]

def output (i : Fin 24) (x h : Nat) : List Nat :=
  branchPrefix (extended i x) h

def rankRows : List (List Nat) := [
  [3,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0],
  [4,2,2,2,4,2,2,2,2,2,0,0,0,0,0,0,0,0,0],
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
  [6,4,4,3,3,4,4,3,3,3,0,0,0,0,0,0,0,0,0],
  [5,3,3,3,3,2,2,2,2,2,3,3,3,3,2,2,2,2,2],
  [4,2,2,2,2,1,1,1,1,1,0,0,0,0,0,0,0,0,0]]

def rankAt (i : Fin 24) (x : Nat) : Nat :=
  (rankRows.getD i.val []).getD x 0

def PhaseCheck (i : Fin 24) : Prop :=
  ∀ x : Fin 19,
    Ready (extended i x.val) ∧ rankAt i x.val≤13 ∧
      (i.val=0 → rankAt i x.val≤3) ∧
      ∀ h : Fin 2,
        (output i x.val h.val).length=38 ∧
        gamma (extended i x.val) h.val=1-i.val%2 ∧
        ((output i x.val h.val).take 37=row (nextPhase i) →
          rankAt (nextPhase i) (gv (output i x.val h.val) 37)<rankAt i x.val)

private theorem checked_0 : PhaseCheck ⟨0, by decide⟩ := by
  unfold PhaseCheck Ready
  decide +kernel

private theorem checked_1 : PhaseCheck ⟨1, by decide⟩ := by
  unfold PhaseCheck Ready
  decide +kernel

private theorem checked_2 : PhaseCheck ⟨2, by decide⟩ := by
  unfold PhaseCheck Ready
  decide +kernel

private theorem checked_3 : PhaseCheck ⟨3, by decide⟩ := by
  unfold PhaseCheck Ready
  decide +kernel

private theorem checked_4 : PhaseCheck ⟨4, by decide⟩ := by
  unfold PhaseCheck Ready
  decide +kernel

private theorem checked_5 : PhaseCheck ⟨5, by decide⟩ := by
  unfold PhaseCheck Ready
  decide +kernel

private theorem checked_6 : PhaseCheck ⟨6, by decide⟩ := by
  unfold PhaseCheck Ready
  decide +kernel

private theorem checked_7 : PhaseCheck ⟨7, by decide⟩ := by
  unfold PhaseCheck Ready
  decide +kernel

private theorem checked_8 : PhaseCheck ⟨8, by decide⟩ := by
  unfold PhaseCheck Ready
  decide +kernel

private theorem checked_9 : PhaseCheck ⟨9, by decide⟩ := by
  unfold PhaseCheck Ready
  decide +kernel

private theorem checked_10 : PhaseCheck ⟨10, by decide⟩ := by
  unfold PhaseCheck Ready
  decide +kernel

private theorem checked_11 : PhaseCheck ⟨11, by decide⟩ := by
  unfold PhaseCheck Ready
  decide +kernel

private theorem checked_12 : PhaseCheck ⟨12, by decide⟩ := by
  unfold PhaseCheck Ready
  decide +kernel

private theorem checked_13 : PhaseCheck ⟨13, by decide⟩ := by
  unfold PhaseCheck Ready
  decide +kernel

private theorem checked_14 : PhaseCheck ⟨14, by decide⟩ := by
  unfold PhaseCheck Ready
  decide +kernel

private theorem checked_15 : PhaseCheck ⟨15, by decide⟩ := by
  unfold PhaseCheck Ready
  decide +kernel

private theorem checked_16 : PhaseCheck ⟨16, by decide⟩ := by
  unfold PhaseCheck Ready
  decide +kernel

private theorem checked_17 : PhaseCheck ⟨17, by decide⟩ := by
  unfold PhaseCheck Ready
  decide +kernel

private theorem checked_18 : PhaseCheck ⟨18, by decide⟩ := by
  unfold PhaseCheck Ready
  decide +kernel

private theorem checked_19 : PhaseCheck ⟨19, by decide⟩ := by
  unfold PhaseCheck Ready
  decide +kernel

private theorem checked_20 : PhaseCheck ⟨20, by decide⟩ := by
  unfold PhaseCheck Ready
  decide +kernel

private theorem checked_21 : PhaseCheck ⟨21, by decide⟩ := by
  unfold PhaseCheck Ready
  decide +kernel

private theorem checked_22 : PhaseCheck ⟨22, by decide⟩ := by
  unfold PhaseCheck Ready
  decide +kernel

private theorem checked_23 : PhaseCheck ⟨23, by decide⟩ := by
  unfold PhaseCheck Ready
  decide +kernel

/-- All new-cut branches, not the saved prescribed old-cut port list. -/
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

private theorem row_length (i : Fin 24) : (row i).length=37 :=
  (cycle_checked i).1

private theorem prefix_take (P W : List Nat) (h : P.IsPrefix W) :
    W.take P.length=P := by
  obtain ⟨R,hR⟩ := h
  rw [←hR,List.take_left]

/-- The extra coefficient is extracted from the actual symmetric pairword.
A 37-cell frame alone would not justify this extension at a short centre. -/
theorem source_extension (N : Nat) (i : Fin 24)
    (hN : 0<N) (hfit : 76≤(sourceWord N).length)
    (hp : (row i).IsPrefix (sourceWord N)) :
    ∃ x : Fin 19, ∃ C,
      sourceWord N=frame (extended i x.val) C ∧
      gv (sourceWord N) 37=x.val := by
  obtain ⟨R,hR⟩ := hp
  cases R with
  | nil =>
      have he : sourceWord N=row i := by simpa using hR.symm
      rw [he,row_length] at hfit
      omega
  | cons x R =>
      have hx : x≤18 := source_bounded N hN x (by rw [←hR]; simp)
      have hpre : (row i++[x]).IsPrefix (sourceWord N) := by
        refine ⟨R,?_⟩
        simpa only [List.append_assoc,List.singleton_append] using hR
      have hlen : (row i++[x]).length=38 := by simp [row_length]
      have ht : (sourceWord N).take 38=row i++[x] := by
        simpa only [hlen] using prefix_take _ _ hpre
      have hv : gv (sourceWord N) 37=x := by
        rw [←hR,gv_append_right _ _ _ (by have := row_length i; omega),row_length,Nat.sub_self]
        rfl
      have hs := MultiCounterJunction.NoGo.pal_split (sourceWord N)
        (MultiCounterJunction.NoGo.pairs_reverse (digits 10 N)) 0 38 (by omega)
      refine ⟨⟨x,by omega⟩,
        ((sourceWord N).drop 38).take ((sourceWord N).length-2*38),?_,hv⟩
      simpa only [Nat.zero_add,List.take_zero,List.drop_zero,List.nil_append,
        List.reverse_nil,List.append_nil,ht,extended,frame,List.append_assoc] using hs

def actualRank (N : Nat) (i : Fin 24) : Nat :=
  rankAt i (gv (sourceWord N) 37)

/-- A genuine next ordinary pairword with the prescribed next 37-cell row
strictly spends the checked rank of its same 38th coefficient. -/
theorem ordinary_rank_descent (N : Nat) (i : Fin 24)
    (hN : 0<N) (hfit : 76≤(sourceWord N).length)
    (hp : (row i).IsPrefix (sourceWord N))
    (hn : (row (nextPhase i)).IsPrefix (sourceWord (step 10 N))) :
    actualRank (step 10 N) (nextPhase i)<actualRank N i := by
  obtain ⟨x,C,hC,hx⟩ := source_extension N i hN hfit hp
  have hd := data_checked i x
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
  have ht : (sourceWord (step 10 N)).take 37=row (nextPhase i) := by
    simpa only [row_length] using prefix_take _ _ hn
  have ho : (output i x.val h.val).take 37=row (nextPhase i) := by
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
  unfold actualRank
  rw [hx,hv]
  exact hc.2.2 ho

def phaseAt (i : Fin 24) (t : Nat) : Fin 24 :=
  ⟨(i.val+t)%24,Nat.mod_lt _ (by decide)⟩

private theorem phaseAt_zero (i : Fin 24) : phaseAt i 0=i := by
  apply Fin.ext
  simp only [phaseAt,Nat.add_zero,Nat.mod_eq_of_lt i.isLt]

private theorem phaseAt_succ (i : Fin 24) (t : Nat) :
    phaseAt i (t+1)=nextPhase (phaseAt i t) := by
  apply Fin.ext
  simp only [phaseAt,nextPhase]
  omega

theorem source_fit_orbit (N : Nat) (hN : 0<N)
    (hfit : 76≤(sourceWord N).length) :
    ∀ t,76≤(sourceWord (orbit 10 N t)).length := by
  intro t
  induction t with
  | zero => exact hfit
  | succ t ih =>
      have hl := MultiCounterJunction.NoGo.length_digits_step 10 (orbit 10 N t)
        (by decide) (MultiCounterJunction.NoGo.orbit_pos 10 N hN t)
      simp only [sourceWord,MultiCounterJunction.NoGo.pairs_length] at ih ⊢
      rw [orbit_succ]
      omega

/-- At most thirteen actual edges can follow these cyclic rows, irrespective
of coefficient or inlet periodicity. At the named phase-zero entry, at most
three edges can follow. Width is assumed only at the initial ordinary number. -/
theorem ordinary_cycle_bound (N : Nat) (i : Fin 24) (T : Nat)
    (hN : 0<N) (hfit : 76≤(sourceWord N).length)
    (hp : ∀ t,t≤T →
      (row (phaseAt i t)).IsPrefix (sourceWord (orbit 10 N t))) :
    T≤13 ∧ (i.val=0 → T≤3) := by
  have hsum : ∀ t,t≤T →
      t+actualRank (orbit 10 N t) (phaseAt i t)≤actualRank N i := by
    intro t
    induction t with
    | zero =>
        intro _
        simp only [Nat.zero_add,Agent120.Neutral.orbit,phaseAt_zero,Nat.le_refl]
    | succ t ih =>
        intro ht
        have hn : (row (nextPhase (phaseAt i t))).IsPrefix
            (sourceWord (step 10 (orbit 10 N t))) := by
          simpa only [phaseAt_succ,orbit_succ] using hp (t+1) ht
        have hd := ordinary_rank_descent (orbit 10 N t) (phaseAt i t)
          (MultiCounterJunction.NoGo.orbit_pos 10 N hN t)
          (source_fit_orbit N hN hfit t) (hp t (by omega)) hn
        rw [←orbit_succ,←phaseAt_succ] at hd
        have hi := ih (by omega)
        omega
  have hzero : (row i).IsPrefix (sourceWord N) := by
    simpa only [phaseAt_zero,Agent120.Neutral.orbit] using hp 0 (by omega)
  obtain ⟨x,C,hC,hx⟩ := source_extension N i hN hfit hzero
  have hb : actualRank N i≤13 ∧ (i.val=0 → actualRank N i≤3) := by
    unfold actualRank
    rw [hx]
    exact ⟨(data_checked i x).2.1,(data_checked i x).2.2.1⟩
  have ht := hsum T (Nat.le_refl T)
  refine ⟨by omega,?_⟩
  intro hi
  have hh := hb.2 hi
  omega

/-- The bare 37-prefix cycle fails by edge fourteen for every starting phase,
with one actual coherent next coefficient recovered at each time. -/
theorem ordinary_cycle_fails (N : Nat) (i : Fin 24)
    (hN : 0<N) (hfit : 76≤(sourceWord N).length)
    (hp : (row i).IsPrefix (sourceWord N)) :
    ∃ t,1≤t ∧ t≤14 ∧
      ¬(row (phaseAt i t)).IsPrefix (sourceWord (orbit 10 N t)) := by
  apply Classical.byContradiction
  intro hn
  have hall : ∀ t,t≤14 →
      (row (phaseAt i t)).IsPrefix (sourceWord (orbit 10 N t)) := by
    intro t ht
    by_cases hz : t=0
    · subst t
      simpa only [phaseAt_zero,Agent120.Neutral.orbit] using hp
    · apply Classical.byContradiction
      intro hf
      exact hn ⟨t,by omega,ht,hf⟩
  have hh := (ordinary_cycle_bound N i 14 hN hfit hall).1
  omega

/-- At the saved cycle's named entry, failure occurs by edge four. -/
theorem ordinary_entry_fails (N : Nat)
    (hN : 0<N) (hfit : 76≤(sourceWord N).length)
    (hp : (row ⟨0,by decide⟩).IsPrefix (sourceWord N)) :
    ∃ t,1≤t ∧ t≤4 ∧
      ¬(row (phaseAt ⟨0,by decide⟩ t)).IsPrefix (sourceWord (orbit 10 N t)) := by
  apply Classical.byContradiction
  intro hn
  have hall : ∀ t,t≤4 →
      (row (phaseAt ⟨0,by decide⟩ t)).IsPrefix (sourceWord (orbit 10 N t)) := by
    intro t ht
    by_cases hz : t=0
    · subst t
      simpa only [phaseAt_zero,Agent120.Neutral.orbit] using hp
    · apply Classical.byContradiction
      intro hf
      exact hn ⟨t,by omega,ht,hf⟩
  have hh := (ordinary_cycle_bound N ⟨0,by decide⟩ 4 hN hfit hall).2 rfl
  omega

/-- Every later visit to a row of this cycle in either original source family
must leave the prescribed cyclic row sequence within fourteen ordinary steps.
No reachability of such a visit, nor any later global clock, is assumed. -/
theorem original_cycle_fails (neutral a inner start : Nat) (c : Fin 2) (i : Fin 24)
    (hp : (row i).IsPrefix
      (sourceWord (orbit 10 (SourceCapture.originalValue neutral (a+1) inner c) start))) :
    ∃ t,1≤t ∧ t≤14 ∧ ¬(row (phaseAt i t)).IsPrefix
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
  obtain ⟨t,ht,hT,hbad⟩ := ordinary_cycle_fails (orbit 10 N start) i
    (MultiCounterJunction.NoGo.orbit_pos 10 N hN start)
    (source_fit_orbit N hN hfit start) hp
  refine ⟨t,ht,hT,?_⟩
  simpa only [orbit_add,N] using hbad

#print axioms source_extension
#print axioms source_fit_orbit
#print axioms data_checked
#print axioms ordinary_rank_descent
#print axioms ordinary_cycle_bound
#print axioms ordinary_cycle_fails
#print axioms ordinary_entry_fails
#print axioms original_cycle_fails
end V3ProtectedFront.PostContactOneCell
