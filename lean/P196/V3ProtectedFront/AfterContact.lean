import P196.V3ProtectedFront.AfterContactData
import P196.V3ProtectedFront.ExactContact

/-! The actual ordinary pairword changes its rec0 cap within eight more
steps after the classified contact. Both inward carries are retained at
every step; no continuation of the old clock is assumed. -/
namespace V3ProtectedFront.AfterContact
open Agent120.Neutral LatticeBand P8UniversalPump P8SharpShield
open V3ProtectedFront.Window V3ProtectedFront.Observation
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev Ready (P : List Nat) : Prop :=
  (∀ v∈P,v≤18) ∧ P≠[] ∧
    ∀ h : Fin 2,gamma P h.val=0 → (highDigits P h.val).getLast?≠some 0

def checkLevel (t : Nat) : Bool :=
  (levels t).all fun P => decide (Ready P ∧
    ∀ h : Fin 2,branchPrefix P h.val∈levels (t+1))

private theorem checked_0 : checkLevel 0=true := by decide +kernel
private theorem checked_1 : checkLevel 1=true := by decide +kernel
private theorem checked_2 : checkLevel 2=true := by decide +kernel
private theorem checked_3 : checkLevel 3=true := by decide +kernel
private theorem checked_4 : checkLevel 4=true := by decide +kernel
private theorem checked_5 : checkLevel 5=true := by decide +kernel
private theorem checked_6 : checkLevel 6=true := by decide +kernel
private theorem checked_7 : checkLevel 7=true := by decide +kernel

theorem levels_checked (t : Fin 8) : checkLevel t.val=true := by
  rcases t with ⟨t,ht⟩
  have hh : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checked_0
  · exact checked_1
  · exact checked_2
  · exact checked_3
  · exact checked_4
  · exact checked_5
  · exact checked_6
  · exact checked_7

theorem initial_member : initialPrefix∈levels 0 := by decide +kernel

private theorem odd_levels_checked : ∀ t : Fin 9,
    (levels t.val).all (fun P => P.any (fun v => decide (v%2=1)))=true := by
  decide +kernel

theorem level_has_odd (t : Nat) (P : List Nat) (ht : t≤8)
    (hP : P∈levels t) : ∃ v∈P,v%2=1 := by
  have hh := List.all_eq_true.mp (odd_levels_checked ⟨t,by omega⟩) P hP
  obtain ⟨v,hv,ho⟩ := List.any_eq_true.mp hh
  exact ⟨v,hv,of_decide_eq_true ho⟩

private theorem terminal_checked :
    (levels 8).all (fun P => decide (P.length=41 ∧
      P.take 38=(cap ⟨4,by decide⟩).take 38 ∧
      (P.getD 38 0=0 ∨ P.getD 38 0=9)))=true := by
  decide +kernel

theorem level_eight_data (P : List Nat) (hP : P∈levels 8) :
    P.length=41 ∧ P.take 38=(cap ⟨4,by decide⟩).take 38 ∧
      (P.getD 38 0=0 ∨ P.getD 38 0=9) :=
  of_decide_eq_true (List.all_eq_true.mp terminal_checked P hP)

/-- branch_factorization chooses the actual inward carry from the full
bounded centre; the two-port finite check supplies its exact next prefix. -/
theorem level_step (t : Nat) (ht : t<8) (P C : List Nat)
    (hP : P∈levels t) (hC : ∀ v∈C,v≤18) :
    ∃ Q, Q∈levels (t+1) ∧ ∃ D,(∀ v∈D,v≤18) ∧
      wordStep (frame P C)=frame Q D := by
  have hc := of_decide_eq_true
    (List.all_eq_true.mp (levels_checked ⟨t,ht⟩) P hP)
  obtain ⟨h,D,he⟩ := branch_factorization P C hc.1.1 hc.1.2.1 hC hc.1.2.2
  refine ⟨branchPrefix P h.val,hc.2 h,D,?_,he⟩
  apply frame_inner_bound (branchPrefix P h.val) D
  rw [←he]
  exact wordStep_bounded _

theorem prefix_iterates (C : List Nat) (hC : ∀ v∈C,v≤18) :
    ∀ t : Nat,t≤8 → ∃ P,P∈levels t ∧ ∃ D,(∀ v∈D,v≤18) ∧
      wordIter t (frame initialPrefix C)=frame P D := by
  intro t
  induction t with
  | zero =>
    intro ht
    exact ⟨initialPrefix,initial_member,C,hC,rfl⟩
  | succ t ih =>
    intro ht
    obtain ⟨P,hP,D,hD,he⟩ := ih (by omega)
    obtain ⟨Q,hQ,E,hE,hn⟩ := level_step t (by omega) P D hP hD
    refine ⟨Q,hQ,E,hE,?_⟩
    simpa only [wordIter,he] using hn

theorem word_iter_actual (N t : Nat) :
    wordIter t (sourceWord N)=sourceWord (orbit 10 N t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [wordIter,ih,orbit_succ]
    unfold wordStep sourceWord
    rw [←step_eq_val_pairs 10 (by decide) (orbit 10 N t)]

private theorem frame_terminal (P D : List Nat) (hP : P∈levels 8) :
    (frame P D).take 38=(cap ⟨4,by decide⟩).take 38 ∧
      ((frame P D).getD 38 0=0 ∨ (frame P D).getD 38 0=9) ∧
      ¬(cap ⟨4,by decide⟩).IsPrefix (frame P D) := by
  obtain ⟨hlen,hpre,hvalue⟩ := level_eight_data P hP
  have ht : (frame P D).take 38=P.take 38 := by
    have hh : 38≤P.length := by omega
    simp only [frame,List.append_assoc,List.take_append,
      Nat.sub_eq_zero_of_le hh,List.take_zero,List.append_nil]
  have hv : (frame P D).getD 38 0=P.getD 38 0 := by
    change gv (frame P D) 38=gv P 38
    unfold frame
    rw [List.append_assoc]
    exact gv_append_left _ _ _ (by omega)
  have hv' : (frame P D).getD 38 0=0 ∨ (frame P D).getD 38 0=9 := by
    simpa only [hv] using hvalue
  refine ⟨ht.trans hpre,hv',?_⟩
  intro hprefix
  obtain ⟨R,hR⟩ := hprefix
  have hh := congrArg (fun L : List Nat => gv L 38) hR
  rw [gv_append_left _ _ _ (by decide)] at hh
  have hcap : gv (cap ⟨4,by decide⟩) 38=1 := by decide +kernel
  rw [hcap] at hh
  change gv (frame P D) 38=0 ∨ gv (frame P D) 38=9 at hv'
  omega

def ChangedCap (W : List Nat) : Prop :=
  38<W.length ∧ W.take 38=(cap ⟨4,by decide⟩).take 38 ∧
    (W.getD 38 0=0 ∨ W.getD 38 0=9) ∧
    ¬(cap ⟨4,by decide⟩).IsPrefix W

/-- Every bounded centre, including an empty or nonsymmetric one, is
covered by the exact raw-word eight-step calculation. -/
theorem raw_cap_changed_eight (C : List Nat) (hC : ∀ v∈C,v≤18) :
    ChangedCap (wordIter 8 (frame initialPrefix C)) := by
  obtain ⟨P,hP,D,hD,he⟩ := prefix_iterates C hC 8 (by decide)
  rw [he]
  refine ⟨?_,frame_terminal P D hP⟩
  have hlen := (level_eight_data P hP).1
  simp only [frame,List.length_append,List.length_reverse]
  omega

/-- A complete actual pairword with this contact frame has a changed
coefficient at cap index38 eight ordinary steps later. -/
theorem actual_cap_changed_eight (N : Nat) (C : List Nat)
    (hN : 0<N) (hs : sourceWord N=frame initialPrefix C) :
    ChangedCap (sourceWord (orbit 10 N 8)) := by
  have hC : ∀ v∈C,v≤18 := frame_inner_bound initialPrefix C
    (by rw [←hs]; exact source_bounded N hN)
  have hh := raw_cap_changed_eight C hC
  rw [←hs,word_iter_actual] at hh
  exact hh

/-- Exact contact plus the actual subsequent normalization forces this
cap change for both original sources at the displayed ordinary time.
This does not identify the first time the cap changed. -/
theorem original_cap_changed (neutral a inner : Nat) (c : Fin 2) :
    ChangedCap (sourceWord
      (orbit 10 (SourceCapture.originalValue neutral (a+1) inner c)
        (88*(a+1)+87))) := by
  obtain ⟨C,hC⟩ := ExactContact.original_exact_boundary_frame neutral a inner c
  have hN := MultiCounterJunction.NoGo.orbit_pos 10
    (SourceCapture.originalValue neutral (a+1) inner c)
    (SourceCapture.original_value_positive neutral (a+1) inner c)
    (88*(a+1)+79)
  have hh := actual_cap_changed_eight _ C hN hC
  simpa only [←orbit_add,Nat.add_assoc,show 79+8=87 by decide] using hh

#print axioms levels_checked
#print axioms initial_member
#print axioms level_has_odd
#print axioms level_eight_data
#print axioms level_step
#print axioms prefix_iterates
#print axioms word_iter_actual
#print axioms raw_cap_changed_eight
#print axioms actual_cap_changed_eight
#print axioms original_cap_changed
end V3ProtectedFront.AfterContact
