import P196.CarryPreimageTransducers.ParametricRoot.Root

/-! Four distinct, exhaustive full carry histories. Temporal rotation is
the already proved invertible rotation of genuine transducer runs. -/

namespace P196.PaperParametricRoot

open PaperRepeated101100 PaperRootRun

def choices : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]

theorem choices_complete (p : Bool × Bool) : p∈choices := by
  rcases p with ⟨c,d⟩
  cases c <;> cases d <;> decide

theorem choices_nodup : choices.Nodup := by decide

theorem carryWord_injective (r b : Nat) (c d c' d' : Bool)
    (h : carryWord r b c d=carryWord r b c' d') : c=c' ∧ d=d' := by
  have hh := List.cons.inj h
  have ht := List.append_cancel_left hh.2
  exact ⟨hh.1,(List.cons.inj (List.cons.inj ht).2).1⟩

def history (b r : Nat) (p : Bool × Bool) : Nat × List Bool :=
  (entry (2^r) b,carryWord r b p.1 p.2)

theorem history_injective (b r : Nat) (p q : Bool × Bool)
    (h : history b r p=history b r q) : p=q := by
  have hh := carryWord_injective r b p.1 p.2 q.1 q.2 (Prod.mk.inj h).2
  exact Prod.ext hh.1 hh.2

def histories (b r : Nat) : List (Nat × List Bool) :=
  if Allowed (2^r) b then choices.map (history b r) else []

theorem mem_histories (b r : Nat) (hb : 2≤b) (hr : 1≤r) (h : Nat × List Bool) :
    h∈histories b r ↔ ClosedHistory b (schedule r) h := by
  rcases h with ⟨x,cs⟩
  change _ ↔ 0<x ∧ Run b (schedule r) x cs x
  rw [root_history_iff b r x cs hb hr]
  by_cases ha : Allowed (2^r) b
  · have hp : 0<entry (2^r) b := by
      have hh := allowed_bounds (2^r) b (power_two r hr) ha
      omega
    simp only [histories,ha,if_true,List.mem_map,true_and]
    constructor
    · rintro ⟨⟨c,d⟩,_,he⟩
      have hh := Prod.mk.inj he
      refine ⟨?_,hh.1.symm,c,d,hh.2.symm⟩
      simpa only [history] using (hh.1 ▸ hp)
    · rintro ⟨_,rfl,c,d,rfl⟩
      exact ⟨(c,d),choices_complete _,rfl⟩
  · simp only [histories,ha,if_false,List.not_mem_nil,false_and,and_false]

theorem histories_nodup (b r : Nat) : (histories b r).Nodup := by
  by_cases ha : Allowed (2^r) b
  · simp only [histories,ha,if_true]
    exact List.Pairwise.map (history b r)
      (fun p q h he => h (history_injective b r p q he)) choices_nodup
  · simp [histories,ha]

theorem histories_length (b r : Nat) :
    (histories b r).length=if Allowed (2^r) b then 4 else 0 := by
  by_cases ha : Allowed (2^r) b <;> simp [histories,ha,choices]

theorem exact_history_count (b r : Nat) (hb : 2≤b) (hr : 1≤r) :
    (histories b r).Nodup ∧
      (∀ h, h∈histories b r ↔ ClosedHistory b (schedule r) h) ∧
      (histories b r).length=if Allowed (2^r) b then 4 else 0 :=
  ⟨histories_nodup b r,mem_histories b r hb hr,histories_length b r⟩

def rotatedSchedule (r phase : Nat) : List Bool := rotate (schedule r) (phase%(2*r+4))
def rotatedHistories (b r phase : Nat) : List (Nat × List Bool) :=
  (histories b r).map (rotateHistory b (schedule r) (phase%(2*r+4)))

theorem phase_bound (r phase : Nat) : phase%(2*r+4)≤(schedule r).length := by
  rw [schedule_length]
  exact Nat.le_of_lt (Nat.mod_lt _ (by omega))

theorem rotatedSchedule_length (r phase : Nat) : (rotatedSchedule r phase).length=2*r+4 := by
  rw [rotatedSchedule,rotate_length,schedule_length]

theorem rotatedSchedule_native (r phase : Nat) :
    rotatedSchedule r phase=(schedule r).rotateLeft phase := by
  have hh : ¬ 2*r+4≤1 := by omega
  simp [rotatedSchedule,rotate,List.rotateLeft,hh,schedule_length]

theorem mem_rotatedHistories (b r phase : Nat) (hb : 2≤b) (hr : 1≤r)
    (h : Nat × List Bool) :
    h∈rotatedHistories b r phase ↔ ClosedHistory b (rotatedSchedule r phase) h := by
  rw [rotatedHistories,List.mem_map]
  rw [rotatedSchedule,rotation_image_iff b hb (schedule r) _ (phase_bound r phase)]
  constructor
  · rintro ⟨a,ha,he⟩
    exact ⟨a,(mem_histories b r hb hr a).mp ha,he.symm⟩
  · rintro ⟨a,ha,he⟩
    exact ⟨a,(mem_histories b r hb hr a).mpr ha,he.symm⟩

theorem rotatedHistories_nodup (b r phase : Nat) (hb : 2≤b) (hr : 1≤r) :
    (rotatedHistories b r phase).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem (p := histories_nodup b r)
  intro a d ha hd hne he
  apply hne
  exact rotate_history_injective b (schedule r) (phase%(2*r+4)) (phase_bound r phase)
    a d ((mem_histories b r hb hr a).mp ha) ((mem_histories b r hb hr d).mp hd) he

theorem rotatedHistories_length (b r phase : Nat) :
    (rotatedHistories b r phase).length=if Allowed (2^r) b then 4 else 0 := by
  simp only [rotatedHistories,List.length_map,histories_length]

theorem exact_rotated_history_count (b r phase : Nat) (hb : 2≤b) (hr : 1≤r) :
    (rotatedHistories b r phase).Nodup ∧
      (∀ h, h∈rotatedHistories b r phase ↔ ClosedHistory b (rotatedSchedule r phase) h) ∧
      (rotatedHistories b r phase).length=if Allowed (2^r) b then 4 else 0 :=
  ⟨rotatedHistories_nodup b r phase hb hr,mem_rotatedHistories b r phase hb hr,
    rotatedHistories_length b r phase⟩

theorem history_exists_iff (b r phase : Nat) (hb : 2≤b) (hr : 1≤r) :
    (∃ h, ClosedHistory b (rotatedSchedule r phase) h) ↔ Allowed (2^r) b := by
  constructor
  · rintro ⟨h,hh⟩
    obtain ⟨a,ha,_⟩ := (rotation_image_iff b hb (schedule r) _ (phase_bound r phase) h).mp hh
    exact (classified_history b r a.1 a.2 hb hr ha.2).1
  · intro ha
    have hp : 0<entry (2^r) b := by
      have hh := allowed_bounds (2^r) b (power_two r hr) ha
      omega
    let a := history b r (false,false)
    have hh : ClosedHistory b (schedule r) a :=
      ⟨hp,constructed_history b r false false hb hr ha⟩
    exact ⟨rotateHistory b (schedule r) (phase%(2*r+4)) a,
      rotate_history_closed b hb (schedule r) a hh _ (phase_bound r phase)⟩

end P196.PaperParametricRoot
