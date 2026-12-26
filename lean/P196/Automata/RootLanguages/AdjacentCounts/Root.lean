import P196.Automata.RootLanguages.AdjacentCounts.Trace

/-! Exact all-k root carry-history count, including the full port trace. -/
namespace P196.PaperAdjacentCounts

open PaperAdjacentOnes

theorem trace_ext {a b : Trace} (hs : a.start=b.start) (ht : a.stop=b.stop)
    (hx : a.coefficients=b.coefficients) (hc : a.carries=b.carries) (hp : a.ports=b.ports) : a=b := by
  cases a
  cases b
  simp_all

def rootBlock (u : Bool) : Trace :=
  ⟨9,9,[9,10,1,2,4],[true,u,false,false,true],secondInputs u⟩

theorem rootBlock_realizes (u : Bool) : Realizes G rootInputs 9 (rootBlock u) := by
  apply (mem_paths G rootInputs 9 (rootBlock u)).mp
  cases u <;> decide +kernel

theorem rootBlock_complete {x : Nat} {tr : Trace}
    (h : Realizes G rootInputs x tr) (ht : tr.stop=9) : x=9 ∧ ∃ u, tr=rootBlock u := by
  have hm := root_transfer (mem_allPaths h)
  obtain ⟨u,hx,hc,hp⟩ := hm.2 ht
  refine ⟨h.start_eq.symm.trans hm.1,u,?_⟩
  exact trace_ext hm.1 ht hx hc hp

def RootHistory (k : Nat) (tr : Trace) : Prop :=
  0 < tr.start ∧ Realizes (schedule k) (rootSchedule k) tr.start tr ∧ tr.stop=tr.start

def BasedRoot (k : Nat) (tr : Trace) : Prop :=
  Realizes (schedule k) (rootSchedule k) 9 tr ∧ tr.stop=9

theorem nonempty_root_start (k : Nat) {x : Nat} {tr : Trace}
    (h : Realizes (schedule (k+1)) (rootSchedule (k+1)) x tr) : x=9 := by
  rw [schedule_succ,rootSchedule_succ] at h
  obtain ⟨a,b,ha,hb,he⟩ := realizes_split G (schedule k) rootInputs (rootSchedule k) (by decide) h
  exact ha.start_eq.symm.trans (root_transfer (mem_allPaths ha)).1

theorem returning_root_start (k : Nat) {x : Nat} {tr : Trace}
    (h : Realizes (schedule k) (rootSchedule k) x tr) (ht : tr.stop=9) : x=9 := by
  cases k with
  | zero => obtain ⟨_,he⟩ := h; rw [he] at ht; exact ht
  | succ k => exact nonempty_root_start k h

theorem root_history_iff_based (k : Nat) (hk : 0 < k) (tr : Trace) :
    RootHistory k tr ↔ BasedRoot k tr := by
  constructor
  · rintro ⟨hp,hr,hc⟩
    have hs : tr.start=9 := by
      cases k with
      | zero => omega
      | succ k => exact nonempty_root_start k hr
    exact ⟨by rwa [hs] at hr,hc.trans hs⟩
  · rintro ⟨hr,hc⟩
    have hs := hr.start_eq
    refine ⟨by omega,?_,hc.trans hs.symm⟩
    simpa only [hs] using hr

def encodeRoot : List Bool → Trace
  | [] => emptyTrace 9
  | u::us => join (rootBlock u) (encodeRoot us)

def decodeRoot : List Bool → List Bool
  | _::u::_::_::_::cs => u::decodeRoot cs
  | _ => []

theorem decode_encodeRoot : ∀ bs : List Bool, decodeRoot (encodeRoot bs).carries=bs
  | [] => rfl
  | u::us => by simp [encodeRoot,join,rootBlock,decodeRoot,decode_encodeRoot us]

theorem encodeRoot_injective {a b : List Bool} (he : encodeRoot a=encodeRoot b) : a=b := by
  have hh := congrArg (fun tr => decodeRoot tr.carries) he
  simpa only [decode_encodeRoot] using hh

theorem root_encoding (k : Nat) (tr : Trace) :
    BasedRoot k tr ↔ ∃ bs : List Bool, bs.length=k ∧ tr=encodeRoot bs := by
  induction k generalizing tr with
  | zero =>
    constructor
    · rintro ⟨⟨_,he⟩,_⟩
      exact ⟨[],rfl,he⟩
    · rintro ⟨bs,hlen,rfl⟩
      have he : bs=[] := List.length_eq_zero_iff.mp hlen
      subst bs
      exact ⟨⟨by decide,rfl⟩,rfl⟩
  | succ k ih =>
    constructor
    · rintro ⟨hr,hstop⟩
      rw [schedule_succ,rootSchedule_succ] at hr
      obtain ⟨a,b,ha,hb,he⟩ := realizes_split G (schedule k) rootInputs (rootSchedule k) (by decide) hr
      have hb9 : b.stop=9 := by simpa only [he,join] using hstop
      have ha9 : a.stop=9 := returning_root_start k hb hb9
      obtain ⟨_,u,hu⟩ := rootBlock_complete ha ha9
      have hbased : BasedRoot k b := ⟨by rwa [ha9] at hb,hb9⟩
      obtain ⟨bs,hlen,henc⟩ := (ih b).mp hbased
      exact ⟨u::bs,by simp [hlen],by simpa only [encodeRoot,hu,henc] using he⟩
    · rintro ⟨bs,hlen,rfl⟩
      obtain ⟨u,bs,rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < bs.length)
      have hlen' : bs.length=k := by simpa using hlen
      have ht : BasedRoot k (encodeRoot bs) := (ih _).mpr ⟨bs,hlen',rfl⟩
      refine ⟨?_,ht.2⟩
      rw [schedule_succ,rootSchedule_succ]
      exact realizes_join (rootBlock_realizes u) ht.1

def rootHistories (k : Nat) : List Trace := (F1.allWords k).map encodeRoot

theorem mem_rootHistories (k : Nat) (hk : 0 < k) (tr : Trace) :
    tr ∈ rootHistories k ↔ RootHistory k tr := by
  rw [root_history_iff_based k hk tr,root_encoding]
  constructor
  · intro hm
    obtain ⟨bs,hbs,he⟩ := List.mem_map.mp hm
    exact ⟨bs,F1.mem_allWords_length _ _ hbs,he.symm⟩
  · rintro ⟨bs,hlen,he⟩
    exact List.mem_map.mpr ⟨bs,by simpa only [hlen] using F1.mem_allWords bs,he.symm⟩

theorem rootHistories_nodup (k : Nat) : (rootHistories k).Nodup :=
  List.Pairwise.map encodeRoot (fun _ _ h he => h (encodeRoot_injective he)) (F1.nodup_allWords k)

theorem rootHistories_length (k : Nat) : (rootHistories k).length=2^k := by
  simp only [rootHistories,List.length_map,F1.length_allWords]

/-- A complete duplicate-free enumeration of genuine coefficient/carry
histories, not merely the coefficient loops after forgetting their carries. -/
theorem exact_root_count (k : Nat) (hk : 0 < k) :
    (rootHistories k).Nodup ∧
      (∀ tr, tr ∈ rootHistories k ↔ RootHistory k tr) ∧ (rootHistories k).length=2^k :=
  ⟨rootHistories_nodup k,mem_rootHistories k hk,rootHistories_length k⟩

def rootPrefix (k : Nat) (tr : Trace) (h : RootHistory k tr) : PortPrefix (5*k) 1 overflow :=
  columnsPrefix k [tr] ⟨h.2.1,h.2.2,trivial⟩

end P196.PaperAdjacentCounts
