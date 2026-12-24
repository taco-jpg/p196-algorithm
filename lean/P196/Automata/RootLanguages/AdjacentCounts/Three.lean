import P196.Automata.RootLanguages.AdjacentCounts.Root

/-! Raw three-column histories and their actual spatial-prefix semantics. -/
namespace P196.PaperAdjacentCounts

open PaperAdjacentOnes

structure Three where
  one : Trace
  two : Trace
  three : Trace
  deriving DecidableEq, Repr

theorem three_ext {a b : Three} (h0 : a.one=b.one) (h1 : a.two=b.two) (h2 : a.three=b.three) : a=b := by
  cases a
  cases b
  simp_all

def ThreeHistory (k : Nat) (h : Three) : Prop :=
  0 < h.one.start ∧ Columns (schedule k) (rootSchedule k) [h.one,h.two,h.three]

def BasedThree (k : Nat) (h : Three) : Prop :=
  Realizes (schedule k) (rootSchedule k) 9 h.one ∧ h.one.stop=9 ∧
  Realizes (schedule k) h.one.ports 13 h.two ∧ h.two.stop=13 ∧
  Realizes (schedule k) h.two.ports 15 h.three ∧ h.three.stop=15

def threePrefix (k : Nat) (h : Three) (hh : ThreeHistory k h) : PortPrefix (5*k) 3 overflow :=
  columnsPrefix k [h.one,h.two,h.three] hh.2

theorem based_three_history {k : Nat} {h : Three} (hh : BasedThree k h) : ThreeHistory k h := by
  obtain ⟨h0,e0,h1,e1,h2,e2⟩ := hh
  refine ⟨by have := h0.start_eq; omega,?_,e0.trans h0.start_eq.symm,
    ?_,e1.trans h1.start_eq.symm,?_,e2.trans h2.start_eq.symm,trivial⟩
  · simpa only [h0.start_eq] using h0
  · simpa only [h1.start_eq] using h1
  · simpa only [h2.start_eq] using h2

theorem three_history_iff_based (k : Nat) (hk : 0 < k) (h : Three) :
    ThreeHistory k h ↔ BasedThree k h := by
  constructor
  · intro hh
    let P := (threePrefix k h hh).toActual
    have h0 := first_boundaries P (by decide) 0 hk
    have h1 := (second_ports P hk (by decide) 0 hk).1
    have h2 := (third_ports P hk (by decide) 0 hk).1
    change value h.one 0=9 at h0
    change value h.two 0=13 at h1
    change value h.three 0=15 at h2
    obtain ⟨_,hr0,hc0,hr1,hc1,hr2,hc2,_⟩ := hh
    rw [value_start hr0] at h0
    rw [value_start hr1] at h1
    rw [value_start hr2] at h2
    exact ⟨by rwa [h0] at hr0,hc0.trans h0,by rwa [h1] at hr1,hc1.trans h1,
      by rwa [h2] at hr2,hc2.trans h2⟩
  · exact based_three_history

/-- The next five-time boundary is derived from the frozen all-k
rigidity theorem applied to the actual prefix of these raw traces. -/
theorem three_next_boundary {k : Nat} {h : Three} (hk : 0 < k) (hh : BasedThree k h) :
    value h.one 5=9 ∧ value h.two 5=13 ∧ value h.three 5=15 := by
  let P := (threePrefix k h (based_three_history hh)).toActual
  have h0 := next_of_constant k 9 hk (boundary P 0) (boundary_closed P 0 (by decide))
    (first_boundaries P (by decide)) 0 hk
  have h1 := next_of_constant k 13 hk (boundary P 1) (boundary_closed P 1 (by decide))
    (fun j hj => (second_ports P hk (by decide) j hj).1) 0 hk
  have h2 := next_of_constant k 15 hk (boundary P 2) (boundary_closed P 2 (by decide))
    (fun j hj => (third_ports P hk (by decide) j hj).1) 0 hk
  exact ⟨h0,h1,h2⟩

def secondBlock : Trace :=
  ⟨13,13,[13,3,4,8,16],[true,true,false,false,true],thirdInputs true true⟩

def thirdBlock (a b : Bool) : Trace :=
  ⟨15,15,[15,10,4,8,17],[a,b,false,true,false],fourthInputs a b⟩

theorem secondBlock_realizes : Realizes G (rootBlock false).ports 13 secondBlock := by
  apply (mem_paths G (rootBlock false).ports 13 secondBlock).mp
  decide +kernel

theorem thirdBlock_realizes (a b : Bool) : Realizes G secondBlock.ports 15 (thirdBlock a b) := by
  apply (mem_paths G secondBlock.ports 15 (thirdBlock a b)).mp
  cases a <;> cases b <;> decide +kernel

def threeBlock (a b : Bool) : Three := ⟨rootBlock false,secondBlock,thirdBlock a b⟩
def emptyThree : Three := ⟨emptyTrace 9,emptyTrace 13,emptyTrace 15⟩
def joinThree (a b : Three) : Three := ⟨join a.one b.one,join a.two b.two,join a.three b.three⟩

theorem threeBlock_realizes (a b : Bool) : BasedThree 1 (threeBlock a b) :=
  ⟨rootBlock_realizes false,rfl,secondBlock_realizes,rfl,thirdBlock_realizes a b,rfl⟩

theorem emptyThree_realizes : BasedThree 0 emptyThree :=
  ⟨⟨by decide,rfl⟩,rfl,⟨by decide,rfl⟩,rfl,⟨by decide,rfl⟩,rfl⟩

theorem threeBlock_complete (h : Three) (hh : BasedThree 1 h) :
    ∃ a b : Bool, h=threeBlock a b := by
  obtain ⟨h0,e0,h1,e1,h2,e2⟩ := hh
  obtain ⟨_,u,hu⟩ := rootBlock_complete h0 e0
  have h1' : Realizes G (secondInputs u) 13 h.two := by
    rw [hu] at h1
    exact h1
  have hcert1 := second_transfer (mem_allPaths h1')
  have hue : u=false := hcert1.1
  subst u
  have hr1 : rankSecond h.two.stop=rankSecond h.two.start := by rw [e1,h1.start_eq]
  obtain ⟨hs1,ht1,a,b,hx1,hc1,hp1⟩ := hcert1.2.2 hr1
  have h2' : Realizes G (thirdInputs a b) 15 h.three := by
    rwa [hp1] at h2
  have hr2 : rankThird h.three.stop=rankThird h.three.start := by rw [e2,h2.start_eq]
  obtain ⟨ha,hb,hs2,ht2,c,d,hx2,hc2,hp2⟩ := (third_transfer (mem_allPaths h2')).2 hr2
  subst a b
  refine ⟨c,d,three_ext hu ?_ ?_⟩
  · exact trace_ext hs1 ht1 hx1 hc1 hp1
  · exact trace_ext hs2 ht2 hx2 hc2 hp2

theorem threeBlock_join (a b : Bool) {k : Nat} {h : Three} (hh : BasedThree k h) :
    BasedThree (k+1) (joinThree (threeBlock a b) h) := by
  obtain ⟨h0,e0,h1,e1,h2,e2⟩ := hh
  refine ⟨?_,e0,?_,e1,?_,e2⟩
  · rw [schedule_succ,rootSchedule_succ]
    exact realizes_join (rootBlock_realizes false) h0
  · rw [schedule_succ]
    exact realizes_join secondBlock_realizes h1
  · rw [schedule_succ]
    exact realizes_join (thirdBlock_realizes a b) h2

end P196.PaperAdjacentCounts
