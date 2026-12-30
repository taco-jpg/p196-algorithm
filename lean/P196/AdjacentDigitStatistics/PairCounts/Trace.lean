import P196.AdjacentDigitStatistics.AdjacentOnes.Main

/-! Exact temporal concatenation, splitting, and pointwise semantics for
the finite carry-labelled traces counted in this package. -/
namespace P196.PaperAdjacentCounts

open PaperAdjacentOnes

def value (tr : Trace) (t : Nat) : Nat := tr.coefficients.getD t tr.stop

def join (a b : Trace) : Trace :=
  ⟨a.start,b.stop,a.coefficients++b.coefficients,a.carries++b.carries,a.ports++b.ports⟩

theorem realizes_lengths {gs : List Bool} {ss : List Port} {x : Nat} {tr : Trace}
    (h : Realizes gs ss x tr) : ss.length=gs.length ∧
      tr.coefficients.length=gs.length ∧ tr.carries.length=gs.length ∧ tr.ports.length=gs.length := by
  induction gs generalizing ss x tr with
  | nil =>
    cases ss with
    | nil => obtain ⟨_,rfl⟩ := h; simp [emptyTrace]
    | cons s ss => exact False.elim h
  | cons g gs ih =>
    cases ss with
    | nil => exact False.elim h
    | cons s ss =>
      obtain ⟨c,y,o,tail,_,ht,rfl⟩ := h
      obtain ⟨hl,hx,hc,ho⟩ := ih ht
      simp [prepend,hl,hx,hc,ho]

theorem realizes_stop_bound {gs : List Bool} {ss : List Port} {x : Nat} {tr : Trace}
    (h : Realizes gs ss x tr) : tr.stop ≤ 18 := by
  induction gs generalizing ss x tr with
  | nil => cases ss with
    | nil => obtain ⟨hx,rfl⟩ := h; exact hx
    | cons s ss => exact False.elim h
  | cons g gs ih => cases ss with
    | nil => exact False.elim h
    | cons s ss =>
      obtain ⟨c,y,o,tail,_,ht,rfl⟩ := h
      change tail.stop ≤ 18
      exact ih ht

theorem value_start {gs : List Bool} {ss : List Port} {x : Nat} {tr : Trace}
    (h : Realizes gs ss x tr) : value tr 0=x := by
  cases gs with
  | nil => cases ss with
    | nil => rw [h.2]; rfl
    | cons s ss => exact False.elim h
  | cons g gs => cases ss with
    | nil => exact False.elim h
    | cons s ss => obtain ⟨c,y,o,tail,_,_,rfl⟩ := h; rfl

theorem value_final {gs : List Bool} {ss : List Port} {x : Nat} {tr : Trace}
    (h : Realizes gs ss x tr) : value tr gs.length=tr.stop := by
  have hl := (realizes_lengths h).2.1
  simp [value,← hl,List.getElem?_eq_none (Nat.le_refl tr.coefficients.length)]

theorem realizes_pointwise {gs : List Bool} {ss : List Port} {x : Nat} {tr : Trace}
    (h : Realizes gs ss x tr) (t : Nat) (ht : t < gs.length) :
    Step (gs.getD t false) (ss.getD t ⟨0,0,0⟩) (value tr t) (tr.carries.getD t false)
      (value tr (t+1)) (tr.ports.getD t ⟨0,0,0⟩) := by
  induction gs generalizing ss x tr t with
  | nil => simp at ht
  | cons g gs ih =>
    cases ss with
    | nil => exact False.elim h
    | cons s ss =>
      obtain ⟨c,y,o,tail,hs,hr,rfl⟩ := h
      cases t with
      | zero =>
        change Step g s x c (value tail 0) o
        rw [value_start hr]
        exact hs
      | succ t => exact ih hr t (by simpa using ht)

theorem value_bounded {gs : List Bool} {ss : List Port} {x : Nat} {tr : Trace}
    (h : Realizes gs ss x tr) (t : Nat) (ht : t ≤ gs.length) : value tr t ≤ 18 := by
  by_cases he : t < gs.length
  · exact (realizes_pointwise h t he).1
  · have heq : t=gs.length := by omega
    rw [heq,value_final h]
    exact realizes_stop_bound h

theorem join_empty_left (x : Nat) (tr : Trace) (he : tr.start=x) : join (emptyTrace x) tr=tr := by
  cases tr
  simp only [Trace.mk.injEq] at he ⊢
  simp_all [join,emptyTrace]

theorem join_prepend (x : Nat) (c : Bool) (o : Port) (a b : Trace) :
    join (prepend x c o a) b=prepend x c o (join a b) := rfl

theorem realizes_join {gs hs : List Bool} {ss tt : List Port} {x : Nat} {a b : Trace}
    (ha : Realizes gs ss x a) (hb : Realizes hs tt a.stop b) :
    Realizes (gs++hs) (ss++tt) x (join a b) := by
  induction gs generalizing ss x a with
  | nil =>
    cases ss with
    | nil =>
      obtain ⟨_,rfl⟩ := ha
      rw [join_empty_left x b hb.start_eq]
      exact hb
    | cons s ss => exact False.elim ha
  | cons g gs ih =>
    cases ss with
    | nil => exact False.elim ha
    | cons s ss =>
      obtain ⟨c,y,o,tail,hstep,htail,rfl⟩ := ha
      exact ⟨c,y,o,join tail b,hstep,ih htail hb,rfl⟩

theorem realizes_split (gs hs : List Bool) (ss tt : List Port)
    (hlen : ss.length=gs.length) {x : Nat} {tr : Trace}
    (h : Realizes (gs++hs) (ss++tt) x tr) :
    ∃ a b, Realizes gs ss x a ∧ Realizes hs tt a.stop b ∧ tr=join a b := by
  induction gs generalizing ss x tr with
  | nil =>
    have he : ss=[] := List.length_eq_zero_iff.mp hlen
    subst ss
    refine ⟨emptyTrace x,tr,⟨h.start_bound,rfl⟩,h,?_⟩
    exact (join_empty_left x tr h.start_eq).symm
  | cons g gs ih =>
    cases ss with
    | nil => simp at hlen
    | cons s ss =>
      obtain ⟨c,y,o,tail,hstep,htail,rfl⟩ := h
      obtain ⟨a,b,ha,hb,he⟩ := ih ss (by simpa using hlen) htail
      refine ⟨prepend x c o a,b,⟨c,y,o,a,hstep,ha,rfl⟩,hb,?_⟩
      rw [he]
      rfl

theorem getD_append_right {α : Type} (a b : List α) (t : Nat) (d : α) :
    (a++b).getD (a.length+t) d=b.getD t d := by
  simp [List.getElem?_append,show ¬ a.length+t<a.length by omega,
    show a.length+t-a.length=t by omega]

theorem value_join_right (a b : Trace) (t : Nat) :
    value (join a b) (a.coefficients.length+t)=value b t := by
  exact getD_append_right a.coefficients b.coefficients t b.stop

theorem split_boundary {gs hs : List Bool} {ss tt : List Port} {x : Nat} {a b : Trace}
    (ha : Realizes gs ss x a) (hb : Realizes hs tt a.stop b) :
    value (join a b) gs.length=a.stop := by
  have hl := (realizes_lengths ha).2.1
  rw [← hl,show a.coefficients.length=a.coefficients.length+0 by omega,value_join_right]
  exact value_start hb

theorem takeFn_length {α : Type} (n : Nat) (f : Nat → α) : (takeFn n f).length=n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp [takeFn,ih]

theorem takeFn_getD {α : Type} (n : Nat) (f : Nat → α) (d : α) (t : Nat) (ht : t < n) :
    (takeFn n f).getD t d=f t := by
  induction n generalizing f t with
  | zero => omega
  | succ n ih =>
    cases t with
    | zero => rfl
    | succ t => exact ih (fun t => f (t+1)) t (by omega)

theorem takeFn_add {α : Type} (n m : Nat) (f : Nat → α) :
    takeFn (n+m) f=takeFn n f ++ takeFn m (fun t => f (n+t)) := by
  induction n generalizing f with
  | zero => simp [takeFn]
  | succ n ih =>
    simp only [Nat.succ_add,takeFn,ih,List.cons_append]

def schedule (k : Nat) : List Bool := takeFn (5*k) overflow
def rootSchedule (k : Nat) : List Port := takeFn (5*k) (fun t => rootPort (overflow t))

theorem schedule_length (k : Nat) : (schedule k).length=5*k := takeFn_length _ _
theorem rootSchedule_length (k : Nat) : (rootSchedule k).length=5*k := takeFn_length _ _

theorem schedule_succ (k : Nat) : schedule (k+1)=G++schedule k := by
  unfold schedule
  rw [show 5*(k+1)=5+5*k by omega,takeFn_add]
  have hp : (fun t => overflow (5+t))=overflow := by
    funext t
    simp [overflow,Nat.add_mod]
  rw [hp]
  rfl

theorem rootSchedule_succ (k : Nat) : rootSchedule (k+1)=rootInputs++rootSchedule k := by
  unfold rootSchedule
  rw [show 5*(k+1)=5+5*k by omega,takeFn_add]
  have hp : (fun t => rootPort (overflow (5+t)))=(fun t => rootPort (overflow t)) := by
    funext t
    simp [overflow,Nat.add_mod]
  rw [hp]
  rfl

def Columns (gs : List Bool) : List Port → List Trace → Prop
  | _,[] => True
  | ss,tr::rest => Realizes gs ss tr.start tr ∧ tr.stop=tr.start ∧ Columns gs tr.ports rest

def traceAt (trs : List Trace) (i : Nat) : Trace := trs.getD i (emptyTrace 0)
def portsAt (ss : List Port) (trs : List Trace) : Nat → List Port
  | 0 => ss
  | i+1 => (traceAt trs i).ports

theorem traceAt_cons (tr : Trace) (trs : List Trace) (i : Nat) :
    traceAt (tr::trs) (i+1)=traceAt trs i := rfl

theorem portsAt_cons (ss : List Port) (tr : Trace) (trs : List Trace) (i : Nat) :
    portsAt ss (tr::trs) (i+1)=portsAt tr.ports trs i := by
  cases i <;> rfl

theorem columns_at {gs : List Bool} {ss : List Port} {trs : List Trace}
    (h : Columns gs ss trs) (i : Nat) (hi : i < trs.length) :
    Realizes gs (portsAt ss trs i) (traceAt trs i).start (traceAt trs i) ∧
      (traceAt trs i).stop=(traceAt trs i).start := by
  induction trs generalizing ss i with
  | nil => simp at hi
  | cons tr trs ih =>
    cases i with
    | zero => exact ⟨h.1,h.2.1⟩
    | succ i => simpa only [traceAt_cons,portsAt_cons] using ih h.2.2 i (by simpa using hi)

/-- A finite collection of complete closed temporal traces produces an
actual spatial prefix, with no freely chosen invisible digit or flag data. -/
def columnsPrefix (k : Nat) (trs : List Trace) (h : Columns (schedule k) (rootSchedule k) trs) :
    PortPrefix (5*k) trs.length overflow where
  coefficient := fun i t => value (traceAt trs i) t
  port := fun i t => (portsAt (rootSchedule k) trs i).getD t ⟨0,0,0⟩
  carry := fun i t => (traceAt trs i).carries.getD t false
  bounded := by
    intro i hi t ht
    exact value_bounded (columns_at h i hi).1 t (by rwa [schedule_length])
  closed := by
    intro i hi
    obtain ⟨hr,hc⟩ := columns_at h i hi
    rw [← schedule_length k,value_final hr,value_start hr,hc]
  steps := by
    intro i hi t ht
    have hs := realizes_pointwise (columns_at h i hi).1 t (by rwa [schedule_length])
    have hg := takeFn_getD (5*k) overflow false t ht
    simpa only [schedule,hg,portsAt] using hs
  canonical := by
    intro t ht
    exact takeFn_getD (5*k) (fun t => rootPort (overflow t)) ⟨0,0,0⟩ t ht

end P196.PaperAdjacentCounts
