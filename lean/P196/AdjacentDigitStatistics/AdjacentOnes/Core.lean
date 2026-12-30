import P196.AdjacentDigitStatistics.TripleOnes.Columns

/-!
Literal temporal transfers for the decimal position automaton.  The finite
enumerator below is proved equivalent to the carry equations of the existing
`MultiCounterJunction.TStep`; it records every chosen carry and output port.
-/
namespace P196.PaperAdjacentOnes

open MultiCounterJunction

abbrev bit := PaperTripleOnes.bit

structure Port where
  low : Nat
  high : Nat
  digit : Nat
  deriving DecidableEq, Repr

def project (s : TState) : Port := ⟨s.a,s.h,s.z⟩
def Port.state (s : Port) (e : Bool) : TState := ⟨s.low,s.high,s.digit,e⟩

def nextCoeff (g : Bool) (s : Port) (x : Nat) (c : Bool) : Nat :=
  (x+s.low)%10 + if g then s.digit else (x+bit c)%10

def nextPort (s : Port) (x : Nat) (c : Bool) : Port :=
  ⟨(x+s.low)/10,bit c,(x+bit c)%10⟩

def Step (g : Bool) (s : Port) (x : Nat) (c : Bool) (y : Nat) (o : Port) : Prop :=
  x ≤ 18 ∧ y ≤ 18 ∧ (x+bit c)/10=s.high ∧
    y=nextCoeff g s x c ∧ o=nextPort s x c

instance (g : Bool) (s : Port) (x : Nat) (c : Bool) (y : Nat) (o : Port) :
    Decidable (Step g s x c y o) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

theorem step_of_tstep {g : Bool} {x y : Nat} {s o : TState}
    (hx : x ≤ 18) (hy : y ≤ 18) (h : TStep 10 (bit g) x y s o) :
    ∃ c : Bool, Step g (project s) x c y (project o) := by
  obtain ⟨c,hc,hd,hy',ho⟩ := h
  have he : c=0 ∨ c=1 := by omega
  rcases he with he | he <;> subst c
  · refine ⟨false,hx,hy,hd,?_,?_⟩
    · cases g <;> simpa [nextCoeff,bit,PaperTripleOnes.bit,project] using hy'
    · subst o; rfl
  · refine ⟨true,hx,hy,hd,?_,?_⟩
    · cases g <;> simpa [nextCoeff,bit,PaperTripleOnes.bit,project] using hy'
    · subst o; rfl

/-- Every enumerated arithmetic step has an actual transducer lift, with
the correct mismatch flag and the same outgoing high carry. -/
theorem tstep_of_step {g : Bool} {s o : Port} {x y : Nat} {c : Bool}
    (h : Step g s x c y o) (e : Bool) :
    ∃ e', TStep 10 (bit g) x y (s.state e) (o.state e') ∧ o.high=bit c := by
  obtain ⟨hx,hy,hd,he,ho⟩ := h
  subst o
  refine ⟨e || decide ((x+s.low)%10 ≠ if g then s.digit else (x+bit c)%10),?_,rfl⟩
  refine ⟨bit c,by cases c <;> decide,hd,?_,?_⟩
  · cases g <;> simpa [bit,PaperTripleOnes.bit,nextCoeff,Port.state] using he
  · cases g <;> rfl

def stepOK (g : Bool) (s : Port) (x : Nat) (c : Bool) : Bool :=
  decide (x ≤ 18 ∧ nextCoeff g s x c ≤ 18 ∧ (x+bit c)/10=s.high)

theorem step_iff_check (g : Bool) (s : Port) (x : Nat) (c : Bool) (y : Nat) (o : Port) :
    Step g s x c y o ↔ stepOK g s x c=true ∧ y=nextCoeff g s x c ∧ o=nextPort s x c := by
  simp only [Step,stepOK,decide_eq_true_eq]
  constructor
  · rintro ⟨hx,hy,hd,he,ho⟩
    exact ⟨⟨hx,by simpa only [← he] using hy,hd⟩,he,ho⟩
  · rintro ⟨⟨hx,hy,hd⟩,he,ho⟩
    exact ⟨hx,by simpa only [he] using hy,hd,he,ho⟩

structure Trace where
  start : Nat
  stop : Nat
  coefficients : List Nat
  carries : List Bool
  ports : List Port
  deriving DecidableEq, Repr

def emptyTrace (x : Nat) : Trace := ⟨x,x,[],[],[]⟩
def prepend (x : Nat) (c : Bool) (o : Port) (tr : Trace) : Trace :=
  ⟨x,tr.stop,x::tr.coefficients,c::tr.carries,o::tr.ports⟩

def Realizes : List Bool → List Port → Nat → Trace → Prop
  | [],[],x,tr => x ≤ 18 ∧ tr=emptyTrace x
  | g::gs,s::ss,x,tr => ∃ c y o tail,
      Step g s x c y o ∧ Realizes gs ss y tail ∧ tr=prepend x c o tail
  | _,_,_,_ => False

def paths : List Bool → List Port → Nat → List Trace
  | [],[],x => if x ≤ 18 then [emptyTrace x] else []
  | g::gs,s::ss,x => [false,true].flatMap fun c =>
      if stepOK g s x c then
        (paths gs ss (nextCoeff g s x c)).map (prepend x c (nextPort s x c))
      else []
  | _,_,_ => []

/-- Exhaustiveness and soundness of the complete carry-word enumeration. -/
theorem mem_paths (gs : List Bool) (ss : List Port) (x : Nat) (tr : Trace) :
    tr ∈ paths gs ss x ↔ Realizes gs ss x tr := by
  induction gs generalizing ss x tr with
  | nil =>
    cases ss with
    | nil =>
      by_cases hx : x ≤ 18 <;> simp [paths,Realizes,hx,eq_comm]
    | cons s ss => simp [paths,Realizes]
  | cons g gs ih =>
    cases ss with
    | nil => simp [paths,Realizes]
    | cons s ss =>
      constructor
      · intro hm
        obtain ⟨c,_,hm⟩ := List.mem_flatMap.mp hm
        by_cases hc : stepOK g s x c=true
        · simp only [hc,↓reduceIte,List.mem_map] at hm
          obtain ⟨tail,ht,he⟩ := hm
          exact ⟨c,nextCoeff g s x c,nextPort s x c,tail,
            (step_iff_check g s x c _ _).mpr ⟨hc,rfl,rfl⟩,
            (ih ss _ tail).mp ht,he.symm⟩
        · simp [hc] at hm
      · rintro ⟨c,y,o,tail,hs,ht,he⟩
        obtain ⟨hc,hy,ho⟩ := (step_iff_check g s x c y o).mp hs
        subst y o tr
        apply List.mem_flatMap.mpr
        refine ⟨c,by cases c <;> simp,?_⟩
        simp only [hc,↓reduceIte,List.mem_map]
        exact ⟨tail,(ih ss _ tail).mpr ht,rfl⟩

theorem Realizes.start_eq {gs : List Bool} {ss : List Port} {x : Nat} {tr : Trace}
    (h : Realizes gs ss x tr) : tr.start=x := by
  cases gs with
  | nil => cases ss with
    | nil => rw [h.2]; rfl
    | cons s ss => exact False.elim h
  | cons g gs => cases ss with
    | nil => exact False.elim h
    | cons s ss => obtain ⟨c,y,o,tail,_,_,rfl⟩ := h; rfl

theorem Realizes.start_bound {gs : List Bool} {ss : List Port} {x : Nat} {tr : Trace}
    (h : Realizes gs ss x tr) : x ≤ 18 := by
  cases gs with
  | nil => cases ss with
    | nil => exact h.1
    | cons s ss => exact False.elim h
  | cons g gs => cases ss with
    | nil => exact False.elim h
    | cons s ss => obtain ⟨c,y,o,tail,hs,_,_⟩ := h; exact hs.1

def allPaths (gs : List Bool) (ss : List Port) : List Trace :=
  (List.range 19).flatMap (paths gs ss)

theorem mem_allPaths {gs : List Bool} {ss : List Port} {x : Nat} {tr : Trace}
    (h : Realizes gs ss x tr) : tr ∈ allPaths gs ss := by
  exact List.mem_flatMap.mpr ⟨x,List.mem_range.mpr (by have := h.start_bound; omega),
    (mem_paths gs ss x tr).mpr h⟩

theorem allPaths_realizes {gs : List Bool} {ss : List Port} {tr : Trace}
    (h : tr ∈ allPaths gs ss) : Realizes gs ss tr.start tr := by
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp h
  have hr := (mem_paths gs ss x tr).mp hx
  simpa only [hr.start_eq] using hr

def takeFn {α : Type} : Nat → (Nat → α) → List α
  | 0,_ => []
  | n+1,f => f 0 :: takeFn n (fun t => f (t+1))

def traceFn (n : Nat) (x : Nat → Nat) (c : Nat → Bool) (o : Nat → Port) : Trace :=
  ⟨x 0,x n,takeFn n x,takeFn n c,takeFn n o⟩

theorem realizes_pointwise (n : Nat) (g : Nat → Bool) (s : Nat → Port)
    (x : Nat → Nat) (c : Nat → Bool) (o : Nat → Port)
    (hx : x n ≤ 18)
    (hs : ∀ t, t < n → Step (g t) (s t) (x t) (c t) (x (t+1)) (o t)) :
    Realizes (takeFn n g) (takeFn n s) (x 0) (traceFn n x c o) := by
  induction n generalizing g s x c o with
  | zero => exact ⟨hx,rfl⟩
  | succ n ih =>
    refine ⟨c 0,x 1,o 0,traceFn n (fun t => x (t+1)) (fun t => c (t+1))
      (fun t => o (t+1)),hs 0 (by omega),?_,?_⟩
    · exact ih (fun t => g (t+1)) (fun t => s (t+1)) (fun t => x (t+1))
        (fun t => c (t+1)) (fun t => o (t+1)) hx
        (fun t ht => hs (t+1) (by omega))
    · rfl

end P196.PaperAdjacentOnes
