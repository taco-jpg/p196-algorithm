import P196.CarryPreimageTransducers.Repeated101100Exterior.Graph

/-! Complete paired carry enumeration for the second spatial column.
Both root carries and second-column carries are retained in every trace. -/
namespace P196.PaperRepeated101100Exterior

open PaperRepeated101100

def rootOutput (b r : Nat) (c : Bool) : Port :=
  outputPort b (clock 0 r) (canonicalPort (clock 0 r)) (rootCoefficient b r) c

def pairNext (b r z : Nat) (c d : Bool) : Nat :=
  nextCoefficient b (clock 0 r) (rootOutput b r c) z d

def PairStep (b r z : Nat) (c d : Bool) (w : Nat) : Prop :=
  CarryStep b (clock 0 r) (rootCoefficient b r) c (rootCoefficient b (r+1)) ∧
    LocalStep b (clock 0 r) (rootOutput b r c) z d w

instance (b r z : Nat) (c d : Bool) (w : Nat) : Decidable (PairStep b r z c d w) :=
  inferInstanceAs (Decidable (_ ∧ _))

def pairOK (b r z : Nat) (c d : Bool) : Bool := decide (PairStep b r z c d (pairNext b r z c d))

theorem pair_step_check (b r z : Nat) (c d : Bool) (w : Nat) :
    PairStep b r z c d w ↔ pairOK b r z c d=true ∧ w=pairNext b r z c d := by
  simp only [pairOK,decide_eq_true_eq]
  constructor
  · intro h
    have he := h.2.2.2.2
    exact ⟨by simpa only [he] using h,he⟩
  · rintro ⟨h,rfl⟩
    exact h

structure PairTrace where
  start : Nat
  stop : Nat
  coefficients : List Nat
  rootCarries : List Bool
  carries : List Bool
  deriving DecidableEq, Repr

def emptyTrace (x : Nat) : PairTrace := ⟨x,x,[],[],[]⟩
def prepend (x : Nat) (c d : Bool) (tr : PairTrace) : PairTrace :=
  ⟨x,tr.stop,x::tr.coefficients,c::tr.rootCarries,d::tr.carries⟩

def Realizes (b : Nat) : Nat → Nat → Nat → PairTrace → Prop
  | _,0,x,tr => x ≤ 2*b-2 ∧ tr=emptyTrace x
  | r,n+1,x,tr => ∃ c d y tail,
      PairStep b r x c d y ∧ Realizes b (r+1) n y tail ∧ tr=prepend x c d tail

def paths (b : Nat) : Nat → Nat → Nat → List PairTrace
  | _,0,x => if x ≤ 2*b-2 then [emptyTrace x] else []
  | r,n+1,x => [false,true].flatMap fun c => [false,true].flatMap fun d =>
      if pairOK b r x c d then
        (paths b (r+1) n (pairNext b r x c d)).map (prepend x c d)
      else []

/-- Exact completeness: every actual choice of both carry words appears,
and every listed trajectory satisfies all six local column equations. -/
theorem mem_paths (b r n x : Nat) (tr : PairTrace) :
    tr ∈ paths b r n x ↔ Realizes b r n x tr := by
  induction n generalizing r x tr with
  | zero =>
    by_cases hx : x ≤ 2*b-2 <;> simp [paths,Realizes,hx,eq_comm]
  | succ n ih =>
    constructor
    · intro hm
      obtain ⟨c,_,hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨d,_,hm⟩ := List.mem_flatMap.mp hm
      by_cases hc : pairOK b r x c d=true
      · simp only [hc,if_true,List.mem_map] at hm
        obtain ⟨tail,ht,he⟩ := hm
        exact ⟨c,d,pairNext b r x c d,tail,
          (pair_step_check _ _ _ _ _ _).mpr ⟨hc,rfl⟩,(ih _ _ _).mp ht,he.symm⟩
      · simp [hc] at hm
    · rintro ⟨c,d,y,tail,hs,ht,he⟩
      obtain ⟨hc,hy⟩ := (pair_step_check _ _ _ _ _ _).mp hs
      subst y tr
      apply List.mem_flatMap.mpr
      refine ⟨c,by cases c <;> simp,?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨d,by cases d <;> simp,?_⟩
      simp only [hc,if_true,List.mem_map]
      exact ⟨tail,(ih _ _ _).mpr ht,rfl⟩

theorem Realizes.start_bound {b r n x : Nat} {tr : PairTrace}
    (h : Realizes b r n x tr) : x ≤ 2*b-2 := by
  cases n with
  | zero => exact h.1
  | succ n => obtain ⟨_,_,_,_,hs,_,_⟩ := h; exact hs.2.1

def traceFn (n : Nat) (x : Nat → Nat) (c d : Nat → Bool) : PairTrace :=
  ⟨x 0,x n,PaperAdjacentOnes.takeFn n x,PaperAdjacentOnes.takeFn n c,PaperAdjacentOnes.takeFn n d⟩

theorem realizes_pointwise (b r n : Nat) (x : Nat → Nat) (c d : Nat → Bool)
    (hx : x n ≤ 2*b-2)
    (hs : ∀ t, t < n → PairStep b (r+t) (x t) (c t) (d t) (x (t+1))) :
    Realizes b r n (x 0) (traceFn n x c d) := by
  induction n generalizing r x c d with
  | zero => exact ⟨hx,rfl⟩
  | succ n ih =>
    refine ⟨c 0,d 0,x 1,traceFn n (fun t => x (t+1)) (fun t => c (t+1)) (fun t => d (t+1)),
      by simpa using hs 0 (by omega),?_,rfl⟩
    apply ih (r+1) (fun t => x (t+1)) (fun t => c (t+1)) (fun t => d (t+1)) hx
    intro t ht
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hs (t+1) (by omega)

def rank5 (phase x : Nat) : Nat :=
  [[0,0,1,0,0,0,1,0,0],
   [0,0,0,0,1,0,0,0,0],
   [0,0,0,0,0,0,0,0,0],
   [0,0,0,0,0,0,0,0,1],
   [0,0,0,0,0,1,1,0,0],
   [0,1,0,1,0,0,0,0,0]].getD phase [] |>.getD x 0

def rank6 (phase x : Nat) : Nat := if phase=4 ∧ x=9 then 1 else 0
def rank (b phase x : Nat) : Nat := if b=5 then rank5 phase x else rank6 phase x

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem rank5_certificate : ∀ phase : Fin 6, ∀ x : Fin 9,
    (paths 5 phase.val 6 x.val).all (fun tr => decide (rank5 phase.val tr.stop < rank5 phase.val x.val))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem rank6_certificate : ∀ phase : Fin 6, ∀ x : Fin 11,
    (paths 6 phase.val 6 x.val).all (fun tr => decide (rank6 phase.val tr.stop < rank6 phase.val x.val))=true := by
  decide +kernel

theorem six_step_rank {b phase x : Nat} (hb : b=5 ∨ b=6) (hp : phase < 6)
    {tr : PairTrace} (h : Realizes b phase 6 x tr) : rank b phase tr.stop < rank b phase x := by
  have hx := h.start_bound
  have hm := (mem_paths b phase 6 x tr).mpr h
  rcases hb with rfl | rfl
  · have hc := (List.all_eq_true.mp (rank5_certificate ⟨phase,hp⟩ ⟨x,by omega⟩)) tr hm
    simpa [rank] using hc
  · have hc := (List.all_eq_true.mp (rank6_certificate ⟨phase,hp⟩ ⟨x,by omega⟩)) tr hm
    simpa [rank] using hc

theorem pointwise_rank {b phase : Nat} (hb : b=5 ∨ b=6) (hp : phase < 6)
    (x : Nat → Nat) (c d : Nat → Bool) (hx : x 6 ≤ 2*b-2)
    (hs : ∀ t, t < 6 → PairStep b (phase+t) (x t) (c t) (d t) (x (t+1))) :
    rank b phase (x 6) < rank b phase (x 0) :=
  six_step_rank hb hp (realizes_pointwise b phase 6 x c d hx hs)

end P196.PaperRepeated101100Exterior
