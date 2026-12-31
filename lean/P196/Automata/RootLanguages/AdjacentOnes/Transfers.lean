import P196.Automata.RootLanguages.AdjacentOnes.Core

/-! Complete five-time transfers.  All finite certificates use kernel
reduction of the original carry-step enumerator, not assumed edge tables. -/
namespace P196.PaperAdjacentOnes

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def G : List Bool := [true,true,false,false,false]
def rootInputs : List Port := [⟨0,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
def secondInputs (u : Bool) : List Port :=
  [⟨0,1,0⟩,⟨1,bit u,bit u⟩,⟨0,0,1⟩,⟨0,0,2⟩,⟨0,1,5⟩]
def thirdInputs (a b : Bool) : List Port :=
  [⟨1,bit a,3+bit a⟩,⟨0,bit b,3+bit b⟩,⟨0,0,4⟩,⟨0,0,8⟩,⟨1,1,7⟩]
def fourthInputs (a b : Bool) : List Port :=
  [⟨1,bit a,5+bit a⟩,⟨1,bit b,bit b⟩,⟨0,0,4⟩,⟨0,1,9⟩,⟨1,0,7⟩]

def rootLoop (tr : Trace) : Prop :=
  ∃ u : Bool, tr.coefficients=[9,10,1,2,4] ∧
    tr.carries=[true,u,false,false,true] ∧ tr.ports=secondInputs u
instance (tr : Trace) : Decidable (rootLoop tr) := inferInstanceAs (Decidable (∃ _u : Bool, _))

private theorem root_table : (allPaths G rootInputs).all (fun tr =>
    decide (tr.start=9 ∧ (tr.stop=9 → rootLoop tr)))=true := by
  decide +kernel

theorem root_transfer {tr : Trace} (h : tr ∈ allPaths G rootInputs) :
    tr.start=9 ∧ (tr.stop=9 → rootLoop tr) :=
  of_decide_eq_true ((List.all_eq_true.mp root_table) tr h)

def rankSecond (x : Nat) : Nat := if x=13 then 3 else if x=12 then 2 else if x=11 then 1 else 0
def secondLoop (tr : Trace) : Prop :=
  ∃ a b : Bool, tr.coefficients=[13,3,4,8,16] ∧
    tr.carries=[a,b,false,false,true] ∧ tr.ports=thirdInputs a b
instance (tr : Trace) : Decidable (secondLoop tr) :=
  inferInstanceAs (Decidable (∃ _a _b : Bool, _))

private theorem second_table : ∀ u : Bool, (allPaths G (secondInputs u)).all (fun tr =>
    decide (u=false ∧ rankSecond tr.stop ≤ rankSecond tr.start ∧
      (rankSecond tr.stop=rankSecond tr.start → tr.start=13 ∧ tr.stop=13 ∧ secondLoop tr)))=true := by
  decide +kernel

theorem second_transfer {u : Bool} {tr : Trace} (h : tr ∈ allPaths G (secondInputs u)) :
    u=false ∧ rankSecond tr.stop ≤ rankSecond tr.start ∧
      (rankSecond tr.stop=rankSecond tr.start → tr.start=13 ∧ tr.stop=13 ∧ secondLoop tr) :=
  of_decide_eq_true ((List.all_eq_true.mp (second_table u)) tr h)

def rankThird (x : Nat) : Nat := if x=6 then 2 else if x=15 then 1 else 0
def thirdLoop (tr : Trace) : Prop :=
  ∃ a b : Bool, tr.coefficients=[15,10,4,8,17] ∧
    tr.carries=[a,b,false,true,false] ∧ tr.ports=fourthInputs a b
instance (tr : Trace) : Decidable (thirdLoop tr) :=
  inferInstanceAs (Decidable (∃ _a _b : Bool, _))

private theorem third_table : ∀ a b : Bool, (allPaths G (thirdInputs a b)).all (fun tr =>
    decide (rankThird tr.stop ≤ rankThird tr.start ∧
      (rankThird tr.stop=rankThird tr.start →
        a=true ∧ b=true ∧ tr.start=15 ∧ tr.stop=15 ∧ thirdLoop tr)))=true := by
  decide +kernel

theorem third_transfer {a b : Bool} {tr : Trace} (h : tr ∈ allPaths G (thirdInputs a b)) :
    rankThird tr.stop ≤ rankThird tr.start ∧
      (rankThird tr.stop=rankThird tr.start →
        a=true ∧ b=true ∧ tr.start=15 ∧ tr.stop=15 ∧ thirdLoop tr) :=
  of_decide_eq_true ((List.all_eq_true.mp (third_table a b)) tr h)

structure FifthPath where
  a : Bool
  b : Bool
  fourth : Trace
  fifth : Trace
  deriving DecidableEq, Repr

def fifthPaths : List FifthPath := [false,true].flatMap fun a =>
  [false,true].flatMap fun b =>
  (allPaths G (fourthInputs a b)).flatMap fun fourth =>
  (allPaths G fourth.ports).map fun fifth => ⟨a,b,fourth,fifth⟩

theorem mem_fifthPaths_iff (p : FifthPath) : p ∈ fifthPaths ↔
    Realizes G (fourthInputs p.a p.b) p.fourth.start p.fourth ∧
    Realizes G p.fourth.ports p.fifth.start p.fifth := by
  constructor
  · intro hp
    obtain ⟨a,_,b,_,fourth,h4,fifth,h5,he⟩ :=
      (by simpa only [fifthPaths,List.mem_flatMap,List.mem_map] using hp :
        ∃ a, a ∈ [false,true] ∧ ∃ b, b ∈ [false,true] ∧
        ∃ fourth, fourth ∈ allPaths G (fourthInputs a b) ∧
        ∃ fifth, fifth ∈ allPaths G fourth.ports ∧
          ({a:=a,b:=b,fourth:=fourth,fifth:=fifth} : FifthPath)=p)
    subst p
    exact ⟨allPaths_realizes h4,allPaths_realizes h5⟩
  · rintro ⟨h4,h5⟩
    simp only [fifthPaths,List.mem_flatMap,List.mem_map]
    refine ⟨p.a,by cases p.a <;> simp,p.b,by cases p.b <;> simp,
      p.fourth,mem_allPaths h4,p.fifth,mem_allPaths h5,?_⟩
    cases p; rfl

def inS (x y : Nat) : Prop := (x=9 ∧ y=9) ∨ (x=15 ∧ (y=0 ∨ y=9))
instance (x y : Nat) : Decidable (inS x y) := inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ (_ ∨ _))))

-- The 19-by-19 rank table is a candidate certificate only.  Every edge
-- inequality and the strictness outside the three-state set are checked below.
def rankFifth : Nat → Nat → Nat
  | 0,y => match y with
    | 0 => 1
    | 1 | 9 | 10 => 2
    | _ => 0
  | 6,y => match y with
    | 0 | 9 | 18 => 2
    | _ => 0
  | 7,y => match y with
    | 0 | 2 | 3 | 4 | 5 | 6 | 8 | 11 | 12 | 13 | 14 | 15 | 17 | 18 => 1
    | 1 | 9 | 10 => 3
    | 7 | 16 => 4
    | _ => 0
  | 8,y => match y with
    | 0 | 1 | 2 | 3 | 4 | 6 | 7 | 8 | 10 | 11 | 12 | 13 | 15 | 16 | 17 | 18 => 1
    | 5 | 9 | 14 => 2
    | _ => 0
  | 9,y => match y with
    | 0 | 1 | 2 | 4 | 5 | 6 | 7 | 9 => 1
    | 3 | 8 | 10 => 2
    | _ => 0
  | 15,y => match y with
    | 0 | 9 => 1
    | 18 => 2
    | _ => 0
  | 16,y => match y with
    | 0 | 2 | 3 | 4 | 5 | 6 | 8 | 9 | 11 | 12 | 13 | 14 | 15 | 17 | 18 => 1
    | 1 | 10 => 3
    | 7 | 16 => 4
    | _ => 0
  | 17,y => match y with
    | 0 | 1 | 2 | 3 | 4 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 15 | 16 | 17 | 18 => 1
    | 5 | 14 => 2
    | _ => 0
  | 18,y => match y with
    | 0 | 9 => 3
    | 1 | 10 => 2
    | _ => 0
  | _,_ => 0

end P196.PaperAdjacentOnes
