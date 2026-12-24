import P196.Certificates.Graphs.FiniteArithmetic.Formulas

/-! Multivariate integer affine endpoints and their exact translation to
the already verified finite arithmetic formula solver. -/

namespace PaperUniformTemplates

open PaperFiniteArithmetic

theorem sumI_add {d : Nat} (f g : Fin d → Int) :
    sumI (fun i => f i+g i)=sumI f+sumI g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change f 0+g 0+sumI (fun i => f i.succ+g i.succ)=
      (f 0+sumI (fun i => f i.succ))+(g 0+sumI (fun i => g i.succ))
    rw [ih]
    omega

theorem sumI_neg {d : Nat} (f : Fin d → Int) :
    sumI (fun i => -f i)= -sumI f := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change -f 0+sumI (fun i => -f i.succ)= -(f 0+sumI (fun i => f i.succ))
    rw [ih]
    omega

theorem sumI_sub {d : Nat} (f g : Fin d → Int) :
    sumI (fun i => f i-g i)=sumI f-sumI g := by
  simp only [Int.sub_eq_add_neg,sumI_add,sumI_neg]

theorem sumI_zero {d : Nat} : sumI (fun _ : Fin d => (0:Int))=0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [sumI,ih,Int.zero_add]

theorem dot_add_row {d : Nat} (f g : Fin d → Int) (x : Fin d → Nat) :
    dot (fun i => f i+g i) x=dot f x+dot g x := by
  simp only [dot,Int.add_mul,sumI_add]

theorem dot_sub_row {d : Nat} (f g : Fin d → Int) (x : Fin d → Nat) :
    dot (fun i => f i-g i) x=dot f x-dot g x := by
  simp only [dot,Int.sub_mul,sumI_sub]

theorem dot_add_arg {d : Nat} (f : Fin d → Int) (x y : Fin d → Nat) :
    dot f (fun i => x i+y i)=dot f x+dot f y := by
  simp only [dot,Int.natCast_add,Int.mul_add,sumI_add]

theorem dot_zero_row {d : Nat} (x : Fin d → Nat) : dot (fun _ => 0) x=0 := by
  simp only [dot,Int.zero_mul,sumI_zero]

theorem dot_coordinate {d : Nat} (i : Fin d) (x : Fin d → Nat) :
    dot (fun j => if j=i then 1 else 0) x=(x i:Int) := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [dot,sumI,if_pos rfl,ite_true,Int.one_mul,Fin.succ_ne_zero,
        if_false,Int.zero_mul,sumI_zero,Int.add_zero]
    · change (if (0:Fin (d+1))=i.succ then 1 else 0)*(x 0:Int)+
        dot (fun j => if j.succ=i.succ then 1 else 0) (fun j => x j.succ)=(x i.succ:Int)
      simp only [if_neg (Ne.symm (Fin.succ_ne_zero i)),Int.zero_mul,Int.zero_add,Fin.succ_inj]
      exact ih i (fun j => x j.succ)

structure Affine (d : Nat) where
  coef : Fin d → Int
  constant : Int
  deriving DecidableEq

namespace Affine

def eval {d : Nat} (f : Affine d) (x : Fin d → Nat) : Int := dot f.coef x+f.constant
def const (d : Nat) (a : Int) : Affine d := ⟨fun _ => 0,a⟩
def coordinate {d : Nat} (i : Fin d) : Affine d := ⟨fun j => if j=i then 1 else 0,0⟩
def add {d : Nat} (f g : Affine d) : Affine d := ⟨fun i => f.coef i+g.coef i,f.constant+g.constant⟩
def sub {d : Nat} (f g : Affine d) : Affine d := ⟨fun i => f.coef i-g.coef i,f.constant-g.constant⟩
def shift {d : Nat} (f : Affine d) (a : Fin d → Nat) : Affine d :=
  ⟨f.coef,dot f.coef a+f.constant⟩
def lift {d : Nat} (f : Affine d) : Affine (d+1) := ⟨Fin.cases 0 f.coef,f.constant⟩

@[simp] theorem eval_const (d : Nat) (a : Int) (x : Fin d → Nat) :
    (const d a).eval x=a := by simp only [eval,const,dot_zero_row,Int.zero_add]

@[simp] theorem eval_coordinate {d : Nat} (i : Fin d) (x : Fin d → Nat) :
    (coordinate i).eval x=(x i:Int) := by simp only [eval,coordinate,dot_coordinate,Int.add_zero]

@[simp] theorem eval_add {d : Nat} (f g : Affine d) (x : Fin d → Nat) :
    (f.add g).eval x=f.eval x+g.eval x := by
  simp only [eval,add,dot_add_row]
  omega

@[simp] theorem eval_sub {d : Nat} (f g : Affine d) (x : Fin d → Nat) :
    (f.sub g).eval x=f.eval x-g.eval x := by
  simp only [eval,sub,dot_sub_row]
  omega

@[simp] theorem eval_shift {d : Nat} (f : Affine d) (a x : Fin d → Nat) :
    (f.shift a).eval x=f.eval (fun i => a i+x i) := by
  simp only [eval,shift,dot_add_arg]
  omega

@[simp] theorem eval_lift {d : Nat} (f : Affine d) (z : Fin (d+1) → Nat) :
    f.lift.eval z=f.eval (fun i => z i.succ) := by
  simp only [eval,lift,dot,sumI,Fin.cases_zero,Fin.cases_succ,Int.zero_mul,Int.zero_add]

def le {d : Nat} (f g : Affine d) : Formula d :=
  .atom ⟨fun i => f.coef i-g.coef i,g.constant-f.constant⟩
def lt {d : Nat} (f g : Affine d) : Formula d :=
  .atom ⟨fun i => f.coef i-g.coef i,g.constant-f.constant-1⟩
def eq {d : Nat} (f g : Affine d) : Formula d := .conj (f.le g) (g.le f)

@[simp] theorem holds_le {d : Nat} (f g : Affine d) (x : Fin d → Nat) :
    (f.le g).Holds x ↔ f.eval x≤g.eval x := by
  simp only [le,Formula.Holds,Atom.Holds,dot_sub_row,eval]
  omega

@[simp] theorem holds_lt {d : Nat} (f g : Affine d) (x : Fin d → Nat) :
    (f.lt g).Holds x ↔ f.eval x<g.eval x := by
  simp only [lt,Formula.Holds,Atom.Holds,dot_sub_row,eval]
  omega

@[simp] theorem holds_eq {d : Nat} (f g : Affine d) (x : Fin d → Nat) :
    (f.eq g).Holds x ↔ f.eval x=g.eval x := by
  simp only [eq,Formula.Holds,holds_le]
  omega

end Affine

def allFormula {d : Nat} : List (Formula d) → Formula d
  | [] => .truth
  | f::fs => .conj f (allFormula fs)

def anyFormula {d : Nat} : List (Formula d) → Formula d
  | [] => .falsity
  | f::fs => .disj f (anyFormula fs)

theorem holds_allFormula {d : Nat} (fs : List (Formula d)) (x : Fin d → Nat) :
    (allFormula fs).Holds x ↔ ∀ f, f∈fs → f.Holds x := by
  induction fs with
  | nil => simp [allFormula,Formula.Holds]
  | cons f fs ih => simp only [allFormula,Formula.Holds,ih,List.mem_cons,forall_eq_or_imp]

theorem holds_anyFormula {d : Nat} (fs : List (Formula d)) (x : Fin d → Nat) :
    (anyFormula fs).Holds x ↔ ∃ f, f∈fs ∧ f.Holds x := by
  induction fs with
  | nil => simp [anyFormula,Formula.Holds]
  | cons f fs ih => simp only [anyFormula,Formula.Holds,ih,List.mem_cons,exists_eq_or_imp]

theorem solveFormula_false_spec {d : Nat} (f : Formula d) :
    solveFormula f=false ↔ ∀ x, ¬f.Holds x := by
  constructor
  · intro hf x hx
    have ht := (solveFormula_spec f).mpr ⟨x,hx⟩
    rw [hf] at ht
    cases ht
  · intro hn
    cases he : solveFormula f with
    | false => rfl
    | true =>
      obtain ⟨x,hx⟩ := (solveFormula_spec f).mp he
      exact False.elim (hn x hx)

def universalFormula {d : Nat} (f : Formula d) : Bool := !(solveFormula (.neg f))

theorem universalFormula_spec {d : Nat} (f : Formula d) :
    universalFormula f=true ↔ ∀ x, f.Holds x := by
  classical
  unfold universalFormula
  cases he : solveFormula (.neg f) with
  | false =>
    constructor
    · intro _ x
      exact Classical.byContradiction ((solveFormula_false_spec (.neg f)).mp he x)
    · intro _
      rfl
  | true =>
    constructor
    · intro h
      cases h
    · intro h
      obtain ⟨x,hx⟩ := (solveFormula_spec (.neg f)).mp he
      exact False.elim (hx (h x))

end PaperUniformTemplates
