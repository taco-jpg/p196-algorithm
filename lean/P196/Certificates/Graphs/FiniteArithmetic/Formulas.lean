import P196.Certificates.Graphs.FiniteArithmetic.Inequalities

/-! Complete finite Boolean combinations of integer inequalities. The
normal form and its finite arithmetic tests are proved against the original
formula, including arbitrary negation and empty conjunction/disjunction. -/

namespace PaperFiniteArithmetic

structure Atom (d : Nat) where
  row : Fin d → Int
  rhs : Int

def Atom.Holds {d : Nat} (a : Atom d) (z : Fin d → Nat) : Prop := dot a.row z≤a.rhs

def Atom.negative {d : Nat} (a : Atom d) : Atom d := ⟨fun j => -a.row j,-a.rhs-1⟩

theorem Atom.negative_iff {d : Nat} (a : Atom d) (z : Fin d → Nat) :
    a.negative.Holds z ↔ ¬a.Holds z := (negated_inequality a.row a.rhs z).symm

inductive Formula (d : Nat) where
  | truth : Formula d
  | falsity : Formula d
  | atom : Atom d → Formula d
  | conj : Formula d → Formula d → Formula d
  | disj : Formula d → Formula d → Formula d
  | neg : Formula d → Formula d

def Formula.Holds {d : Nat} : Formula d → (Fin d → Nat) → Prop
  | .truth,_ => True
  | .falsity,_ => False
  | .atom a,z => a.Holds z
  | .conj f g,z => f.Holds z ∧ g.Holds z
  | .disj f g,z => f.Holds z ∨ g.Holds z
  | .neg f,z => ¬f.Holds z

def Conjunction {d : Nat} (xs : List (Atom d)) (z : Fin d → Nat) : Prop :=
  ∀ a, a ∈ xs → a.Holds z

def Disjunction {d : Nat} (xss : List (List (Atom d))) (z : Fin d → Nat) : Prop :=
  ∃ xs, xs ∈ xss ∧ Conjunction xs z

def cross {d : Nat} (xs ys : List (List (Atom d))) : List (List (Atom d)) :=
  xs.flatMap fun x => ys.map (fun y => x++y)

theorem conjunction_append {d : Nat} (xs ys : List (Atom d)) (z : Fin d → Nat) :
    Conjunction (xs++ys) z ↔ Conjunction xs z ∧ Conjunction ys z := by
  simp only [Conjunction,List.mem_append]
  constructor
  · intro h
    exact ⟨fun a ha => h a (Or.inl ha),fun a ha => h a (Or.inr ha)⟩
  · rintro ⟨hx,hy⟩ a (ha | ha)
    · exact hx a ha
    · exact hy a ha

theorem disjunction_append {d : Nat} (xs ys : List (List (Atom d))) (z : Fin d → Nat) :
    Disjunction (xs++ys) z ↔ Disjunction xs z ∨ Disjunction ys z := by
  simp only [Disjunction,List.mem_append]
  constructor
  · rintro ⟨cs,(hx | hy),h⟩
    · exact Or.inl ⟨cs,hx,h⟩
    · exact Or.inr ⟨cs,hy,h⟩
  · rintro (⟨cs,hc,h⟩ | ⟨cs,hc,h⟩)
    · exact ⟨cs,Or.inl hc,h⟩
    · exact ⟨cs,Or.inr hc,h⟩

theorem disjunction_cross {d : Nat} (xs ys : List (List (Atom d))) (z : Fin d → Nat) :
    Disjunction (cross xs ys) z ↔ Disjunction xs z ∧ Disjunction ys z := by
  constructor
  · rintro ⟨cs,hcs,h⟩
    obtain ⟨x,hx,hh⟩ := List.mem_flatMap.mp hcs
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hh
    obtain ⟨hxx,hyy⟩ := (conjunction_append x y z).mp h
    exact ⟨⟨x,hx,hxx⟩,⟨y,hy,hyy⟩⟩
  · rintro ⟨⟨x,hx,hxx⟩,⟨y,hy,hyy⟩⟩
    exact ⟨x++y,List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩,
      (conjunction_append x y z).mpr ⟨hxx,hyy⟩⟩

def Formula.dnf {d : Nat} : Formula d → Bool → List (List (Atom d))
  | .truth,p => if p then [[]] else []
  | .falsity,p => if p then [] else [[]]
  | .atom a,p => [[if p then a else a.negative]]
  | .conj f g,p => if p then cross (f.dnf p) (g.dnf p) else f.dnf p++g.dnf p
  | .disj f g,p => if p then f.dnf p++g.dnf p else cross (f.dnf p) (g.dnf p)
  | .neg f,p => f.dnf (!p)

theorem dnf_exact {d : Nat} (f : Formula d) (p : Bool) (z : Fin d → Nat) :
    Disjunction (f.dnf p) z ↔ if p then f.Holds z else ¬f.Holds z := by
  classical
  induction f generalizing p with
  | truth => cases p <;> simp [Formula.dnf,Disjunction,Conjunction,Formula.Holds]
  | falsity => cases p <;> simp [Formula.dnf,Disjunction,Conjunction,Formula.Holds]
  | atom a => cases p <;>
      simp [Formula.dnf,Disjunction,Conjunction,Formula.Holds,Atom.negative_iff]
  | conj f g ihf ihg =>
    cases p with
    | false =>
      simp only [Formula.dnf,Bool.false_eq_true,if_false,disjunction_append,ihf,ihg,Formula.Holds]
      by_cases hf : f.Holds z <;> by_cases hg : g.Holds z <;> simp [hf,hg]
    | true =>
      simp only [Formula.dnf,if_true,disjunction_cross,ihf,ihg,Formula.Holds]
  | disj f g ihf ihg =>
    cases p with
    | false =>
      simp only [Formula.dnf,Bool.false_eq_true,if_false,disjunction_cross,ihf,ihg,Formula.Holds]
      by_cases hf : f.Holds z <;> by_cases hg : g.Holds z <;> simp [hf,hg]
    | true =>
      simp only [Formula.dnf,if_true,disjunction_append,ihf,ihg,Formula.Holds]
  | neg f ih =>
    cases p <;> simp [Formula.dnf,ih,Formula.Holds]

def conjunctionMatrix {d : Nat} (xs : List (Atom d)) : Fin xs.length → Fin d → Int :=
  fun i => xs[i].row

def conjunctionRhs {d : Nat} (xs : List (Atom d)) : Fin xs.length → Int :=
  fun i => xs[i].rhs

theorem conjunction_matrix_iff {d : Nat} (xs : List (Atom d)) (z : Fin d → Nat) :
    Inequalities (conjunctionMatrix xs) (conjunctionRhs xs) z ↔ Conjunction xs z := by
  constructor
  · intro h a ha
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem ha
    have hh:=h ⟨i,hi⟩
    change xs[i].Holds z at hh
    simpa only [he] using hh
  · intro h i
    exact h xs[i] (List.getElem_mem i.isLt)

def solveConjunction {d : Nat} (xs : List (Atom d)) : Bool :=
  solveInequalities (conjunctionMatrix xs) (conjunctionRhs xs)

theorem solveConjunction_spec {d : Nat} (xs : List (Atom d)) :
    solveConjunction xs=true ↔ ∃ z : Fin d → Nat, Conjunction xs z := by
  simp only [solveConjunction,solveInequalities_spec,conjunction_matrix_iff]

def solveFormula {d : Nat} (f : Formula d) : Bool := (f.dnf true).any solveConjunction

theorem solveFormula_spec {d : Nat} (f : Formula d) :
    solveFormula f=true ↔ ∃ z : Fin d → Nat, f.Holds z := by
  simp only [solveFormula,List.any_eq_true,solveConjunction_spec]
  constructor
  · rintro ⟨xs,hxs,z,hz⟩
    refine ⟨z,?_⟩
    exact (dnf_exact f true z).mp ⟨xs,hxs,hz⟩
  · rintro ⟨z,hz⟩
    obtain ⟨xs,hxs,h⟩ := (dnf_exact f true z).mpr hz
    exact ⟨xs,hxs,z,h⟩

end PaperFiniteArithmetic
