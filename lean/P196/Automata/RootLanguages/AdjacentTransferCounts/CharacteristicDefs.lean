import P196.Automata.RootLanguages.AdjacentTransferCounts.Edges

/-! Exact characteristic polynomials via the defining Laplace determinant.
Polynomial coefficient lists are ordered from constant term upward. -/
namespace P196.PaperAdjacentTransferCounts

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

abbrev Polynomial := List Int

def polyAdd : Polynomial → Polynomial → Polynomial
  | [],q => q
  | a::as,q => match q with
    | [] => a::as
    | b::bs => (a+b)::polyAdd as bs

def polyScale (a : Int) (p : Polynomial) : Polynomial := p.map (fun b => a*b)

def polyMul : Polynomial → Polynomial → Polynomial
  | [],_ => []
  | a::as,q => match q with
    | [] => []
    | _::_ => polyAdd (polyScale a q) (0::polyMul as q)

theorem polyMul_nil_left (p : Polynomial) : polyMul [] p=[] := rfl
theorem polyScale_nil (a : Int) : polyScale a []=[] := rfl
theorem polyAdd_nil_left (p : Polynomial) : polyAdd [] p=p := rfl
theorem polyAdd_nil_right (p : Polynomial) : polyAdd p []=p := by cases p <;> rfl

def polyDet {V : Type} (A : V → V → Polynomial) : List V → List V → Polynomial
  | [],_ => [1]
  | s::ss,ts => (ts.zipIdx).foldr (fun tj acc =>
      polyAdd (polyScale (if tj.2%2=0 then 1 else -1)
        (polyMul (A s tj.1) (polyDet A ss (ts.eraseIdx tj.2)))) acc) []

def characteristicEntry {V : Type} [DecidableEq V] (A : V → V → Nat) (s t : V) : Polynomial :=
  if s=t then [-(A s t : Int),1] else if A s t=0 then [] else [-(A s t : Int)]

/-- The determinant of xI-A, with rows and columns in the given common order. -/
def characteristic {V : Type} [DecidableEq V] (vs : List V) (A : V → V → Nat) : Polynomial :=
  polyDet (characteristicEntry A) vs vs

end P196.PaperAdjacentTransferCounts

