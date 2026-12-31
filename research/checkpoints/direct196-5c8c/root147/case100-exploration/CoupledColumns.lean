import P196.DigitCarry.TerminalNineGrowingCylinders

/-! SOURCE_ONLY_UNCOMPILED research model for the retained135915 sixth and
seventh column calculations. Definitions are executable Lean counterparts
of the saved JavaScript exploration. They do not assert actual occurrence.
The sixth equations are the literal necessary relations in source15a6b5f3.
The seventh extension and filtered ancestry still require actual-history
bridges and their own-clock guards before use in a P196 theorem. -/
namespace Research135915CoupledColumns
open DecimalTerminalNineGrowingCylinders

structure Sixth where
  a u k x wc zc yc : Nat
deriving DecidableEq, Repr

def Sixth.z (r : Sixth) : Nat := r.x%10+1+2*r.u+r.k
def Sixth.y (r : Sixth) : Nat := (r.z+1)%10+(r.z+r.zc)%10
def Sixth.d (r : Sixth) : Nat := r.y%10+(r.y+r.yc)%10

def Sixth.ok (r : Sixth) : Bool :=
  decide (r.a<2 ∧ r.u<2 ∧ r.k<2 ∧ r.x≤18 ∧
    r.wc<2 ∧ r.zc<2 ∧ r.yc<2 ∧ r.z≤18 ∧ r.y≤18 ∧ r.d≤18 ∧
    (r.x+r.wc)/10=r.k ∧ (r.z+r.zc)/10=r.u ∧
    (r.y+r.yc)/10=1-r.u)

def Sixth.head (r : Sixth) : List Nat :=
  [12,3+9*r.a,13,9,1+2*r.u,r.x]

def sixthFibers : List Sixth :=
  (List.range 2).flatMap fun a =>
  (List.range 2).flatMap fun u =>
  (List.range 2).flatMap fun k =>
  (List.range 19).flatMap fun x =>
  (List.range 2).flatMap fun wc =>
  (List.range 2).flatMap fun zc =>
  (List.range 2).flatMap fun yc =>
    let r : Sixth := ⟨a,u,k,x,wc,zc,yc⟩
    if r.ok then [r] else []

structure Seventh where
  sixth : Sixth
  x6 w7 z7 y7 : Nat
deriving DecidableEq, Repr

def Seventh.lowW6 (r : Seventh) : Nat := r.sixth.x/10
def Seventh.lowZ6 (r : Seventh) : Nat := (r.sixth.z+1)/10
def Seventh.lowY6 (r : Seventh) : Nat := r.sixth.y/10
def Seventh.z6 (r : Seventh) : Nat :=
  (r.x6+r.lowW6)%10+(r.sixth.x+r.sixth.wc)%10
def Seventh.y6 (r : Seventh) : Nat :=
  (r.z6+r.lowZ6)%10+(r.z6+r.z7)%10
def Seventh.d6 (r : Seventh) : Nat :=
  (r.y6+r.lowY6)%10+(r.y6+r.y7)%10

def Seventh.ok (r : Seventh) : Bool :=
  r.sixth.ok &&
  decide (¬(r.sixth.a=0 ∧ r.sixth.u=1) ∧ r.x6≤18 ∧
    r.w7<2 ∧ r.z7<2 ∧ r.y7<2 ∧
    (r.x6+r.w7)/10=r.sixth.wc ∧
    (r.z6+r.z7)/10=r.sixth.zc ∧
    (r.y6+r.y7)/10=r.sixth.yc)

def Seventh.head (r : Seventh) : List Nat := r.sixth.head ++ [r.x6]

def seventhFibers : List Seventh :=
  sixthFibers.flatMap fun s =>
  (List.range 19).flatMap fun x6 =>
  (List.range 2).flatMap fun w7 =>
  (List.range 2).flatMap fun z7 =>
  (List.range 2).flatMap fun y7 =>
    let r : Seventh := ⟨s,x6,w7,z7,y7⟩
    if r.ok then [r] else []

/-- Completed layers only. If the next raw layer exceeds cap, retain the
last complete frontier. Filtering needs separate actual-row soundness. -/
def boundedFilteredTrace (cap : Nat) (keep : List Nat → Bool)
    (ps : List (List Nat)) : Nat → List (List (List Nat))
  | 0 => [ps]
  | k+1 =>
    let raw := inverseLayerClosed ps
    if cap<raw.length then [ps]
    else
      let next := raw.filter keep
      if next.isEmpty then [ps,[]]
      else ps :: boundedFilteredTrace cap keep next k

def boundedTrace (cap : Nat) (ps : List (List Nat)) (depth : Nat) :=
  boundedFilteredTrace cap (fun _ => true) ps depth

end Research135915CoupledColumns
