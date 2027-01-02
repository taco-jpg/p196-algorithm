import P196.FoldedCarryTransducer.Definitions

namespace Fusion196.ThreeGrowthHead
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

structure Head where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, Repr

/-- Exact ordinary exterior columns, with the inward high port exposed.
    The four columns must all be ordinary (not the true center). -/
def advance (g : Nat) (s : Head) (h4 : Nat) : Option Head :=
  let h3 := (s.d+h4)/10
  let h2 := (s.c+h3)/10
  let h1 := (s.b+h2)/10
  let h0 := (s.a+h1)/10
  let l1 := s.a/10
  let l2 := (s.b+l1)/10
  let l3 := (s.c+l2)/10
  if h0≠g then none else
  some ⟨s.a%10+(if g=0 then (s.a+h1)%10 else 1),
    (s.b+l1)%10+(if g=0 then (s.b+h2)%10 else (s.a+h1)%10),
    (s.c+l2)%10+(if g=0 then (s.c+h3)%10 else (s.b+h2)%10),
    (s.d+l3)%10+(if g=0 then (s.d+h4)%10 else (s.c+h3)%10)⟩

def nexts (g : Nat) (s : Head) : List Head :=
  [advance g s 0, advance g s 1].filterMap id

def retain (g a b c : Nat) (S : List Head) : List Head :=
  (S.flatMap (nexts g)).filter (fun s => s.a==a && s.b==b && s.c==c)

def starts : List Head := (List.range 19).map (fun d => ⟨7,9,7,d⟩)
def row1 := retain 0 14 18 14 starts
def row2 := retain 1 5 14 14 row1
def row3 := retain 0 11 9 9 row2
def row4 := retain 1 2 1 9 row3
def row5 := retain 0 4 2 18 row4
def row6 := retain 0 8 5 17 row5
def row7 := retain 0 16 11 14 row6

/-- The unique recurrent three-column waveform of the selected head
    sequence cannot physically extend by even one ordinary column;
    the fourth-column inward port may change at every clock. This is
    only the specified calendar/prefix diagnostic. -/
theorem no_fourth : row7=[] := by decide +kernel

theorem exact_counts :
    [starts.length,row1.length,row2.length,row3.length,row4.length,
      row5.length,row6.length,row7.length]=[19,19,38,36,5,5,10,0] := by
  decide +kernel

#print axioms no_fourth
#print axioms exact_counts
end Fusion196.ThreeGrowthHead
