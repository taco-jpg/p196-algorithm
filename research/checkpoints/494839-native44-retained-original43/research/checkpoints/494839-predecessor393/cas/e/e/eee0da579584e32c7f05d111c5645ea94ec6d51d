import P196.W20ScalarT240.Spec

namespace W20ScalarT240.Terminal49HighWidthEight
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def physicalNext (width t : Nat) (q : List Nat) : List Nat :=
  if advance t=1 then (rawWindow width t q).drop 1 else (rawWindow width t q).take width

def row50 (width base : Nat) (q : List Nat) : List Nat := physicalNext width (base+49) q
def row51 (width base : Nat) (q : List Nat) : List Nat :=
  physicalNext width (base+50) (row50 width base q)
def row52 (width base : Nat) (q : List Nat) : List Nat :=
  physicalNext width (base+51) (row51 width base q)
def row53 (width base : Nat) (q : List Nat) : List Nat :=
  physicalNext width (base+52) (row52 width base q)

/-- Four original physical edges, including both normalization exits and
the physical scalar output. No omitted carry is relaxed. -/
def pathB (width base : Nat) (q : List Nat) : Bool :=
  edgeB width (base+49) q (row50 width base q) &&
  edgeB width (base+50) (row50 width base q) (row51 width base q) &&
  edgeB width (base+51) (row51 width base q) (row52 width base q) &&
  edgeB width (base+52) (row52 width base q) (row53 width base q) &&
  decide ((row53 width base q).take 4=[12,14,10,11])

theorem width_five : ∀ b : Fin 3, pathB 5 (80*b.val) [10,3,9,13,9]=false := by
  decide +kernel
theorem width_six : ∀ b : Fin 3, ∀ x : Fin 19,
    pathB 6 (80*b.val) [10,3,9,13,9,x.val]=false := by
  decide +kernel
theorem width_seven : ∀ b : Fin 3, ∀ x z : Fin 19,
    pathB 7 (80*b.val) [10,3,9,13,9,x.val,z.val]=false := by
  decide +kernel

#print axioms width_five
#print axioms width_six
#print axioms width_seven
end W20ScalarT240.Terminal49HighWidthEight
