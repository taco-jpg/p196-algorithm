import Std

/-! Exact arithmetic and cyclic coordinate map for the physical p20/p4
strict-GF seam into the existing reduced-ray front-speed provider.
Original integer adapter and all-stock argument are in README.md.
No all-time witness or contact/reemission exclusion. -/
namespace Period4ReducedPhysicalAdapter
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem returnedOrientation (h : Int) (_hb : 0≤h ∧ h≤1)
    (hr : 16+h=17) :
    8+h=9 := by omega

/-- The actual returned numeral has high digit9; if J spilled beyond its
padded width, its leading digit could not be9. -/
theorem necessaryGate (B J N : Int)
    (hB : 0<B) (hN : N=100*B-10*J-2)
    (hhead : 90*B≤N) :
    J<B ∧ 0<B := by omega

theorem reducedAffineGate (R B J : Int)
    (hJ : J=B+11*R+2) (hgate : J<10*B) :
    11*R+2<9*B := by omega

theorem removedOuterPair (n : Nat) (hn : 2≤n) :
    (n-2)/2+1=n/2 := by omega

def carryOut : List Nat → Nat → List Nat × Nat
  | [],c => ([],c)
  | q::qs,c =>
    let k := (q+c)/10
    let (rest,b) := carryOut qs k
    (k::rest,b)

def cyclic (q : List Nat) : List Nat :=
    (carryOut q (carryOut q 0).2).1

def pairCode (x y : Nat) : Nat :=
    if x=y then x else if x=0 ∧ y=9 then 10 else if x=9 ∧ y=0 then 11 else 12

/-- red of the complement deficit, with pairs in the reduced provider's
low,high order (code12 would be an invalid pair). -/
def reducedComplement (w : List Nat) : List Nat :=
    let q := w.map (fun x => 18-x)
    let l := cyclic q
    let h := (cyclic q.reverse).reverse
    List.zipWith (fun x c => pairCode (x-9*c.2) (x-9*c.1)) q (List.zip l h)

def WB : List Nat := [0,9,18,9]
def WC : List Nat := [1,1,17,17]
def WE : List Nat := [9,6,9,12]
def WH : List Nat := [5,13,13,5]
def DB : List Nat := [5,4,4,5]
def DC : List Nat := [0,10,9,11]
def DE : List Nat := [1,1,8,8]
def DH : List Nat := [11,6,10,3]

def rot2 (w : List Nat) : List Nat := w.drop 2 ++ w.take 2

theorem phaseConjugacy :
    reducedComplement WB=rot2 DC ∧
    reducedComplement WC=rot2 DE ∧
    reducedComplement WE=rot2 DH ∧
    reducedComplement WH=rot2 DB := by decide

def O0 : List Nat := [13,17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7]
def O1 : List Nat := [4,6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15]
def O2 : List Nat := O0.drop 10 ++ O0.take 10
def O3 : List Nat := O1.drop 10 ++ O1.take 10

def pairs (w : List Nat) : List (Nat × Nat) :=
    List.zip w (w.drop 1 ++ w.take 1)

theorem outerRedCodes :
    reducedComplement O0=[5,1,6,8,5,1,7,4,6,0,8,7,9,2,6,4,6,3,10,2] ∧
    reducedComplement O1=[5,3,6,11,7,4,8,3,1,4,8,2,5,3,9,1,2,0,7,3] ∧
    reducedComplement O2=[8,7,9,2,6,4,6,3,10,2,5,1,6,8,5,1,7,4,6,0] ∧
    reducedComplement O3=[8,2,5,3,9,1,2,0,7,3,5,3,6,11,7,4,8,3,1,4] := by decide

theorem reducedPairDisjoint :
    ((pairs (reducedComplement O0)++pairs (reducedComplement O1)++
      pairs (reducedComplement O2)++pairs (reducedComplement O3)).all
      (fun p => !((pairs DB++pairs DC++pairs DE++pairs DH).contains p)))=true := by decide

theorem tieIsolation :
    [O0,O1,O2,O3,WB,WC,WE,WH].all
      (fun w => !((pairs w).contains (9,9)))=true := by decide

/-- With a fixed two-column reduced center collar, a raw-W inner
reserve of 43 or more gives the required clean reduced interval. -/
theorem reducedGap (M s f : Int)
    (hstock : 43≤M-s) (hfront : f≤s-1) :
    40≤(M-4)-f := by omega

#print axioms returnedOrientation
#print axioms necessaryGate
#print axioms reducedAffineGate
#print axioms removedOuterPair
#print axioms phaseConjugacy
#print axioms outerRedCodes
#print axioms reducedPairDisjoint
#print axioms tieIsolation
#print axioms reducedGap
end Period4ReducedPhysicalAdapter
