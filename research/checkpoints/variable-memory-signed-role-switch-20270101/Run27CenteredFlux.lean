import Std

/-! Exact Run27 centered flux compression: finite physical port tables,
universal stable carry loops, local paired-raw and signed arithmetic.
The affine-index whole-word adapter is in the companion paper/checker. -/
namespace Run27CenteredFlux
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def normalize : Int → List Int → List Int × List Int × Int
  | c, [] => ([],[],c)
  | c, x::xs =>
    let v := x+c
    let b := v/10
    let rest := normalize b xs
    (v%10::rest.1,b::rest.2.1,rest.2.2)

def carryEnd : Int → List Int → Int
  | c, [] => c
  | c, x::xs => carryEnd ((x+c)/10) xs

def repeated (w : List Int) : Nat → List Int
  | 0 => []
  | n+1 => w ++ repeated w n

theorem carryEnd_append (a b : List Int) (c : Int) :
    carryEnd c (a++b) = carryEnd (carryEnd c a) b := by
  induction a generalizing c with
  | nil => rfl
  | cons x xs ih => simp [carryEnd, ih]

theorem carryEnd_repeated (w : List Int) (c : Int) (n : Nat)
    (h : carryEnd c w=c) :
    carryEnd c (repeated w n)=c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repeated,carryEnd_append,h,ih]

theorem pump_ports :
    carryEnd 1 [16,16,16,16]=1 ∧
    carryEnd 0 [2,2,2,2]=0 ∧
    carryEnd 0 [8,8,8,8]=0 ∧
    carryEnd 0 [1,1,1,1]=0 ∧
    carryEnd 0 [7,7,7,7]=0 ∧
    carryEnd 0 [9,9,9,9]=0 ∧
    carryEnd 1 [9,9,9,9]=1 := by decide

theorem quotient_ports :
    normalize 0 [2,2,8,14,12,12,14] = ([2,2,8,4,3,3,5],[0,0,0,1,1,1,1],1) ∧
    normalize 1 [16,16,16,16] = ([7,7,7,7],[1,1,1,1],1) ∧
    normalize 1 [16,16,14,8,2,4,6,4,2,2,4,4,4,17,0,15,14,14,16,16,14,12,14,16,10,4,2] = ([7,7,5,9,2,4,6,4,2,2,4,4,4,7,1,5,5,5,7,7,5,3,5,7,1,5,2],[1,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1,1,1,1,1,1,1,1,1,1,0,0],0) ∧
    normalize 0 [2,2,2,2] = ([2,2,2,2],[0,0,0,0],0) ∧
    normalize 0 [2,4,6,6,4,10,16,16,18,18,16,16,10,4,6,6,4,2] = ([2,4,6,6,4,0,7,7,9,9,7,7,1,5,6,6,4,2],[0,0,0,0,0,1,1,1,1,1,1,1,1,0,0,0,0,0],0) ∧
    normalize 0 [2,2,2,2] = ([2,2,2,2],[0,0,0,0],0) ∧
    normalize 0 [2,4,10,16,14,12,14,16,16,14,14,15,0,17,4,4,4,2,2,4,6,4,2,8,14,16,16] = ([2,4,0,7,5,3,5,7,7,5,5,6,1,7,5,4,4,2,2,4,6,4,2,8,4,7,7],[0,0,1,1,1,1,1,1,1,1,1,1,0,1,0,0,0,0,0,0,0,0,0,0,1,1,1],1) ∧
    normalize 1 [16,16,16,16] = ([7,7,7,7],[1,1,1,1],1) ∧
    normalize 1 [14,12,12,14,8,2,2] = ([5,3,3,5,9,2,2],[1,1,1,1,0,0,0],0) := by decide

theorem physical_product_ports :
    normalize 0 [1,1,4,7,6,6,7] = ([1,1,4,7,6,6,7],[0,0,0,0,0,0,0],0) ∧
    normalize 0 [8,8,8,8] = ([8,8,8,8],[0,0,0,0],0) ∧
    normalize 0 [8,8,7,4,1,2,3,2,1,1,2,2,2,8,0,8,7,7,8,8,7,6,7,8,5,2,1] = ([8,8,7,4,1,2,3,2,1,1,2,2,2,8,0,8,7,7,8,8,7,6,7,8,5,2,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0) ∧
    normalize 0 [1,1,1,1] = ([1,1,1,1],[0,0,0,0],0) ∧
    normalize 0 [1,2,3,3,2,5,8,8,9,9,8,9,6,6,10,9,8,8] = ([1,2,3,3,2,5,8,8,9,9,8,9,6,6,0,0,9,8],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0],0) ∧
    normalize 0 [9,9,9,9] = ([9,9,9,9],[0,0,0,0],0) ∧
    normalize 0 [9,10,12,12,8,8,10,10,9,8,9,9,2,17,2,10,9,8,9,10,10,8,8,12,12,10,9] = ([9,0,3,3,9,8,0,1,0,9,9,9,2,7,3,0,0,9,9,0,1,9,8,2,3,1,0],[0,1,1,1,0,0,1,1,1,0,0,0,0,1,0,1,1,0,0,1,1,0,0,1,1,1,1],1) ∧
    normalize 1 [9,9,9,9] = ([0,0,0,0],[1,1,1,1],1) ∧
    normalize 1 [8,8,9,10,6,6,9,8,9,9,8,8,5,2,3,3,2,1] = ([9,8,9,0,7,6,9,8,9,9,8,8,5,2,3,3,2,1],[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0) ∧
    normalize 0 [1,1,1,1] = ([1,1,1,1],[0,0,0,0],0) ∧
    normalize 0 [1,2,5,8,7,6,7,8,8,7,7,7,0,9,2,2,2,1,1,2,3,2,1,4,7,8,8] = ([1,2,5,8,7,6,7,8,8,7,7,7,0,9,2,2,2,1,1,2,3,2,1,4,7,8,8],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0) ∧
    normalize 0 [8,8,8,8] = ([8,8,8,8],[0,0,0,0],0) ∧
    normalize 0 [7,6,6,7,4,1,1] = ([7,6,6,7,4,1,1],[0,0,0,0,0,0,0],0) := by
  repeat' apply And.intro
  all_goals decide

theorem virtual_product_ports :
    normalize 0 [2,2,8,4,3,3,5] = ([2,2,8,4,3,3,5],[0,0,0,0,0,0,0],0) ∧
    normalize 0 [7,7,7,7] = ([7,7,7,7],[0,0,0,0],0) ∧
    normalize 0 [7,7,5,9,2,4,6,4,2,2,4,4,4,7,1,5,5,5,7,7,5,3,5,7,1,5,2] = ([7,7,5,9,2,4,6,4,2,2,4,4,4,7,1,5,5,5,7,7,5,3,5,7,1,5,2],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0) ∧
    normalize 0 [2,2,2,2] = ([2,2,2,2],[0,0,0,0],0) ∧
    normalize 0 [2,4,6,6,4,0,7,7,9,9,7,9,3,13,10,9,7,7] = ([2,4,6,6,4,0,7,7,9,9,7,9,3,3,1,0,8,7],[0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0],0) ∧
    normalize 0 [9,9,9,9] = ([9,9,9,9],[0,0,0,0],0) ∧
    normalize 0 [9,11,5,16,7,7,11,11,9,7,9,10,5,14,6,9,9,7,9,11,11,7,7,15,5,12,9] = ([9,1,6,6,8,7,1,2,0,8,9,0,6,4,7,9,9,7,9,1,2,8,7,5,6,2,0],[0,1,0,1,0,0,1,1,1,0,0,1,0,1,0,0,0,0,0,1,1,0,0,1,0,1,1],1) ∧
    normalize 1 [9,9,9,9] = ([0,0,0,0],[1,1,1,1],1) ∧
    normalize 1 [7,7,9,11,13,2,9,7,9,9,7,7,1,5,6,6,4,2] = ([8,7,9,1,4,3,9,7,9,9,7,7,1,5,6,6,4,2],[0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],0) ∧
    normalize 0 [2,2,2,2] = ([2,2,2,2],[0,0,0,0],0) ∧
    normalize 0 [2,4,0,7,5,3,5,7,7,5,5,6,1,7,5,4,4,2,2,4,6,4,2,8,4,7,7] = ([2,4,0,7,5,3,5,7,7,5,5,6,1,7,5,4,4,2,2,4,6,4,2,8,4,7,7],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0) ∧
    normalize 0 [7,7,7,7] = ([7,7,7,7],[0,0,0,0],0) ∧
    normalize 0 [5,3,3,5,9,2,2] = ([5,3,3,5,9,2,2],[0,0,0,0,0,0,0],0) := by
  repeat' apply And.intro
  all_goals decide

theorem physical_sum_ports :
    normalize 0 [2,2,8,14,12,12,14] = ([2,2,8,4,3,3,5],[0,0,0,1,1,1,1],1) ∧
    normalize 1 [16,16,16,16] = ([7,7,7,7],[1,1,1,1],1) ∧
    normalize 1 [16,16,14,8,2,4,6,4,2,2,4,4,4,17,0,15,14,14,16,16,14,12,14,16,10,4,2] = ([7,7,5,9,2,4,6,4,2,2,4,4,4,7,1,5,5,5,7,7,5,3,5,7,1,5,2],[1,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1,1,1,1,1,1,1,1,1,1,0,0],0) ∧
    normalize 0 [2,2,2,2] = ([2,2,2,2],[0,0,0,0],0) ∧
    normalize 0 [2,4,6,6,4,10,16,16,18,18,16,18,12,13,0,9,17,17] = ([2,4,6,6,4,0,7,7,9,9,7,9,3,4,1,9,7,8],[0,0,0,0,0,1,1,1,1,1,1,1,1,1,0,0,1,1],1) ∧
    normalize 1 [9,9,9,9] = ([0,0,0,0],[1,1,1,1],1) ∧
    normalize 1 [9,1,6,5,17,17,1,1,9,18,9,9,5,14,5,9,9,18,9,1,1,17,17,5,6,1,9] = ([0,2,6,5,7,8,2,1,9,8,0,0,6,4,6,9,9,8,0,2,1,7,8,6,6,1,9],[1,0,0,0,1,1,0,0,0,1,1,1,0,1,0,0,0,1,1,0,0,1,1,0,0,0,0],0) ∧
    normalize 0 [9,9,9,9] = ([9,9,9,9],[0,0,0,0],0) ∧
    normalize 0 [17,17,9,0,13,12,18,16,18,18,16,16,10,4,6,6,4,2] = ([7,8,0,1,3,3,9,7,9,9,7,7,1,5,6,6,4,2],[1,1,1,0,1,1,1,1,1,1,1,1,1,0,0,0,0,0],0) ∧
    normalize 0 [2,2,2,2] = ([2,2,2,2],[0,0,0,0],0) ∧
    normalize 0 [2,4,10,16,14,12,14,16,16,14,14,15,0,17,4,4,4,2,2,4,6,4,2,8,14,16,16] = ([2,4,0,7,5,3,5,7,7,5,5,6,1,7,5,4,4,2,2,4,6,4,2,8,4,7,7],[0,0,1,1,1,1,1,1,1,1,1,1,0,1,0,0,0,0,0,0,0,0,0,0,1,1,1],1) ∧
    normalize 1 [16,16,16,16] = ([7,7,7,7],[1,1,1,1],1) ∧
    normalize 1 [14,12,12,14,8,2,2] = ([5,3,3,5,9,2,2],[1,1,1,1,0,0,0],0) := by
  repeat' apply And.intro
  all_goals decide

def paired (a b : List Int) : List Int :=
  List.zipWith (·+·) a b.reverse

def diff (a b : List Int) : List Int :=
  List.zipWith (·-·) a b

/-- Folded comparison: every noncentral piece is unchanged, including
both long opposite nine stocks. -/
theorem outer_piece_pairs :
    paired [2,2,8,4,3,3,5] [5,3,3,5,9,2,2] = paired [2,2,8,4,3,3,5] [5,3,3,5,9,2,2] ∧
    paired [7,7,7,7] [7,7,7,7] = paired [7,7,7,7] [7,7,7,7] ∧
    paired [7,7,5,9,2,4,6,4,2,2,4,4,4,7,1,5,5,5,7,7,5,3,5,7,1,5,2] [2,4,0,7,5,3,5,7,7,5,5,6,1,7,5,4,4,2,2,4,6,4,2,8,4,7,7] = paired [7,7,5,9,2,4,6,4,2,2,4,4,4,7,1,5,5,5,7,7,5,3,5,7,1,5,2] [2,4,0,7,5,3,5,7,7,5,5,6,1,7,5,4,4,2,2,4,6,4,2,8,4,7,7] ∧
    paired [2,2,2,2] [2,2,2,2] = paired [2,2,2,2] [2,2,2,2] ∧
    paired [2,4,6,6,4,0,7,7,9,9,7,9,3,4,1,9,7,8] [7,8,0,1,3,3,9,7,9,9,7,7,1,5,6,6,4,2] = paired [2,4,6,6,4,0,7,7,9,9,7,9,3,3,1,0,8,7] [8,7,9,1,4,3,9,7,9,9,7,7,1,5,6,6,4,2] ∧
    paired [0,0,0,0] [9,9,9,9] = paired [9,9,9,9] [0,0,0,0] := by decide

theorem central_piece_difference :
    diff (paired [0,2,6,5,7,8,2,1,9,8,0,0,6,4,6,9,9,8,0,2,1,7,8,6,6,1,9] [0,2,6,5,7,8,2,1,9,8,0,0,6,4,6,9,9,8,0,2,1,7,8,6,6,1,9]) (paired [9,1,6,6,8,7,1,2,0,8,9,0,6,4,7,9,9,7,9,1,2,8,7,5,6,2,0] [9,1,6,6,8,7,1,2,0,8,9,0,6,4,7,9,9,7,9,1,2,8,7,5,6,2,0])
      = [0,0,0,0,0,0,0,0,0,1,-9,0,-1,0,-1,0,-9,1,0,0,0,0,0,0,0,0,0] := by decide

theorem central_patch :
    diff (paired [9,0,0,5,4,7,9,9,7] [9,0,0,5,4,7,9,9,7])
      (paired [8,9,0,6,4,7,9,9,7] [8,9,0,6,4,7,9,9,7])
      = [1,-9,0,-1,0,-1,0,-9,1] ∧
    (799745009 : Int) - 799746098 = -1089 := by decide

/-- Pointwise carry-flux identity, under actual aligned incoming and
outgoing terms. A suitable signed gauge K absorbs all four carry tapes. -/
theorem flux_point (a b kr kl mr ml : Int)
    (h : a=kl-10*kr + mr-10*ml)
    (hk : b=kl+mr-10*(kr+ml)) : a=b := by omega

theorem complement_stock (b br f fr d dr e er : Int)
    (hb : b+br=1) (hf : f+fr=1) (hd : d+dr=2) (he : e+er=1) :
    (2*b+f-d-e)+(2*br+fr-dr-er)=0 := by omega

/-- Actual centered mixed-sign debt in the same-next representative.
S=10^4 T^2, T=10^h, x=10^(h-1), tx=T^2*x.
The expanded two centered coefficients then combine linearly. -/
theorem compressed_debt (Base x tx : Int) :
    Base+891*x+89100000*tx-108900*tx
       = Base+99*(9*x+898900*tx) := by omega

theorem old_minus_center_only_bad :
    (799746098 : Int)-980100=798765998 ∧
    paired [8,9,9,5,6,7,8,9,7] [8,9,9,5,6,7,8,9,7]
       = [15,18,17,12,12,12,17,18,15] := by decide

#print axioms carryEnd_append
#print axioms carryEnd_repeated
#print axioms pump_ports
#print axioms quotient_ports
#print axioms physical_product_ports
#print axioms virtual_product_ports
#print axioms physical_sum_ports
#print axioms outer_piece_pairs
#print axioms central_piece_difference
#print axioms central_patch
#print axioms flux_point
#print axioms complement_stock
#print axioms compressed_debt
#print axioms old_minus_center_only_bad
end Run27CenteredFlux
