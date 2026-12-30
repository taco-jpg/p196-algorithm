import Std

/-! Closed integer certificate for one row107 local phase12--23 chain.
The lists record every forward/reverse carry and digit explicitly. The
certificate checks Euclidean recurrences and exact list equalities only.
It does not assert an imported P196 trace, ReturningLeftCap, a whole orbit,
or a P196 counterexample. The imported trace bridge is a separate source.
All source words are the single numerical model in the adjacent JSON. -/
namespace P196Row107Arithmetic
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

structure Cert where
  word : List Nat
  low : Nat
  high : Nat
  fd : List Nat
  fc : List Nat
  fo : Nat
  rd : List Nat
  rc : List Nat
  ro : Nat

def scanCheck : List Nat → Nat → List Nat → List Nat → Nat → Bool
  | [], i, [], [], o => i==o
  | x::xs, i, d::ds, c::cs, o =>
    decide (x+i=10*c+d ∧ d≤9 ∧ c≤1) && scanCheck xs c ds cs o
  | _, _, _, _, _ => false

def valid (c : Cert) : Bool :=
  scanCheck c.word c.low c.fd c.fc c.fo &&
    scanCheck c.word.reverse c.high c.rd c.rc c.ro

def alignOut (c : Cert) : List Nat := List.zipWith (·+·) c.fd c.rd.reverse
def scanOut (c : Cert) (pad tail : Nat) : List Nat :=
  List.zipWith (·+·) (c.fd++[tail+c.fo]) (pad::c.rd.reverse)

def q12 : List Nat := [0,7,3,7,15,9,7,1,1,3,6,9,10,8,10,8,6,2]
def q13 : List Nat := [2,7,10,10,13,5,17,8,2,4,9,16,0,9,9,9,14,8]
def q14 : List Nat := [4,15,1,2,7,12,14,17,4,9,9,12,2,9,9,9,8,17]
def b : List Nat := [10,7,3,9,10,8,13,12,14,9,2,5,11,18,18,17,16]
def d : List Nat := [1,15,7,9,0,18,7,6,9,9,5,11,3,18,18,16,14]
def e : List Nat := [4,7,13,16,9,9,16,13,15,18,14,7,5,12,18,16,12,10]
def f : List Nat := [9,15,7,14,0,0,14,8,12,18,9,15,11,5,18,14,6,2]
def s : List Nat := [13,5,13,12,5,0,5,13,11,12,9,6,8,7,14,14,11,8]
def h : List Nat := [7,12,7,5,11,0,11,7,4,5,9,13,16,15,9,10,3,17]
def a : List Nat := [7,10,10,12,7,2,2,9,11,9,15,3,11,13,6,1,4,11]
def j : List Nat := [15,1,2,5,15,4,5,9,3,0,11,8,3,7,13,2,9,3]
def q23 : List Nat := [7,3,7,11,10,9,14,12,3,2,10,11,10,11,6,11,12,8]
def r : List Nat := [9,16,0,9,9,9,14,8]
def w : List Nat := [9,2,5,11,18,18,17,16]
def tc : List Nat := [0,7,3,7,15,9,7,1,1,3,6,9,10,8,10,8,6,2,2,8]
def tb : List Nat := [6,1,2,7,3,5,8,4,9,9,12,2,9,9,9,8,8]
def tr : List Nat := [6,9,10,8,1,8,6,2,2,8]

def q12Cert : Cert :=
  { word := q12
    low := 0
    high := 0
    fd := [0,7,3,7,5,0,8,1,1,3,6,9,0,9,0,9,6,2]
    fc := [0,0,0,0,1,1,0,0,0,0,0,0,1,0,1,0,0,0]
    fo := 0
    rd := [2,6,8,0,9,0,0,7,3,1,1,7,9,5,8,3,7,0]
    rc := [0,0,0,1,0,1,1,0,0,0,0,0,0,1,0,0,0,0]
    ro := 0
  }
def q13Cert : Cert :=
  { word := q13
    low := 0
    high := 0
    fd := [2,7,0,1,4,6,7,9,2,4,9,6,1,9,9,9,4,9]
    fc := [0,0,1,1,1,0,1,0,0,0,0,1,0,0,0,0,1,0]
    fo := 0
    rd := [8,4,0,0,0,1,6,0,5,2,8,7,6,3,1,1,8,2]
    rc := [0,1,1,1,1,0,1,1,0,0,0,1,0,1,1,1,0,0]
    ro := 0
  }
def q14Cert : Cert :=
  { word := q14
    low := 0
    high := 0
    fd := [4,5,2,2,7,2,5,8,5,9,9,2,3,9,9,9,8,7]
    fc := [0,1,0,0,0,1,1,1,0,0,0,1,0,0,0,0,0,1]
    fo := 1
    rd := [7,9,9,9,9,2,2,0,0,5,7,5,3,8,2,1,5,5]
    rc := [1,0,0,0,0,0,1,1,1,0,1,1,1,0,0,0,1,0]
    ro := 0
  }
def bCert : Cert :=
  { word := b
    low := 1
    high := 1
    fd := [1,8,3,9,0,9,3,3,5,0,3,5,1,9,9,8,7]
    fc := [1,0,0,0,1,0,1,1,1,1,0,0,1,1,1,1,1]
    fo := 1
    rd := [7,8,9,9,2,6,2,9,4,3,4,9,0,0,4,7,0]
    rc := [1,1,1,1,1,0,0,0,1,1,1,0,1,1,0,0,1]
    ro := 1
  }
def dCert : Cert :=
  { word := d
    low := 0
    high := 1
    fd := [1,5,8,9,0,8,8,6,9,9,5,1,4,8,9,7,5]
    fc := [0,1,0,0,0,1,0,0,0,0,0,1,0,1,1,1,1]
    fo := 1
    rd := [5,7,9,9,4,1,6,9,9,6,7,8,1,9,7,5,2]
    rc := [1,1,1,1,0,1,0,0,0,0,0,1,0,0,0,1,0]
    ro := 0
  }
def eCert : Cert :=
  { word := e
    low := 1
    high := 1
    fd := [5,7,3,7,0,0,7,4,6,9,5,8,5,2,9,7,3,1]
    fc := [0,0,1,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1]
    fo := 1
    rd := [1,3,7,9,3,6,7,4,9,6,4,7,0,0,7,4,8,4]
    rc := [1,1,1,1,1,0,0,1,1,1,1,1,1,1,1,1,0,0]
    ro := 0
  }
def fCert : Cert :=
  { word := f
    low := 0
    high := 0
    fd := [9,5,8,4,1,0,4,9,2,9,0,6,2,6,8,5,7,2]
    fc := [0,1,0,1,0,0,1,0,1,1,1,1,1,0,1,1,0,0]
    fo := 0
    rd := [2,6,4,9,6,1,6,0,9,3,9,4,1,0,4,8,5,0]
    rc := [0,0,1,1,0,1,1,1,1,1,0,1,0,0,1,0,1,1]
    ro := 1
  }
def sCert : Cert :=
  { word := s
    low := 1
    high := 0
    fd := [4,6,3,3,6,0,5,3,2,3,0,7,8,7,4,5,2,9]
    fc := [1,0,1,1,0,0,0,1,1,1,1,0,0,0,1,1,1,0]
    fo := 0
    rd := [8,1,5,5,8,8,6,9,2,2,4,6,0,5,2,4,6,3]
    rc := [0,1,1,1,0,0,0,0,1,1,1,0,0,0,1,1,0,1]
    ro := 1
  }
def hCert : Cert :=
  { word := h
    low := 0
    high := 0
    fd := [7,2,8,5,1,1,1,8,4,5,9,3,7,6,0,1,4,7]
    fc := [0,1,0,0,1,0,1,0,0,0,0,1,1,1,1,1,0,1]
    fo := 1
    rd := [7,4,0,0,6,7,4,0,6,4,7,1,1,1,6,7,2,8]
    rc := [1,0,1,1,1,1,1,1,0,0,0,1,0,1,0,0,1,0]
    ro := 0
  }
def aCert : Cert :=
  { word := a
    low := 0
    high := 1
    fd := [7,0,1,3,8,2,2,9,1,0,6,4,1,4,7,1,4,1]
    fc := [0,1,1,1,0,0,0,0,1,1,1,0,1,1,0,0,0,1]
    fo := 1
    rd := [2,5,1,6,3,2,4,5,0,2,0,3,2,7,2,1,1,8]
    rc := [1,0,0,0,1,1,0,1,1,1,1,0,0,0,1,1,1,0]
    ro := 0
  }
def jCert : Cert :=
  { word := j
    low := 0
    high := 1
    fd := [5,2,2,5,5,5,5,9,3,0,1,9,3,7,3,3,9,3]
    fc := [1,0,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0]
    fo := 0
    rd := [4,9,2,3,8,3,8,1,1,3,9,5,4,5,6,2,1,5]
    rc := [0,0,0,1,0,0,0,1,0,0,0,0,0,1,0,0,0,1]
    ro := 1
  }
def tcCert : Cert :=
  { word := tc
    low := 0
    high := 0
    fd := [0,7,3,7,5,0,8,1,1,3,6,9,0,9,0,9,6,2,2,8]
    fc := [0,0,0,0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0,0]
    fo := 0
    rd := [8,2,2,6,8,0,9,0,0,7,3,1,1,7,9,5,8,3,7,0]
    rc := [0,0,0,0,0,1,0,1,1,0,0,0,0,0,0,1,0,0,0,0]
    ro := 0
  }
def tbCert : Cert :=
  { word := tb
    low := 0
    high := 0
    fd := [6,1,2,7,3,5,8,4,9,9,2,3,9,9,9,8,8]
    fc := [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0]
    fo := 0
    rd := [8,8,9,9,9,2,2,0,0,5,8,5,3,7,2,1,6]
    rc := [0,0,0,0,0,0,1,1,1,0,0,0,0,0,0,0,0]
    ro := 0
  }
def trCert : Cert :=
  { word := tr
    low := 0
    high := 0
    fd := [6,9,0,9,1,8,6,2,2,8]
    fc := [0,0,1,0,0,0,0,0,0,0]
    fo := 0
    rd := [8,2,2,6,8,1,8,0,0,7]
    rc := [0,0,0,0,0,0,0,1,1,0]
    ro := 0
  }

def certificates : List Cert := [q12Cert,q13Cert,q14Cert,bCert,dCert,eCert,fCert,sCert,hCert,aCert,jCert,tcCert,tbCert,trCert]

theorem row107_arithmetic_recurrences : certificates.all valid=true := by
  decide +kernel

theorem row107_arithmetic_bounds :
    (certificates.all fun c => c.word.all (fun x => decide (x≤18)))=true := by
  decide +kernel

theorem row107_arithmetic_complete_maps :
    scanOut q12Cert (2+q12Cert.ro) 2=q13++[4] ∧
    alignOut q13Cert=q14 ∧
    scanOut q14Cert (7+q14Cert.ro) 8=(11::b)++[16] ∧
    alignOut bCert=d ∧ scanOut dCert (3+dCert.ro) 4=e ∧
    alignOut eCert=f ∧ scanOut fCert (3+fCert.ro) 2=s++[4] ∧
    alignOut sCert=h ∧ scanOut hCert hCert.ro 8=a++[16] ∧
    alignOut aCert=j ∧ scanOut jCert (4+jCert.ro) 4=10::q23 := by
  decide +kernel

theorem row107_arithmetic_terminal_witnesses :
    tc=q12++[2,8] ∧ tcCert.low=0 ∧ 2+tcCert.low=2+tcCert.ro ∧
    scanOut tcCert 2 8=q13++[4,10,16] ∧
    tbCert.low=0 ∧ 4+tbCert.low=4+tbCert.ro ∧
    scanOut tbCert 4 8=b++[16] ∧
    trCert.low=0 ∧ 3+trCert.low=3+trCert.ro ∧
    scanOut trCert 3 8=r++[4,10,16] := by
  decide +kernel

theorem row107_arithmetic_endpoints :
    q13Cert.fo=0 ∧ q13Cert.ro=0 ∧ bCert.fo=1 ∧ bCert.ro=1 ∧
    b.getLastD 0=16 ∧ bCert.fc.dropLast.getLastD 1=1 ∧
    eCert.fo=1 ∧ eCert.ro=0 ∧ e.getLastD 0=10 ∧
    eCert.fc.dropLast.getLastD 1=1 ∧ sCert.fo=0 ∧ sCert.ro=1 ∧
    s.getLastD 0=8 ∧ sCert.fc.dropLast.getLastD 1=1 ∧
    aCert.fo=1 ∧ aCert.ro=0 ∧ s.headD 0=13 ∧
    a.headD 0=7 ∧ b.take 9=[10,7,3,9,10,8,13,12,14] ∧
    q13.take 10=[2,7,10,10,13,5,17,8,2,4] ∧
    q13.drop 10=r ∧ b.drop 9=w := by
  decide +kernel

#print axioms row107_arithmetic_recurrences
#print axioms row107_arithmetic_bounds
#print axioms row107_arithmetic_complete_maps
#print axioms row107_arithmetic_terminal_witnesses
#print axioms row107_arithmetic_endpoints
end P196Row107Arithmetic
