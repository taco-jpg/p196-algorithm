import Std

/-! Global deterministic drift uniqueness and phase arithmetic for the
p20/p4 strict-GF moving seam. Physical applicability is in README.md.
No seam-return existence is asserted. -/
namespace StrictGFSeamDrift
set_option autoImplicit false

abbrev Word := Int → Nat

def shift (d : Int) (w : Word) : Word := fun i => w (i-d)

theorem shift_add (a b : Int) (w : Word) :
    shift a (shift b w)=shift (a+b) w := by
  funext i
  unfold shift
  congr 1
  omega

theorem shift_injective (w : Word)
    (haper : ∀ d, shift d w=w → d=0)
    (a b : Int) (heq : shift a w=shift b w) : a=b := by
  have hh : shift (a-b) w=w := by
    funext i
    have hi := congrFun heq (i+b)
    unfold shift at hi ⊢
    rw [show i+b-a=i-(a-b) by omega, show i+b-b=i by omega] at hi
    exact hi
  have h := haper (a-b) hh
  omega

def iterate (F : Word → Word) : Nat → Word → Word
  | 0,w => w
  | n+1,w => F (iterate F n w)

theorem iterate_add (F : Word → Word) (a b : Nat) (w : Word) :
    iterate F (a+b) w=iterate F a (iterate F b w) := by
  induction a with
  | zero => simp [iterate]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [iterate, ih]

theorem iterate_shift (F : Word → Word)
    (hcomm : ∀ d w, F (shift d w)=shift d (F w))
    (n : Nat) (d : Int) (w : Word) :
    iterate F n (shift d w)=shift d (iterate F n w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterate, ih, hcomm]

theorem repeatReturn (F : Word → Word) (w : Word)
    (hcomm : ∀ d w, F (shift d w)=shift d (F w))
    (T : Nat) (d : Int) (hr : iterate F T w=shift d w)
    (r : Nat) :
    iterate F (T*r) w=shift (d*(r:Int)) w := by
  induction r with
  | zero => funext i; simp [iterate,shift]
  | succ r ih =>
    rw [Nat.mul_succ, Nat.add_comm (T*r) T, iterate_add, ih,
      iterate_shift F hcomm, hr, shift_add]
    have hd : d*(r:Int)+d=d*((r+1:Nat):Int) := by
      simp [Int.ofNat_succ, Int.mul_add]
    rw [hd]

theorem commonDrift (F : Word → Word) (w : Word)
    (hcomm : ∀ d w, F (shift d w)=shift d (F w))
    (haper : ∀ d, shift d w=w → d=0)
    (T U : Nat) (a b : Int)
    (ha : iterate F T w=shift a w)
    (hb : iterate F U w=shift b w) :
    a*(U:Int)=b*(T:Int) := by
  have h1 := repeatReturn F w hcomm T a ha U
  have h2 := repeatReturn F w hcomm U b hb T
  rw [Nat.mul_comm T U] at h1
  exact shift_injective w haper _ _ (h1.symm.trans h2)

/-- Relative periodicity is inherited by every reachable exact word,
even if its representation uses a different cut shift. -/
theorem inheritedReturn (F : Word → Word) (w v : Word)
    (hcomm : ∀ d w, F (shift d w)=shift d (F w))
    (T r : Nat) (d p : Int)
    (hr : iterate F T w=shift d w)
    (hp : iterate F r w=shift p v) :
    iterate F T v=shift d v := by
  have hEq : iterate F T (iterate F r w)=iterate F r (iterate F T w) := by
    rw [← iterate_add F T r w, ← iterate_add F r T w, Nat.add_comm]
  rw [hp, hr, iterate_shift F hcomm, iterate_shift F hcomm, hp] at hEq
  funext i
  have hi := congrFun hEq (i+p)
  unfold shift at hi ⊢
  rw [show i+p-p=i by omega, show i+p-d-p=i-d by omega] at hi
  exact hi

theorem reachableDrift (F : Word → Word) (w v : Word)
    (hcomm : ∀ d w, F (shift d w)=shift d (F w))
    (haper : ∀ d, shift d v=v → d=0)
    (T U r : Nat) (a b p : Int)
    (ha : iterate F T w=shift a w)
    (hp : iterate F r w=shift p v)
    (hb : iterate F U v=shift b v) :
    a*(U:Int)=b*(T:Int) :=
  commonDrift F v hcomm haper T U a b
    (inheritedReturn F w v hcomm T r a p ha hp) hb

/-- Subtract the connector roundtrip from a common-root return. -/
theorem connectorSlope (a b c T U V : Int)
    (h0 : a*V=c*T)
    (h1 : a*(V+U)=(c+b)*T) :
    a*U=b*T := by
  rw [Int.mul_add, Int.add_mul] at h1
  omega

theorem boundedSlope (d c : Int) (hc : 0≤c)
    (h : ∀ n : Int, 0≤n → n*d≤c+1) : d≤0 := by
  by_cases hd0 : d≤0
  · exact hd0
  · have hd : 1≤d := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hd (by omega : 0≤c+2)
    have ht := h (c+2) (by omega)
    simp only [Int.mul_one] at hm
    omega

theorem velocityBounds (d T c : Int) (hc : 0≤c)
    (hR : ∀ n : Int, 0≤n → n*(d-4*T)≤c+1)
    (hL : ∀ n : Int, 0≤n → n*(-d-3*T)≤c+1) :
    -3*T≤d ∧ d≤4*T := by
  have r := boundedSlope (d-4*T) c hc hR
  have l := boundedSlope (-d-3*T) c hc hL
  omega

theorem fourEpochStationarity (d a : Int)
    (h : d=20*a) (hl : -12≤d) (hr : d≤16) :
    d=0 := by omega

theorem centerTransport (b r s e dc : Int) :
    (b+s+dc)+(r+e-s-dc) = b+r+e := by omega

theorem stockTokens (a b m : Int)
    (h : 20*a+4*b=4*m) :
    b=m-5*a := by omega

theorem minimumMoving (a b m : Int)
    (ha : 1≤a) (hb : 0≤b) (h : 20*a+4*b=4*m) :
    5≤m := by omega

theorem minimumChargedMoving (m : Int)
    (hm : 5≤m) (hd : m%3=0) : 6≤m := by omega

theorem chargeOrder (s r : Int)
    (hs : s%3≠0) (hr : 0≤r ∧ r≤2)
    (h : (if r=0 then s else if r=1 then 4*s else 7*s)%9=s%9) :
    r=0 := by
  split at h
  · omega
  · split at h <;> omega

def O0 : List Nat := [13,17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7]
def O1 : List Nat := [4,6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15]
def R0 : List Nat := [11,12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17]
def R1 : List Nat := [10,10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8]
def I0 : List Nat := [0,9,18,9]
def I1 : List Nat := [1,1,17,17]
def I2 : List Nat := [9,6,9,12]
def I3 : List Nat := [5,13,13,5]
def J0 : List Nat := [10,10,8,8]
def J1 : List Nat := [9,2,9,16]
def J2 : List Nat := [2,16,16,2]
def J3 : List Nat := [10,9,8,9]

def pairs (w : List Nat) : List (Nat × Nat) :=
    List.zip w (w.drop 1 ++ w.take 1)

def noNinePair (w : List Nat) : Bool :=
    !((pairs w).contains (9,9))

theorem tieRunBound :
    [O0,O1,R0,R1,I0,I1,I2,I3,J0,J1,J2,J3].all noNinePair=true := by decide

theorem pairAlphabetsDisjoint :
    ((pairs O0++pairs O1).all
      (fun p => !((pairs I0++pairs I1++pairs I2++pairs I3).contains p)))=true := by decide

def alternating : List Nat → Int
  | [] => 0
  | a::as => (a:Int)-alternating as

theorem stockCharges :
    O0.sum=180 ∧ O1.sum=180 ∧ alternating O0= -44 ∧ alternating O1= -44 ∧
    [I0,I1,I2,I3].all (fun p => p.sum==36 && alternating p==0)=true := by decide

#print axioms shift_add
#print axioms shift_injective
#print axioms iterate_add
#print axioms iterate_shift
#print axioms repeatReturn
#print axioms commonDrift
#print axioms inheritedReturn
#print axioms reachableDrift
#print axioms connectorSlope
#print axioms boundedSlope
#print axioms velocityBounds
#print axioms fourEpochStationarity
#print axioms centerTransport
#print axioms stockTokens
#print axioms minimumMoving
#print axioms minimumChargedMoving
#print axioms chargeOrder
#print axioms tieRunBound
#print axioms pairAlphabetsDisjoint
#print axioms stockCharges
end StrictGFSeamDrift
