import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSixthAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoSevenIncoming
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem tail_seven (a c e f : Nat)
    (ha : a≤1) (hc : c≤1) (he : e≤1)
    (selected : Terminal56SixSixteenSixteenTwoSixth.TailPorts a c e f 7) :
    a=0 ∧ c=0 ∧ e=0 := by
  rcases selected with ⟨czero,⟨azero,value⟩ | ⟨aone,ezero,fone,value⟩⟩
  · exact ⟨azero,czero,by omega⟩
  · omega

theorem tail_seven_rows (b d : Nat) (hb : b≤1) (hd : d≤1)
    (t l m n s : Nat)
    (it : t=10%10+(10+0)%10)
    (il : l=t%10+5+(t+b)/10)
    (im : m=(l+1)%10+(l+0)%10)
    (inext : n=m%10+5+(m+d)/10)
    (is : s=(n+1)%10+(n+0)%10) :
    t=0 ∧ l=5 ∧ m=11 ∧ n=7 ∧ s=15 := by
  have tzero : t=0 := by simpa only [(show 10%10=0 from rfl)] using it
  have qb : b/10=0 := by omega
  have lfive : l=5 := by
    simpa only [tzero,Nat.zero_mod,Nat.zero_add,qb,Nat.add_zero] using il
  have meleven : m=11 := by simpa only [lfive] using im
  have qd : (11+d)/10=1 := by omega
  have nseven : n=7 := by simpa only [meleven,qd] using inext
  have sfifteen : s=15 := by simpa only [nseven] using is
  exact ⟨tzero,lfive,meleven,nseven,sfifteen⟩

def ninth54 (y a : Nat) : Nat := (y+1)%10+(y+a)%10
def ninth55 (t b : Nat) : Nat := t%10+((t+b)/10)%10
def ninth56 (p c : Nat) : Nat := (p+1)%10+(p+c)%10
def eighth57 (s d : Nat) : Nat := s%10+((s+d)/10)%10
def eighth58 (k e : Nat) : Nat := k%10+(k+e)%10
def eighth59 (l f : Nat) : Nat := (l+1)%10+(11+(l+f)/10)%10
def eighth60 (m g : Nat) : Nat := m%10+(m+g)%10
def seventh61 (n h : Nat) : Nat := (n+1)%10+(15+(n+h)/10)%10
def seventh62 (x i : Nat) : Nat := x%10+(x+i)%10
def seventh63 (u j : Nat) : Nat := (u+1)%10+(15+(u+j)/10)%10

theorem ninth54_image (y a : Nat) :
    ((step 53 [12,10,5,6,7,6,4,10,y] a).take 9).getD 8 0=ninth54 y a := by
  rfl
theorem ninth55_image (t b : Nat) :
    ((step 54 [5,1,11,12,14,12,9,0,t] b).take 9).getD 8 0=ninth55 t b := by
  change t%10+(0+(t+b)/10)%10=t%10+((t+b)/10)%10
  rw [Nat.zero_add]
theorem ninth56_image (p c : Nat) :
    ((step 55 [7,6,3,5,8,8,2,10,p] c).take 9).getD 8 0=ninth56 p c := by
  rfl
theorem eighth57_image (s d : Nat) :
    ((step 56 [14,12,6,10,16,16,5,0,s] d).take 8).getD 7 0=eighth57 s d := by
  change s%10+(0+(s+d)/10)%10=s%10+((s+d)/10)%10
  rw [Nat.zero_add]
theorem eighth58_image (k e : Nat) :
    ((step 57 [8,9,7,8,14,12,5,k] e).take 8).getD 7 0=eighth58 k e := by
  rfl
theorem eighth59_image (l f : Nat) :
    ((step 58 [16,18,14,17,9,5,11,l] f).take 8).getD 7 0=eighth59 l f := by
  rfl
theorem eighth60_image (m g : Nat) :
    ((step 59 [15,16,14,13,7,15,7,m] g).take 8).getD 7 0=eighth60 m g := by
  rfl
theorem seventh61_image (n h : Nat) :
    ((step 60 [11,14,10,7,16,10,15,n] h).take 7).getD 6 0=seventh61 n h := by
  rfl
theorem seventh62_image (x i : Nat) :
    ((step 61 [7,6,8,14,8,7,x] i).take 7).getD 6 0=seventh62 x i := by
  rfl
theorem seventh63_image (u j : Nat) :
    ((step 62 [15,12,17,8,17,15,u] j).take 7).getD 6 0=seventh63 u j := by
  rfl

theorem nine_ports (a b c : Nat) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (source : (9+a)/10=0)
    (target : (ninth55 (ninth54 9 a) b+c)/10=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ ninth54 9 a=9 ∧ ninth55 (ninth54 9 a) b=9 := by
  have azero : a=0 := by omega
  have first : ninth54 9 a=9 := by rw [azero]; rfl
  have qb : (9+b)/10=b := by omega
  have rb : b%10=b := Nat.mod_eq_of_lt (by omega)
  have second : ninth55 (ninth54 9 a) b=9+b := by
    rw [first,ninth55,qb,rb]
  rw [second] at target
  have bzero : b=0 := by omega
  have czero : c=0 := by omega
  exact ⟨azero,bzero,czero,first,by simpa only [bzero,Nat.add_zero] using second⟩

def EightGate (a b c d e f g h : Fin 2) : Prop :=
  let t := ninth54 8 a.val
  let p := ninth55 t b.val
  let s := ninth56 p c.val
  let k := eighth57 s d.val
  let l := eighth58 k e.val
  let m := eighth59 l f.val
  let n := eighth60 m g.val
  (p+c.val)/10=0 → (k+e.val)/10=0 → (m+g.val)/10=0 →
    a.val=0 ∧ c.val=0 ∧ e.val=0 ∧ g.val=0 ∧ seventh61 n h.val=15

set_option synthInstance.maxSize 16384 in
private theorem eight_checked : ∀ (a b c d e f g h : Fin 2),
    EightGate a b c d e f g h := by
  unfold EightGate
  decide +kernel

theorem eight_ports (a b c d e f g h : Fin 2)
    (t p s k l m n x : Nat)
    (it : t=ninth54 8 a.val) (ip : p=ninth55 t b.val)
    (is : s=ninth56 p c.val) (ik : k=eighth57 s d.val)
    (il : l=eighth58 k e.val) (im : m=eighth59 l f.val)
    (inext : n=eighth60 m g.val) (ix : x=seventh61 n h.val)
    (cut55 : (p+c.val)/10=0) (cut57 : (k+e.val)/10=0)
    (cut59 : (m+g.val)/10=0) :
    a.val=0 ∧ c.val=0 ∧ e.val=0 ∧ g.val=0 ∧ x=15 := by
  subst t p s k l m n x
  exact eight_checked a b c d e f g h cut55 cut57 cut59

theorem fifteen_later (i j : Fin 2) :
    seventh63 (seventh62 15 i.val) j.val=7+i.val := by
  have checked : ∀ (i j : Fin 2),
      seventh63 (seventh62 15 i.val) j.val=7+i.val := by
    decide +kernel
  exact checked i j

def SevenRows (b c d e f g h : Fin 2) : Prop :=
  let t := ninth54 7 1
  let p := ninth55 t b.val
  let s := ninth56 p c.val
  let k := eighth57 s d.val
  let l := eighth58 k e.val
  let m := eighth59 l f.val
  let n := eighth60 m g.val
  t=16 ∧ p=7 ∧ s=15+c.val ∧ k=6+c.val ∧
    l=12+2*c.val+e.val ∧ m=5+2*c.val+e.val ∧
    n=10+4*c.val+2*e.val+g.val ∧
    seventh61 n h.val=7+4*c.val+2*e.val+g.val

set_option synthInstance.maxSize 16384 in
private theorem seven_rows_checked : ∀ (b c d e f g h : Fin 2),
    SevenRows b c d e f g h := by
  unfold SevenRows
  decide +kernel

theorem seven_rows (b c d e f g h : Fin 2)
    (t p s k l m n x : Nat)
    (it : t=ninth54 7 1) (ip : p=ninth55 t b.val)
    (is : s=ninth56 p c.val) (ik : k=eighth57 s d.val)
    (il : l=eighth58 k e.val) (im : m=eighth59 l f.val)
    (inext : n=eighth60 m g.val) (ix : x=seventh61 n h.val) :
    t=16 ∧ p=7 ∧ s=15+c.val ∧ k=6+c.val ∧
      l=12+2*c.val+e.val ∧ m=5+2*c.val+e.val ∧
      n=10+4*c.val+2*e.val+g.val ∧ x=7+4*c.val+2*e.val+g.val := by
  subst t p s k l m n x
  exact seven_rows_checked b c d e f g h

def Selection (e g i k : Nat) : Prop :=
  (e,g,i,k)∈[(0,0,1,1),(0,1,0,0),(0,1,0,1),(0,1,1,0),(0,1,1,1),
    (1,0,0,0),(1,0,0,1),(1,0,1,0),(1,0,1,1),(1,1,0,0),(1,1,0,1)]

def SevenGate (c e g i j k : Fin 2) : Prop :=
  let x := 7+4*c.val+2*e.val+g.val
  (x+i.val)/10=1 →
    (seventh63 (seventh62 x i.val) j.val+k.val)/10=1 →
    c.val=1 ∧ Selection e.val g.val i.val k.val

set_option synthInstance.maxSize 16384 in
private theorem seven_checked : ∀ (c e g i j k : Fin 2),
    SevenGate c e g i j k := by
  unfold SevenGate Selection
  decide +kernel

theorem seven_late_ports (c e g i j k : Fin 2)
    (x u v : Nat) (hx : x=7+4*c.val+2*e.val+g.val)
    (hu : u=seventh62 x i.val) (hv : v=seventh63 u j.val)
    (cut61 : (x+i.val)/10=1) (cut63 : (v+k.val)/10=1) :
    c.val=1 ∧ Selection e.val g.val i.val k.val := by
  subst x u v
  exact seven_checked c e g i j k cut61 cut63

theorem seven_preimage (n m d e L : Nat)
    (hn : n=8 ∨ n=17) (hm : m≤18) (hd : d≤1)
    (he : e≤1) (hL : L≤1)
    (link : d=(m+e)/10)
    (image : (m+(n+L)/10)%10+(n+d)%10=7) :
    n=17 ∧ m=9 ∧ d=0 ∧ e=0 := by
  rcases hn with hn | hn
  · subst n
    have digit : (8+d)%10=8+d := Nat.mod_eq_of_lt (by omega)
    rw [digit] at image
    omega
  · subst n
    have low : (17+L)/10=1 := by omega
    have digit : (17+d)%10=7+d := by omega
    rw [low,digit] at image
    have dzero : d=0 := by omega
    have mNine : m=9 := by omega
    have ezero : e=0 := by omega
    exact ⟨rfl,mNine,dzero,ezero⟩

#print axioms tail_seven
#print axioms tail_seven_rows
#print axioms ninth54_image
#print axioms seventh63_image
#print axioms nine_ports
#print axioms eight_ports
#print axioms fifteen_later
#print axioms seven_rows
#print axioms seven_late_ports
#print axioms seven_preimage

end W20ScalarT240.Terminal56SixSixteenSixteenTwoSevenIncoming
