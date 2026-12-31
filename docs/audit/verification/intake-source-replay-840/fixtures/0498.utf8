import P196.W20ScalarT240.Terminal69FiveSeventhColumnRefinedAlgebra
import P196.W20ScalarT240.Terminal0SixOneFifthAlgebra

namespace W20ScalarT240.Terminal69FiveFourteenNextThirteen
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev seventh74 := Terminal69FiveSeventhColumnRefined.seventh74
abbrev seventh75 := Terminal69FiveSeventhColumnRefined.seventh75
abbrev fifth77 := Terminal76OneSixthNextFifth.fifth77
abbrev fifth78 := Terminal76OneSixthNextFifth.fifth78
abbrev fifth79 := Terminal76OneSixthNextFifth.fifth79
abbrev nextFifth := Terminal76OneSixthNextFifth.nextFifth
abbrev fourth1 := Terminal0SixOneFifth.fourth1
abbrev fourth2 := Terminal0SixOneFifth.fourth2

def seventh76 (z g : Nat) : Nat := z%10+(z+g)%10
def sixth77 (n x h : Nat) : Nat :=
  (x+n/10)%10+(n+(x+h)/10)%10
def sixth78 (r x i : Nat) : Nat :=
  (x+r/10)%10+(x+i)%10
def sixth79 (s x j : Nat) : Nat :=
  (x+(s+1)/10)%10+(s+(x+j)/10)%10
def nextSixth (t x k : Nat) : Nat :=
  (x+(t+1)/10)%10+(x+k)%10
def nextFirstFifth (z x l : Nat) : Nat :=
  (x+z/10)%10+(z+(x+l)/10)%10

theorem image75_seventh (v z g : Nat) (hv : v=3 ∨ v=4) :
    (step 75 [10,10,9,11,10,v,z] g).getD 6 0=seventh76 z g := by
  rcases hv with rfl | rfl <;> rfl

theorem image76_sixth (n x h : Nat) :
    (step 76 [1,2,0,4,1,n,x] h).getD 5 0=sixth77 n x h := by rfl

theorem image77_sixth (r x i : Nat) :
    (step 77 [3,2,4,5,r,x] i).getD 5 0=sixth78 r x i := by rfl

theorem image78_sixth (s x j : Nat) :
    (step 78 [7,4,8,11,s,x] j).getD 5 0=sixth79 s x j := by rfl

theorem image79_sixth (t x k : Nat) :
    (step 79 [8,11,12,10,t,x] k).getD 5 0=nextSixth t x k := by rfl

theorem image0_fifth (z x l : Nat) :
    (step 0 [17,3,6,1,z,x] l).getD 4 0=nextFirstFifth z x l := by rfl

structure Trace where
  c71 e73 g75 : Nat
  t73 a73 u74 v75 p74 z75 c75 n76 : Nat
  x76 a76 r77 x77 b77 r78 x78 c78 r79 x79 d79 : Nat
  z0 x0 a0 y1 x1 a1 p2 : Nat

def trace (c e f g h i j k l m : Nat) : Trace :=
  let t73 := 8+c
  let a73 := (t73+e)/10
  let u74 := 1+a73
  let v75 := 3+a73
  let p74 := seventh74 t73 e
  let z75 := seventh75 u74 p74 f
  let c75 := (z75+g)/10
  let n76 := 8+a73
  let x76 := seventh76 z75 g
  let a76 := (x76+h)/10
  let r77 := fifth77 n76 a76
  let x77 := sixth77 n76 x76 h
  let b77 := (x77+i)/10
  let r78 := fifth78 r77 b77
  let x78 := sixth78 r77 x77 i
  let c78 := (x78+j)/10
  let r79 := fifth79 r78 c78
  let x79 := sixth79 r78 x78 j
  let d79 := (x79+k)/10
  let z0 := nextFifth r79 d79
  let x0 := nextSixth r79 x79 k
  let a0 := (x0+l)/10
  let y1 := fourth1 z0 a0
  let x1 := nextFirstFifth z0 x0 l
  let a1 := (x1+m)/10
  let p2 := fourth2 y1 a1
  { c71:=c,e73:=e,g75:=g,t73:=t73,a73:=a73,u74:=u74,v75:=v75,
    p74:=p74,z75:=z75,c75:=c75,n76:=n76,x76:=x76,a76:=a76,
    r77:=r77,x77:=x77,b77:=b77,r78:=r78,x78:=x78,c78:=c78,
    r79:=r79,x79:=x79,d79:=d79,z0:=z0,x0:=x0,a0:=a0,
    y1:=y1,x1:=x1,a1:=a1,p2:=p2 }

def Gate (t : Trace) : Prop :=
  Terminal73TenSixthIncoming.IncomingPort 10 t.u74 t.v75 t.n76 t.r77
    t.a73 t.c75 t.a76 ∧
  Terminal76OneSixthNextFifth.Flow t.r77 t.r78 t.r79 t.z0
    t.b77 t.c78 t.d79 ∧
  Terminal0SixOneFifth.SourcePort t.z0 t.y1 t.p2 t.a1

def Selected (t : Trace) : Prop :=
  t.c71=0 ∧ t.e73=0 ∧ t.g75=1 ∧ t.t73=8 ∧ t.a73=0 ∧
  t.u74=1 ∧ t.v75=3 ∧ t.p74=17 ∧ t.z75=9 ∧ t.c75=1 ∧
  t.n76=8 ∧ t.x76=9 ∧ t.r77=9 ∧ t.b77=1 ∧ t.r78=9 ∧
  t.c78=1 ∧ t.r79=2 ∧ t.d79=0 ∧ t.z0=5 ∧ t.a0=1 ∧
  t.y1=6 ∧ t.a1=1 ∧ t.p2=13 ∧
  13≤t.x0 ∧ t.x0≤17 ∧ 9≤t.x1 ∧ t.x1≤13

/-- The complete 1024-input implication retains all three actual lower-column ports.
The omitted phase72 cut cannot affect t73 because w72=2+c71. -/
theorem fourteen_certificate : ∀ (c e f g h i j k l m : Fin 2),
    Gate (trace c.val e.val f.val g.val h.val i.val j.val k.val l.val m.val) →
    Selected (trace c.val e.val f.val g.val h.val i.val j.val k.val l.val m.val) := by
  unfold Gate Selected Terminal73TenSixthIncoming.IncomingPort
    Terminal76OneSixthNextFifth.Flow Terminal0SixOneFifth.SourcePort
  decide +kernel

theorem early_seventy_three (c d : Nat) (hc : c≤1) (hd : d≤1) :
    Terminal69FiveSeventhColumnRefined.seventh73 (2+c) d=8+c := by
  unfold Terminal69FiveSeventhColumnRefined.seventh73
  have rem : (2+c)%10=2+c := Nat.mod_eq_of_lt (by omega)
  have quo : (2+c+d)/10=0 := Nat.div_eq_of_lt (by omega)
  rw [rem,quo]
  omega

theorem incoming_ten_linear (u v n r a c d : Nat)
    (port : Terminal73TenSixthIncoming.IncomingPort 10 u v n r a c d) :
    u=1+a ∧ v=3+a ∧ n=8+a := by
  unfold Terminal73TenSixthIncoming.IncomingPort at port
  omega

theorem selected_of_equations
    (c e f g h i j k l m : Fin 2)
    (t a u v p z V n x76 A r x77 B s x78 C t79 x79 D z0 x0 E y x1 F p2 : Nat)
    (ht : t=8+c.val) (ha : a=(t+e.val)/10)
    (hu : u=1+a) (hv : v=3+a)
    (hp : p=seventh74 t e.val) (hz : z=seventh75 u p f.val)
    (hV : V=(z+g.val)/10) (hn : n=8+a)
    (hx76 : x76=seventh76 z g.val) (hA : A=(x76+h.val)/10)
    (hr : r=fifth77 n A) (hx77 : x77=sixth77 n x76 h.val)
    (hB : B=(x77+i.val)/10)
    (hs : s=fifth78 r B) (hx78 : x78=sixth78 r x77 i.val)
    (hC : C=(x78+j.val)/10)
    (ht79 : t79=fifth79 s C) (hx79 : x79=sixth79 s x78 j.val)
    (hD : D=(x79+k.val)/10)
    (hz0 : z0=nextFifth t79 D) (hx0 : x0=nextSixth t79 x79 k.val)
    (hE : E=(x0+l.val)/10) (hy : y=fourth1 z0 E)
    (hx1 : x1=nextFirstFifth z0 x0 l.val)
    (hF : F=(x1+m.val)/10) (hp2 : p2=fourth2 y F)
    (incoming : Terminal73TenSixthIncoming.IncomingPort 10 u v n r a V A)
    (flow : Terminal76OneSixthNextFifth.Flow r s t79 z0 B C D)
    (source : Terminal0SixOneFifth.SourcePort z0 y p2 F) :
    Selected {c71:=c.val,e73:=e.val,g75:=g.val,t73:=t,a73:=a,u74:=u,v75:=v,
      p74:=p,z75:=z,c75:=V,n76:=n,x76:=x76,a76:=A,r77:=r,x77:=x77,
      b77:=B,r78:=s,x78:=x78,c78:=C,r79:=t79,x79:=x79,d79:=D,z0:=z0,
      x0:=x0,a0:=E,y1:=y,x1:=x1,a1:=F,p2:=p2} := by
  subst t
  subst a
  subst u
  subst v
  subst p
  subst z
  subst V
  subst n
  subst x76
  subst A
  subst r
  subst x77
  subst B
  subst s
  subst x78
  subst C
  subst t79
  subst x79
  subst D
  subst z0
  subst x0
  subst E
  subst y
  subst x1
  subst F
  subst p2
  exact fourteen_certificate c e f g h i j k l m ⟨incoming,flow,source⟩

#print axioms image75_seventh
#print axioms image76_sixth
#print axioms image77_sixth
#print axioms image78_sixth
#print axioms image79_sixth
#print axioms image0_fifth
#print axioms fourteen_certificate
#print axioms early_seventy_three
#print axioms incoming_ten_linear
#print axioms selected_of_equations
end W20ScalarT240.Terminal69FiveFourteenNextThirteen
