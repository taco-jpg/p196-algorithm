import P196.W20ScalarT240.Terminal56SixSixteenTwelveSixteenBackwardAlgebra

namespace W20ScalarT240.Terminal56SixSixteenTwelveSixteenFourClosed
open Terminal76Boundary Terminal56SixSixteenTwelveFifteenBackward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def FourIncoming (y a t z n p q r : Nat) : Prop :=
  y=1 ∧ a=0 ∧ t=2 ∧ z=3 ∧ n=4 ∧ p=1 ∧ q=1 ∧ r=0

theorem four_incoming (y a t z : Nat) (n : Fin 19) (p q r : Fin 2)
    (source : SourcePort y a t z)
    (gate53 : (n.val+p.val)/10=a)
    (gate55 : (next55 t n.val p.val q.val+r.val)/10=if z=3 then 1 else 0)
    (future : next56 t n.val p.val q.val r.val=4) :
    FourIncoming y a t z n.val p.val q.val r.val := by
  have checked : ∀ (i : Fin 6) (n : Fin 19) (p q r : Fin 2),
      let f := Families.getD i.val (0,0,0,0)
      (n.val+p.val)/10=f.2.1 →
      (next55 f.2.2.1 n.val p.val q.val+r.val)/10=(if f.2.2.2=3 then 1 else 0) →
      next56 f.2.2.1 n.val p.val q.val r.val=4 →
      FourIncoming f.1 f.2.1 f.2.2.1 f.2.2.2 n.val p.val q.val r.val := by
    intro i n p q r
    have iv : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 := by
      have bound := i.isLt
      omega
    have nv : n.val=0 ∨ n.val=1 ∨ n.val=2 ∨ n.val=3 ∨ n.val=4 ∨ n.val=5 ∨ n.val=6 ∨ n.val=7 ∨ n.val=8 ∨ n.val=9 ∨ n.val=10 ∨ n.val=11 ∨ n.val=12 ∨ n.val=13 ∨ n.val=14 ∨ n.val=15 ∨ n.val=16 ∨ n.val=17 ∨ n.val=18 := by
      have bound := n.isLt
      omega
    have pv : p.val=0 ∨ p.val=1 := by
      have bound := p.isLt
      omega
    have qv : q.val=0 ∨ q.val=1 := by
      have bound := q.isLt
      omega
    have rv : r.val=0 ∨ r.val=1 := by
      have bound := r.isLt
      omega
    rcases iv with ieq | ieq | ieq | ieq | ieq | ieq <;>
      rcases nv with neq | neq | neq | neq | neq | neq | neq | neq | neq | neq | neq | neq | neq | neq | neq | neq | neq | neq | neq <;>
      rcases pv with peq | peq <;>
      rcases qv with qeq | qeq <;>
      rcases rv with req | req <;>
      simp only [ieq,neq,peq,qeq,req,FourIncoming] <;> decide +kernel
  simp only [SourcePort,Families,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at source
  rcases source with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact checked 0 n p q r gate53 gate55 future
  · exact checked 1 n p q r gate53 gate55 future
  · exact checked 2 n p q r gate53 gate55 future
  · exact checked 3 n p q r gate53 gate55 future
  · exact checked 4 n p q r gate53 gate55 future
  · exact checked 5 n p q r gate53 gate55 future

def reflected (prev cur lo hi : Nat) : Nat :=
  (cur+lo)%10+(prev+(cur+hi)/10)%10

def low5 (s t u v : Nat) : Nat :=
  (norm [13,s,t,u,v] (leftLow 52 (cut 52))).2
def low6 (s t u v w : Nat) : Nat := (w+low5 s t u v)/10
def low7 (s t u v w x : Nat) : Nat := (x+low6 s t u v w)/10
def low8 (s t u v w x y : Nat) : Nat := (y+low7 s t u v w x)/10
def low9 (s t u v w x y z : Nat) : Nat := (z+low8 s t u v w x y)/10

theorem coordinate52_sixth (s t u v w x h : Nat) :
    ((step 52 [13,s,t,u,v,w,x] h).take 6).getD 5 0=
      reflected w x (low6 s t u v w) h := by rfl

theorem coordinate52_seventh (s t u v w x y h : Nat) :
    ((step 52 [13,s,t,u,v,w,x,y] h).take 7).getD 6 0=
      reflected x y (low7 s t u v w x) h := by rfl

theorem coordinate52_eighth (s t u v w x y z h : Nat) :
    ((step 52 [13,s,t,u,v,w,x,y,z] h).take 8).getD 7 0=
      reflected y z (low8 s t u v w x y) h := by rfl

theorem coordinate52_ninth (s t u v w x y z n h : Nat) :
    ((step 52 [13,s,t,u,v,w,x,y,z,n] h).take 9).getD 8 0=
      reflected z n (low9 s t u v w x y z) h := by rfl

theorem seventh52_ports (w x lo h : Nat)
    (hw : w=4 ∨ w=13) (hx : x≤18) (hl : lo≤1) (hh : h≤1)
    (image : reflected w x ((w+lo)/10) h=5) :
    x=1 ∨ x=10 := by
  unfold reflected at image
  have leftq : (w+lo)/10=0 ∨ (w+lo)/10=1 := by
    rcases hw with h | h <;> omega
  have rightq : (x+h)/10=0 ∨ (x+h)/10=1 := by omega
  rcases hw with rfl | rfl <;>
    rcases leftq with hleft | hleft <;>
    rcases rightq with hright | hright <;>
    simp_all only [hleft,hright] <;> omega

theorem eighth52_ports (w x y lo h : Nat)
    (hw : w=4 ∨ w=13) (hx : x=1 ∨ x=10)
    (hy : y≤18) (hl : lo≤1) (hh : h≤1)
    (image : reflected x y ((x+(w+lo)/10)/10) h=1) :
    y=0 ∨ (x=10 ∧ y=9) := by
  unfold reflected at image
  have leftq : (w+lo)/10=0 ∨ (w+lo)/10=1 := by
    rcases hw with h | h <;> omega
  have rightq : (y+h)/10=0 ∨ (y+h)/10=1 := by omega
  rcases hw with rfl | rfl <;> rcases hx with rfl | rfl <;>
    rcases leftq with hleft | hleft <;>
    rcases rightq with hright | hright <;>
    simp only [hleft,hright] at image <;> omega

theorem ninth52_ports (w x y z lo h : Nat)
    (hw : w=4 ∨ w=13) (hx : x=1 ∨ x=10)
    (hy : y=0 ∨ (x=10 ∧ y=9))
    (hz : z≤18) (hl : lo≤1) (hh : h≤1)
    (image : reflected y z ((y+(x+(w+lo)/10)/10)/10) h=4) :
    z=4 ∨ z=13 := by
  unfold reflected at image
  have leftq : (w+lo)/10=0 ∨ (w+lo)/10=1 := by
    rcases hw with h | h <;> omega
  have rightq : (z+h)/10=0 ∨ (z+h)/10=1 := by omega
  rcases hw with rfl | rfl <;> rcases hx with rfl | rfl <;>
    rcases hy with rfl | ⟨hxy,rfl⟩ <;>
    rcases leftq with hleft | hleft <;>
    rcases rightq with hright | hright <;>
    simp_all only [hleft,hright] <;> omega

theorem ninth53_upper (z n lo h : Nat)
    (hz : z=4 ∨ z=13) (hn : n≤18) (hl : lo≤1) (hh : h≤1) :
    reflected z n lo h≤14 := by
  unfold reflected
  have rightq : (n+h)/10=0 ∨ (n+h)/10=1 := by omega
  have remainder : (n+lo)%10<10 := Nat.mod_lt _ (by decide)
  rcases hz with rfl | rfl <;>
    rcases rightq with hright | hright <;> rw [hright] <;> omega

theorem row54_four :
    (step 53 [12,10,5,6,7,5,1,4] 1).take 8=[5,1,11,12,14,10,2,9] := by rfl

theorem row55_four :
    (step 54 [5,1,11,12,14,10,2,9] 1).take 8=[7,6,3,5,8,6,3,12] := by rfl

theorem row56_four :
    (step 55 [7,6,3,5,8,6,3,12] 0).take 8=[14,12,6,10,16,12,7,4] := by rfl

theorem low54_zero :
    (norm [5,1,11,12,14,10,2,9] (leftLow 54 (cut 54))).2=0 := by rfl

theorem low55_one :
    (norm [7,6,3,5,8,6,3,12] (leftLow 55 (cut 55))).2=1 := by rfl

theorem endcarry_cases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    scalarCarry (base+54)=0 ∨ scalarCarry (base+55)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide +kernel

def n54 (w p : Nat) : Nat := w%10+(w+p)%10
def n55 (w p q : Nat) : Nat :=
  n54 w p%10+(9+(n54 w p+q)/10)%10
def n56 (w p q r : Nat) : Nat :=
  (n55 w p q+1)%10+(n55 w p q+r)%10
def n57 (w p q r s : Nat) : Nat :=
  n56 w p q r%10+(4+(n56 w p q r+s)/10)%10

theorem coordinate53_ninth (w p : Nat) :
    ((step 53 [12,10,5,6,7,5,1,4,w] p).take 9).getD 8 0=n54 w p := by rfl

theorem coordinate54_ninth (w q : Nat) :
    ((step 54 [5,1,11,12,14,10,2,9,w] q).take 9).getD 8 0=
      w%10+(9+(w+q)/10)%10 := by rfl

theorem coordinate55_ninth (w r : Nat) :
    ((step 55 [7,6,3,5,8,6,3,12,w] r).take 9).getD 8 0=
      (w+1)%10+(w+r)%10 := by rfl

theorem coordinate56_eighth (w s : Nat) :
    ((step 56 [14,12,6,10,16,12,7,4,w] s).take 8).getD 7 0=
      w%10+(4+(w+s)/10)%10 := by rfl

theorem future_lower (w : Fin 19) (p q r s : Fin 2)
    (upper : w.val≤14)
    (gate53 : (w.val+p.val)/10=1)
    (gate54 : (n54 w.val p.val+q.val)/10=1)
    (gate55 : (n55 w.val p.val q.val+r.val)/10=0) :
    10≤n57 w.val p.val q.val r.val s.val := by
  have checked : ∀ (w : Fin 19) (p q r s : Fin 2),
      w.val≤14 →
      (w.val+p.val)/10=1 →
      (n54 w.val p.val+q.val)/10=1 →
      (n55 w.val p.val q.val+r.val)/10=0 →
      10≤n57 w.val p.val q.val r.val s.val := by
    decide +kernel
  exact checked w p q r s upper gate53 gate54 gate55

#print axioms four_incoming
#print axioms coordinate52_sixth
#print axioms coordinate52_seventh
#print axioms coordinate52_eighth
#print axioms coordinate52_ninth
#print axioms seventh52_ports
#print axioms eighth52_ports
#print axioms ninth52_ports
#print axioms ninth53_upper
#print axioms row54_four
#print axioms row55_four
#print axioms row56_four
#print axioms low54_zero
#print axioms low55_one
#print axioms endcarry_cases
#print axioms coordinate53_ninth
#print axioms coordinate54_ninth
#print axioms coordinate55_ninth
#print axioms coordinate56_eighth
#print axioms future_lower
end W20ScalarT240.Terminal56SixSixteenTwelveSixteenFourClosed
