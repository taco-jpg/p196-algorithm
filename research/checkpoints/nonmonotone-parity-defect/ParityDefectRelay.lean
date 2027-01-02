import CompressedRankBridge
import P196.Foundations.SafeComponent
namespace Fusion196.ParityDefectRelay
open Lychrel196 DecimalDigits X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

def A (a:Nat):=a+2
def B (b:Nat):=b+3
def C (c:Nat):=c+4
def P (a:Nat):=10^(A a)
def Q (b:Nat):=10^(B b)
def w0 (a b c:Nat):List Block :=
 [(2,34),(A a,P a-1),(1,2),(B b,0),(3,297),(C c,0),(3,703),(B b,Q b-1),(1,2),(A a,0),(2,33)]
def w1 (a b c:Nat):List Block :=
 [(2,67),(A a,P a-1),(1,4),(B b,Q b-1),(3,604),(C c,0),(3,495),(B b,0),(1,5),(A a,P a-1),(2,76)]
def w2 (a b c:Nat):List Block :=
 [(2,34),(A a,P a-1),(1,0),(B b,0),(3,199),(C c,1),(3,901),(B b,Q b-1),(1,9),(A a,P a-2),(3,153)]
def wM (a b c:Nat):List Block :=
 [(2,33),(A a,P a-1),(1,0),(B b,0),(3,199),(C c,1),(3,901),(B b,Q b-1),(1,9),(A a,P a-2),(3,253)]
def w2raw (a b c:Nat):List Block :=
 [(2,34),(A a,P a-1),(1,0),(B b,0),(3,199),(C c,1),(3,901),(B b,Q b-1),(1,9),(A a,P a-2),(2,53)]
theorem Ppos (a:Nat):0<P a:=Nat.pow_pos (by decide)
theorem Qpos (b:Nat):0<Q b:=Nat.pow_pos (by decide)
theorem Pge (a:Nat):100≤P a:=Nat.pow_le_pow_right (show 0<(10:Nat) from by decide) (show 2≤A a from by unfold A;omega)
theorem Qge (b:Nat):1000≤Q b:=Nat.pow_le_pow_right (show 0<(10:Nat) from by decide) (show 3≤B b from by unfold B;omega)
theorem Cpos (c:Nat):1<10^(C c):=by
 have h:10^1≤10^(C c):=Nat.pow_le_pow_right (by decide) (by unfold C;omega)
 omega

theorem num_append (xs ys:List Block):num (xs++ys)=num xs+scale xs*num ys:=by
 induction xs with
 | nil=>simp [num,scale]
 | cons x xs ih=>
   rcases x with ⟨l,z⟩
   simp only [List.cons_append,num,scale,ih,Nat.mul_add]
   ac_rfl
theorem width_append (xs ys:List Block):width (xs++ys)=width xs+width ys:=by
 induction xs with
 | nil=>simp [width]
 | cons x xs ih=>rcases x with ⟨l,z⟩;simp [width,ih,Nat.add_assoc]

def revTape : List Block→List Block
 | []=>[]
 | (l,z)::xs=>revTape xs++[(l,paddedReverse l z)]
theorem revTape_width (xs:List Block):width (revTape xs)=width xs:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>rcases x with ⟨l,z⟩;simp [revTape,width_append,width,ih,Nat.add_comm]
theorem revTape_num (xs:List Block):num (revTape xs)=backwards xs:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>
   rcases x with ⟨l,z⟩
   simp [revTape,num_append,num,backwards,ih,scale_eq,revTape_width]

def r0 (a b c:Nat):List Block :=
 [(2,33),(A a,0),(1,2),(B b,Q b-1),(3,307),(C c,0),(3,792),(B b,0),(1,2),(A a,P a-1),(2,43)]
def r1 (a b c:Nat):List Block :=
 [(2,67),(A a,P a-1),(1,5),(B b,0),(3,594),(C c,0),(3,406),(B b,Q b-1),(1,4),(A a,P a-1),(2,76)]
theorem revTape0 (a b c:Nat):revTape (w0 a b c)=r0 a b c:=by
 simp only [w0,revTape,r0,List.nil_append,List.cons_append,List.append_nil,P,Q,
   reverse_nines,reverse_zero,
   show paddedReverse 2 34=43 by decide +kernel,
   show paddedReverse 1 2=2 by decide +kernel,
   show paddedReverse 3 297=792 by decide +kernel,
   show paddedReverse 3 703=307 by decide +kernel,
   show paddedReverse 2 33=33 by decide +kernel]
theorem revTape1 (a b c:Nat):revTape (w1 a b c)=r1 a b c:=by
 simp only [w1,revTape,r1,List.nil_append,List.cons_append,List.append_nil,P,Q,
   reverse_nines,reverse_zero,
   show paddedReverse 2 67=76 by decide +kernel,
   show paddedReverse 2 76=67 by decide +kernel,
   show paddedReverse 1 4=4 by decide +kernel,
   show paddedReverse 1 5=5 by decide +kernel,
   show paddedReverse 3 604=406 by decide +kernel,
   show paddedReverse 3 495=594 by decide +kernel]

inductive AddTape : Nat→List Block→List Block→List Block→Nat→Prop
 | nil (e:Nat): AddTape e [] [] [] e
 | cell (e w x y z e' out:Nat) (xs ys zs:List Block)
    (h:x+y+e=z+10^w*e') (tail:AddTape e' xs ys zs out):
    AddTape e ((w,x)::xs) ((w,y)::ys) ((w,z)::zs) out

theorem addTape_value {e out:Nat} {xs ys zs:List Block} (h:AddTape e xs ys zs out):
 num xs+num ys+e=num zs+scale zs*out:=by
 induction h with
 | nil e=>simp [num,scale]
 | cell e w x y z e' out xs ys zs h tail ih=>
   simp only [num,scale]
   calc
   _=(x+y+e)+10^w*(num xs+num ys):=by simp only [Nat.mul_add];ac_rfl
   _=z+10^w*(num xs+num ys+e'):=by rw [h];simp only [Nat.mul_add];ac_rfl
   _=_:=by rw [ih];simp only [Nat.mul_add,Nat.mul_assoc];ac_rfl

theorem add01 (a b c:Nat):AddTape 0 (w0 a b c) (r0 a b c) (w1 a b c) 0:=by
 have hp:=Ppos a;have hq:=Qpos b
 unfold w0 r0 w1
 apply AddTape.cell 0 _ _ _ _ 0 _ _ _ _ <;> try decide
 apply AddTape.cell 0 _ _ _ _ 0 _ _ _ _ <;> try simp [P,Q] 
 apply AddTape.cell 0 _ _ _ _ 0 _ _ _ _ <;> try decide
 apply AddTape.cell 0 _ _ _ _ 0 _ _ _ _ <;> try simp [P,Q]
 apply AddTape.cell 0 _ _ _ _ 0 _ _ _ _ <;> try decide
 apply AddTape.cell 0 _ _ _ _ 0 _ _ _ _ <;> try simp
 apply AddTape.cell 0 _ _ _ _ 1 _ _ _ _ <;> try decide
 apply AddTape.cell 1 _ _ _ _ 1 _ _ _ _ 
 · change Q b-1+0+1=0+Q b*1;omega
 apply AddTape.cell 1 _ _ _ _ 0 _ _ _ _ <;> try decide
 apply AddTape.cell 0 _ _ _ _ 0 _ _ _ _ <;> try simp [P,Q]
 apply AddTape.cell 0 _ _ _ _ 0 _ _ _ _ <;> try decide
 exact AddTape.nil 0

theorem add12 (a b c:Nat):AddTape 0 (w1 a b c) (r1 a b c) (w2raw a b c) 1:=by
 have hp:=Pge a;have hq:=Qge b
 unfold w1 r1 w2raw
 apply AddTape.cell 0 _ _ _ _ 1 _ _ _ _ <;> try decide
 apply AddTape.cell 1 _ _ _ _ 1 _ _ _ _
 · change (P a-1)+(P a-1)+1=(P a-1)+P a*1;omega
 apply AddTape.cell 1 _ _ _ _ 1 _ _ _ _ <;> try decide
 apply AddTape.cell 1 _ _ _ _ 1 _ _ _ _
 · change (Q b-1)+0+1=0+Q b*1;omega
 apply AddTape.cell 1 _ _ _ _ 1 _ _ _ _ <;> try decide
 apply AddTape.cell 1 _ _ _ _ 0 _ _ _ _ <;> try simp
 apply AddTape.cell 0 _ _ _ _ 0 _ _ _ _ <;> try decide
 apply AddTape.cell 0 _ _ _ _ 0 _ _ _ _ <;> try simp [P,Q]
 apply AddTape.cell 0 _ _ _ _ 0 _ _ _ _ <;> try decide
 apply AddTape.cell 0 _ _ _ _ 1 _ _ _ _
 · change (P a-1)+(P a-1)+0=(P a-2)+P a*1;omega
 apply AddTape.cell 1 _ _ _ _ 1 _ _ _ _ <;> try decide
 exact AddTape.nil 1

def mid (a b c:Nat):List Block :=
 [(2,34),(A a,P a-1),(1,0),(B b,0),(3,199),(C c,1),(3,901),(B b,Q b-1),(1,9),(A a,P a-2)]
theorem scale_append (xs ys:List Block):scale (xs++ys)=scale xs*scale ys:=by
 simp only [scale_eq,width_append,Nat.pow_add]
theorem merge_end (xs:List Block) (w x:Nat):
 num (xs++[(w,x)])+scale (xs++[(w,x)])=
 num (xs++[(w+1,x+10^w)]) :=by
 simp only [num_append,scale_append,num,scale,Nat.mul_zero,Nat.add_zero,Nat.mul_one,Nat.mul_add]
 ac_rfl

theorem merge2 (a b c:Nat):num (w2raw a b c)+scale (w2raw a b c)=num (w2 a b c):=by
 rw [show w2raw a b c=mid a b c++[(2,53)] from rfl,
     show w2 a b c=mid a b c++[(3,153)] from rfl]
 exact merge_end (mid a b c) 2 53

def A' (a:Nat):=a+1
def C' (c:Nat):=c+3
def T (a:Nat):=10^(A' a)
theorem Tpos (a:Nat):0<T a:=Nat.pow_pos (by decide)
theorem Tge (a:Nat):10≤T a:=Nat.pow_le_pow_right (show 0<(10:Nat) from by decide) (show 1≤A' a from by unfold A';omega)
theorem P_T (a:Nat):P a=10*T a:=by
 simp [P,A,T,A',Nat.pow_succ,Nat.mul_comm]
theorem C_split (c:Nat):C c=C' c+1:=rfl
theorem A_split (a:Nat):A a=A' a+1:=rfl

def g1 (a:Nat):List Block :=[(2,34),(A a,P a-1)]
def h1 (a:Nat):List Block :=[(3,934),(A' a,T a-1)]
def g2 (b:Nat):List Block :=[(1,0),(B b,0)]
def g3 (c:Nat):List Block :=[(3,199),(C c,1)]
def h3 (c:Nat):List Block :=[(2,99),(2,11),(C' c,0)]
def g4 (b:Nat):List Block :=[(3,901),(B b,Q b-1),(1,9)]
def h4 (b:Nat):List Block :=[(2,1),(2,99),(B b,Q b-1)]
def g5 (a:Nat):List Block :=[(A a,P a-2),(3,153)]
def h5 (a:Nat):List Block :=[(1,8),(A' a,T a-1),(3,153)]
def w2a (a b c:Nat):List Block :=
 [(3,934),(A' a,T a-1),(1,0),(B b,0),(2,99),(2,11),(C' c,0),(2,1),(2,99),(B b,Q b-1),(1,8),(A' a,T a-1),(3,153)]
def wMa (a b c:Nat):List Block :=
 [(3,933),(A' a,T a-1),(1,0),(B b,0),(2,99),(2,11),(C' c,0),(2,1),(2,99),(B b,Q b-1),(1,8),(A' a,T a-1),(3,253)]
def r2a (a b c:Nat):List Block :=
 [(3,351),(A' a,T a-1),(1,8),(B b,Q b-1),(2,99),(2,10),(C' c,0),(2,11),(2,99),(B b,0),(1,0),(A' a,T a-1),(3,439)]
def rMa (a b c:Nat):List Block :=
 [(3,352),(A' a,T a-1),(1,8),(B b,Q b-1),(2,99),(2,10),(C' c,0),(2,11),(2,99),(B b,0),(1,0),(A' a,T a-1),(3,339)]
def w3 (a b c:Nat):List Block :=
 [(3,285),(A' a,T a-1),(1,9),(B b,Q b-1),(2,98),(2,22),(C' c,0),(2,12),(2,98),(B b,0),(1,9),(A' a,T a-2),(3,593)]
theorem g1h1_num (a:Nat):num (g1 a)=num (h1 a):=by
 have ht:=Tpos a
 simp [g1,h1,num,P_T];omega
theorem g1h1_scale (a:Nat):scale (g1 a)=scale (h1 a):=by
 simp [scale_eq,width,g1,h1,A_split];congr 1;omega
theorem g3h3_num (c:Nat):num (g3 c)=num (h3 c):=by
 simp [g3,h3,num]
theorem g3h3_scale (c:Nat):scale (g3 c)=scale (h3 c):=by
 simp [scale_eq,width,g3,h3,C_split];congr 1;omega
theorem g4h4_num (b:Nat):num (g4 b)=num (h4 b):=by
 have hq:=Qpos b
 simp [g4,h4,num,Q] at *;omega
theorem g4h4_scale (b:Nat):scale (g4 b)=scale (h4 b):=by
 simp [scale_eq,width,g4,h4];congr 1;omega
theorem g5h5_num (a:Nat):num (g5 a)=num (h5 a):=by
 have ht:=Tpos a
 have hp:=Pge a
 change P a-2+P a*153=8+10*(T a-1+T a*153)
 rw [P_T] at hp ⊢
 omega
theorem g5h5_scale (a:Nat):scale (g5 a)=scale (h5 a):=by
 simp [scale_eq,width,g5,h5,A_split];congr 1;omega
theorem reblock2 (a b c:Nat):num (w2 a b c)=num (w2a a b c):=by
 rw [show w2 a b c=g1 a++g2 b++g3 c++g4 b++g5 a from rfl,
     show w2a a b c=h1 a++g2 b++h3 c++h4 b++h5 a from rfl]
 simp only [List.append_assoc,num_append,g1h1_num,g1h1_scale,g3h3_num,g3h3_scale,
    g4h4_num,g4h4_scale,g5h5_num,g5h5_scale]
theorem revTape2a (a b c:Nat):revTape (w2a a b c)=r2a a b c:=by
 simp only [w2a,revTape,r2a,List.nil_append,List.cons_append,List.append_nil,T,Q,
   reverse_nines,reverse_zero,
   show paddedReverse 3 934=439 by decide +kernel,
   show paddedReverse 3 153=351 by decide +kernel,
   show paddedReverse 2 99=99 by decide +kernel,
   show paddedReverse 2 11=11 by decide +kernel,
   show paddedReverse 2 1=10 by decide +kernel,
   show paddedReverse 1 8=8 by decide +kernel]
theorem revTapeMa (a b c:Nat):revTape (wMa a b c)=rMa a b c:=by
 simp only [wMa,revTape,rMa,List.nil_append,List.cons_append,List.append_nil,T,Q,
   reverse_nines,reverse_zero,
   show paddedReverse 3 933=339 by decide +kernel,
   show paddedReverse 3 253=352 by decide +kernel,
   show paddedReverse 2 99=99 by decide +kernel,
   show paddedReverse 2 11=11 by decide +kernel,
   show paddedReverse 2 1=10 by decide +kernel,
   show paddedReverse 1 8=8 by decide +kernel]
theorem add23 (a b c:Nat):AddTape 0 (w2a a b c) (r2a a b c) (w3 a b c) 0:=by
 have ht:=Tge a;have hq:=Qpos b
 unfold w2a r2a w3
 apply AddTape.cell 0 _ _ _ _ 1 _ _ _ _ <;> try decide
 apply AddTape.cell 1 _ _ _ _ 1 _ _ _ _
 · change (T a-1)+(T a-1)+1=(T a-1)+T a*1;omega
 apply AddTape.cell 1 _ _ _ _ 0 _ _ _ _ <;> try decide
 apply AddTape.cell 0 _ _ _ _ 0 _ _ _ _ <;> try simp [Q]
 apply AddTape.cell 0 _ _ _ _ 1 _ _ _ _ <;> try decide
 apply AddTape.cell 1 _ _ _ _ 0 _ _ _ _ <;> try decide
 apply AddTape.cell 0 _ _ _ _ 0 _ _ _ _ <;> try simp
 apply AddTape.cell 0 _ _ _ _ 0 _ _ _ _ <;> try decide
 apply AddTape.cell 0 _ _ _ _ 1 _ _ _ _ <;> try decide
 apply AddTape.cell 1 _ _ _ _ 1 _ _ _ _
 · change (Q b-1)+0+1=0+Q b*1;omega
 apply AddTape.cell 1 _ _ _ _ 0 _ _ _ _ <;> try decide
 apply AddTape.cell 0 _ _ _ _ 1 _ _ _ _
 · change (T a-1)+(T a-1)+0=(T a-2)+T a*1;omega
 apply AddTape.cell 1 _ _ _ _ 0 _ _ _ _ <;> try decide
 exact AddTape.nil 0
theorem addM3 (a b c:Nat):AddTape 0 (wMa a b c) (rMa a b c) (w3 a b c) 0:=by
 have ht:=Tge a;have hq:=Qpos b
 unfold wMa rMa w3
 apply AddTape.cell 0 _ _ _ _ 1 _ _ _ _ <;> try decide
 apply AddTape.cell 1 _ _ _ _ 1 _ _ _ _
 · change (T a-1)+(T a-1)+1=(T a-1)+T a*1;omega
 apply AddTape.cell 1 _ _ _ _ 0 _ _ _ _ <;> try decide
 apply AddTape.cell 0 _ _ _ _ 0 _ _ _ _ <;> try simp [Q]
 apply AddTape.cell 0 _ _ _ _ 1 _ _ _ _ <;> try decide
 apply AddTape.cell 1 _ _ _ _ 0 _ _ _ _ <;> try decide
 apply AddTape.cell 0 _ _ _ _ 0 _ _ _ _ <;> try simp
 apply AddTape.cell 0 _ _ _ _ 0 _ _ _ _ <;> try decide
 apply AddTape.cell 0 _ _ _ _ 1 _ _ _ _ <;> try decide
 apply AddTape.cell 1 _ _ _ _ 1 _ _ _ _
 · change (Q b-1)+0+1=0+Q b*1;omega
 apply AddTape.cell 1 _ _ _ _ 0 _ _ _ _ <;> try decide
 apply AddTape.cell 0 _ _ _ _ 1 _ _ _ _
 · change (T a-1)+(T a-1)+0=(T a-2)+T a*1;omega
 apply AddTape.cell 1 _ _ _ _ 0 _ _ _ _ <;> try decide
 exact AddTape.nil 0



theorem bounded_prefix (xs ys:List Block) (h:Bounded (xs++ys)):Bounded xs:=by
 induction xs with
 | nil=>trivial
 | cons x xs ih=>
   rcases x with ⟨w,z⟩
   exact ⟨h.1,ih h.2⟩
theorem full_tail (xs:List Block) (w z:Nat) (h:Bounded xs) (hf:Full [(w,z)]):Full (xs++[(w,z)]) :=by
 induction xs with
 | nil=>exact hf
 | cons x xs ih=>
   rcases x with ⟨l,a⟩
   exact full_cons l a _ h.1 (ih h.2)

theorem bound_w0 (a b c:Nat):Bounded (w0 a b c):=by
 have ha1:P a-1<10^(A a):=by change P a-1<P a;have h:=Ppos a;omega
 have hq0:0<10^(B b):=Nat.pow_pos (by decide)
 have hc0:0<10^(C c):=Nat.pow_pos (by decide)
 have hq1:Q b-1<10^(B b):=by change Q b-1<Q b;have h:=Qpos b;omega
 have ha0:0<10^(A a):=Nat.pow_pos (by decide)
 exact ⟨by decide, ha1, by decide, hq0, by decide, hc0, by decide, hq1, by decide, ha0, by decide,trivial⟩

theorem full_w0 (a b c:Nat):Full (w0 a b c):=by
 let pre:List Block := [(2,34),(A a,P a-1),(1,2),(B b,0),(3,297),(C c,0),(3,703),(B b,Q b-1),(1,2),(A a,0)]
 have he:w0 a b c=pre++[(2,33)]:=rfl
 have hb:=bound_w0 a b c
 rw [he] at hb ⊢
 exact full_tail pre 2 33 (bounded_prefix pre [(2,33)] hb) (full_single 2 33 (by decide) (by decide) (by decide))

theorem bound_w1 (a b c:Nat):Bounded (w1 a b c):=by
 have ha1:P a-1<10^(A a):=by change P a-1<P a;have h:=Ppos a;omega
 have hq1:Q b-1<10^(B b):=by change Q b-1<Q b;have h:=Qpos b;omega
 have hc0:0<10^(C c):=Nat.pow_pos (by decide)
 have hq0:0<10^(B b):=Nat.pow_pos (by decide)
 exact ⟨by decide, ha1, by decide, hq1, by decide, hc0, by decide, hq0, by decide, ha1, by decide,trivial⟩

theorem full_w1 (a b c:Nat):Full (w1 a b c):=by
 let pre:List Block := [(2,67),(A a,P a-1),(1,4),(B b,Q b-1),(3,604),(C c,0),(3,495),(B b,0),(1,5),(A a,P a-1)]
 have he:w1 a b c=pre++[(2,76)]:=rfl
 have hb:=bound_w1 a b c
 rw [he] at hb ⊢
 exact full_tail pre 2 76 (bounded_prefix pre [(2,76)] hb) (full_single 2 76 (by decide) (by decide) (by decide))

theorem bound_w2a (a b c:Nat):Bounded (w2a a b c):=by
 have ht1:T a-1<10^(A' a):=by change T a-1<T a;have h:=Tpos a;omega
 have hq0:0<10^(B b):=Nat.pow_pos (by decide)
 have hc0':0<10^(C' c):=Nat.pow_pos (by decide)
 have hq1:Q b-1<10^(B b):=by change Q b-1<Q b;have h:=Qpos b;omega
 exact ⟨by decide, ht1, by decide, hq0, by decide, by decide, hc0', by decide, by decide, hq1, by decide, ht1, by decide,trivial⟩

theorem full_w2a (a b c:Nat):Full (w2a a b c):=by
 let pre:List Block := [(3,934),(A' a,T a-1),(1,0),(B b,0),(2,99),(2,11),(C' c,0),(2,1),(2,99),(B b,Q b-1),(1,8),(A' a,T a-1)]
 have he:w2a a b c=pre++[(3,153)]:=rfl
 have hb:=bound_w2a a b c
 rw [he] at hb ⊢
 exact full_tail pre 3 153 (bounded_prefix pre [(3,153)] hb) (full_single 3 153 (by decide) (by decide) (by decide))

theorem bound_wMa (a b c:Nat):Bounded (wMa a b c):=by
 have ht1:T a-1<10^(A' a):=by change T a-1<T a;have h:=Tpos a;omega
 have hq0:0<10^(B b):=Nat.pow_pos (by decide)
 have hc0':0<10^(C' c):=Nat.pow_pos (by decide)
 have hq1:Q b-1<10^(B b):=by change Q b-1<Q b;have h:=Qpos b;omega
 exact ⟨by decide, ht1, by decide, hq0, by decide, by decide, hc0', by decide, by decide, hq1, by decide, ht1, by decide,trivial⟩

theorem full_wMa (a b c:Nat):Full (wMa a b c):=by
 let pre:List Block := [(3,933),(A' a,T a-1),(1,0),(B b,0),(2,99),(2,11),(C' c,0),(2,1),(2,99),(B b,Q b-1),(1,8),(A' a,T a-1)]
 have he:wMa a b c=pre++[(3,253)]:=rfl
 have hb:=bound_wMa a b c
 rw [he] at hb ⊢
 exact full_tail pre 3 253 (bounded_prefix pre [(3,253)] hb) (full_single 3 253 (by decide) (by decide) (by decide))

theorem bound_w3 (a b c:Nat):Bounded (w3 a b c):=by
 have ht1:T a-1<10^(A' a):=by change T a-1<T a;have h:=Tpos a;omega
 have hq1:Q b-1<10^(B b):=by change Q b-1<Q b;have h:=Qpos b;omega
 have hc0':0<10^(C' c):=Nat.pow_pos (by decide)
 have hq0:0<10^(B b):=Nat.pow_pos (by decide)
 have ht2:T a-2<10^(A' a):=by change T a-2<T a;have h:=Tge a;omega
 exact ⟨by decide, ht1, by decide, hq1, by decide, by decide, hc0', by decide, by decide, hq0, by decide, ht2, by decide,trivial⟩

theorem full_w3 (a b c:Nat):Full (w3 a b c):=by
 let pre:List Block := [(3,285),(A' a,T a-1),(1,9),(B b,Q b-1),(2,98),(2,22),(C' c,0),(2,12),(2,98),(B b,0),(1,9),(A' a,T a-2)]
 have he:w3 a b c=pre++[(3,593)]:=rfl
 have hb:=bound_w3 a b c
 rw [he] at hb ⊢
 exact full_tail pre 3 593 (bounded_prefix pre [(3,593)] hb) (full_single 3 593 (by decide) (by decide) (by decide))

theorem first (a b c:Nat):step (num (w0 a b c))=num (w1 a b c):=by
 rw [step,actual_reverse _ (bound_w0 a b c) (full_w0 a b c),←revTape_num,revTape0]
 have h:=addTape_value (add01 a b c)
 simpa using h
theorem second (a b c:Nat):step (num (w1 a b c))=num (w2a a b c):=by
 rw [step,actual_reverse _ (bound_w1 a b c) (full_w1 a b c),←revTape_num,revTape1]
 have h:=addTape_value (add12 a b c)
 simp only [Nat.add_zero,Nat.mul_one] at h
 rw [h,merge2,reblock2]
theorem third (a b c:Nat):step (num (w2a a b c))=num (w3 a b c):=by
 rw [step,actual_reverse _ (bound_w2a a b c) (full_w2a a b c),←revTape_num,revTape2a]
 have h:=addTape_value (add23 a b c)
 simpa using h
theorem repick (a b c:Nat):step (num (wMa a b c))=num (w3 a b c):=by
 rw [step,actual_reverse _ (bound_wMa a b c) (full_wMa a b c),←revTape_num,revTapeMa]
 have h:=addTape_value (addM3 a b c)
 simpa using h
theorem samefuture (a b c:Nat):step (step (step (num (w0 a b c))))=step (num (wMa a b c)):=by
 rw [first,second,third,repick]
theorem widths (a b c:Nat):
 width (w1 a b c)=width (w0 a b c) ∧
 width (w2a a b c)=width (w0 a b c)+1 ∧
 width (wMa a b c)=width (w0 a b c)+1 ∧
 width (w3 a b c)=width (w0 a b c)+1 :=by
 simp [w0,w1,w2a,wMa,w3,width,A,A',B,C,C'] <;> omega

theorem mod_head (w x k:Nat) (xs:List Block) (h:k≤w):
 num ((w,x)::xs)%10^k=x%10^k:=by
 rw [num,show w=k+(w-k) by omega,Nat.pow_add]
 rw [Nat.mul_assoc,Nat.add_mul_mod_self_left]
 -- if above theorem requires operand order, normalize
theorem mod0 (a b c:Nat):num (w0 a b c)%10=4:=by
 unfold w0; rw [show (10:Nat)=10^1 by decide,mod_head _ _ _ _ (by decide)]
theorem modr0 (a b c:Nat):num (r0 a b c)%10=3:=by
 unfold r0; rw [show (10:Nat)=10^1 by decide,mod_head _ _ _ _ (by decide)]
theorem mod2 (a b c:Nat):num (w2a a b c)%10=4:=by
 unfold w2a; rw [show (10:Nat)=10^1 by decide,mod_head _ _ _ _ (by decide)]
theorem modr2 (a b c:Nat):num (r2a a b c)%10=1:=by
 unfold r2a; rw [show (10:Nat)=10^1 by decide,mod_head _ _ _ _ (by decide)]
theorem modM (a b c:Nat):num (wMa a b c)%10=3:=by
 unfold wMa; rw [show (10:Nat)=10^1 by decide,mod_head _ _ _ _ (by decide)]
theorem modrM (a b c:Nat):num (rMa a b c)%10=2:=by
 unfold rMa; rw [show (10:Nat)=10^1 by decide,mod_head _ _ _ _ (by decide)]
theorem mod3 (a b c:Nat):num (w3 a b c)%100=85:=by
 unfold w3; rw [show (100:Nat)=10^2 by decide,mod_head _ _ _ _ (by decide)]
theorem modr3 (a b c:Nat):num (revTape (w3 a b c))%100=95:=by
 have h:∃ xs, revTape (w3 a b c)=(3,395)::xs:=by
   unfold w3
   simp only [revTape,List.nil_append,List.cons_append,List.append_nil,show paddedReverse 3 593=395 by decide +kernel]
   exact ⟨_,rfl⟩
 obtain ⟨xs,h⟩:=h
 rw [h,show (100:Nat)=10^2 by decide,mod_head _ _ _ _ (by decide)]


theorem reverse_mod_tape (xs ys:List Block) (he:revTape xs=ys) (k d:Nat)
 (h:num ys%k=d):backwards xs%k=d:=by
 rw [←revTape_num,he]
 exact h

theorem safe_of_mods (xs:List Block)(hb:Bounded xs)(hf:Full xs)(k d e:Nat)
 (hl:num xs%k=d)(hh:backwards xs%k=e)(hne:d≠e):¬Palindrome (num xs):=by
 intro h
 change reverse10 (num xs)=num xs at h
 rw [actual_reverse xs hb hf] at h
 have hmod:=congrArg (fun n:Nat=>n%k) h
 change backwards xs%k=num xs%k at hmod
 rw [hl,hh] at hmod
 exact hne hmod.symm

theorem safe0 (a b c:Nat):¬Palindrome (num (w0 a b c)):=
 safe_of_mods _ (bound_w0 a b c) (full_w0 a b c) 10 4 3 (mod0 a b c)
 (reverse_mod_tape _ _ (revTape0 a b c) 10 3 (modr0 a b c)) (by decide)
theorem safe2 (a b c:Nat):¬Palindrome (num (w2a a b c)):=
 safe_of_mods _ (bound_w2a a b c) (full_w2a a b c) 10 4 1 (mod2 a b c)
 (reverse_mod_tape _ _ (revTape2a a b c) 10 1 (modr2 a b c)) (by decide)
theorem safeM (a b c:Nat):¬Palindrome (num (wMa a b c)):=
 safe_of_mods _ (bound_wMa a b c) (full_wMa a b c) 10 3 2 (modM a b c)
 (reverse_mod_tape _ _ (revTapeMa a b c) 10 2 (modrM a b c)) (by decide)
theorem safe3 (a b c:Nat):¬Palindrome (num (w3 a b c)):=
 safe_of_mods _ (bound_w3 a b c) (full_w3 a b c) 100 85 95 (mod3 a b c)
 (reverse_mod_tape _ _ rfl 100 95 (modr3 a b c)) (by decide)

theorem res1 (a b c:Nat):num (w1 a b c)%(1000*P a)=500*P a-33:=by
 have hp:=Pge a
 rw [show w1 a b c=[(2,67),(A a,P a-1),(1,4)]++
   [(B b,Q b-1),(3,604),(C c,0),(3,495),(B b,0),(1,5),(A a,P a-1),(2,76)] from rfl,
   num_append]
 have hs:scale [(2,67),(A a,P a-1),(1,4)]=1000*P a:=by
   simp [scale,P,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] <;> omega
 have hn:num [(2,67),(A a,P a-1),(1,4)]=500*P a-33:=by
   change 67+100*(P a-1+P a*4)=500*P a-33
   omega
 rw [hs,hn,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
 omega
theorem resr1 (a b c:Nat):num (r1 a b c)%(1000*P a)=600*P a-33:=by
 have hp:=Pge a
 rw [show r1 a b c=[(2,67),(A a,P a-1),(1,5)]++
   [(B b,0),(3,594),(C c,0),(3,406),(B b,Q b-1),(1,4),(A a,P a-1),(2,76)] from rfl,
   num_append]
 have hs:scale [(2,67),(A a,P a-1),(1,5)]=1000*P a:=by
   simp [scale,P,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] <;> omega
 have hn:num [(2,67),(A a,P a-1),(1,5)]=600*P a-33:=by
   change 67+100*(P a-1+P a*5)=600*P a-33
   omega
 rw [hs,hn,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
 omega

theorem safe1 (a b c:Nat):¬Palindrome (num (w1 a b c)):=by
 apply safe_of_mods _ (bound_w1 a b c) (full_w1 a b c) (1000*P a)
   (500*P a-33) (600*P a-33) (res1 a b c)
   (reverse_mod_tape _ _ (revTape1 a b c) _ _ (resr1 a b c))
 have hp:=Pge a
 omega
theorem connected (a b c:Nat):
 SafeComponent.Connected step Palindrome (num (w0 a b c)) (num (wMa a b c)):=by
 have h1:SafeComponent.Connected step Palindrome (num (w0 a b c)) (num (w1 a b c)):=by
   rw [←first]
   exact SafeComponent.Connected.forward SafeComponent.Connected.refl (safe0 a b c)
 have h2:SafeComponent.Connected step Palindrome (num (w0 a b c)) (num (w2a a b c)):=by
   rw [←second]
   exact SafeComponent.Connected.forward h1 (safe1 a b c)
 have h3:SafeComponent.Connected step Palindrome (num (w0 a b c)) (num (w3 a b c)):=by
   rw [←third]
   exact SafeComponent.Connected.forward h2 (safe2 a b c)
 apply SafeComponent.Connected.backward _ (safeM a b c)
 rw [repick]
 exact h3

#print axioms first
#print axioms second
#print axioms third
#print axioms repick
#print axioms samefuture
#print axioms widths
#print axioms full_w0
#print axioms full_w1
#print axioms full_w2a
#print axioms full_wMa
#print axioms full_w3
#print axioms safe0
#print axioms safe1
#print axioms safe2
#print axioms safeM
#print axioms safe3
#print axioms connected

end Fusion196.ParityDefectRelay
