import GrowthGroupCollisions
namespace Fusion196.GrowthGroupRigidity
set_option autoImplicit false
set_option warningAsError true
set_option Elab.async false

structure Laws (G:Type) where
  mul:G→G→G
  one:G
  inv:G→G
  assoc:∀ a b c,mul (mul a b) c=mul a (mul b c)
  one_mul:∀ a,mul one a=a
  mul_one:∀ a,mul a one=a
  inv_mul:∀ a,mul (inv a) a=one
  mul_inv:∀ a,mul a (inv a)=one

section
variable {G:Type}(L:Laws G)
local infixl:70 " ⋆ " => L.mul

theorem left_cancel {a b c:G}(h:a⋆b=a⋆c):b=c:=by
  have e:=congrArg (fun x=>L.inv a⋆x) h
  simpa only [←L.assoc,L.inv_mul,L.one_mul] using e

theorem right_cancel {a b c:G}(h:b⋆a=c⋆a):b=c:=by
  have e:=congrArg (fun x=>x⋆L.inv a) h
  simpa only [L.assoc,L.mul_inv,L.mul_one] using e

def power (a:G):Nat→G
  |0=>L.one
  |n+1=>a⋆power a n

theorem power_add (a:G)(m n:Nat):
    power L a (m+n)=power L a m⋆power L a n:=by
  induction m with
  |zero=>simp [power,L.one_mul]
  |succ m ih=>rw [show m+1+n=m+n+1 by omega,power,ih,power,L.assoc]

theorem power_one (a:G):power L a 1=a:=by simp [power,L.mul_one]

theorem commute_power {a b:G}(h:a⋆b=b⋆a)(n:Nat):
    a⋆power L b n=power L b n⋆a:=by
  induction n with
  |zero=>simp [power,L.mul_one,L.one_mul]
  |succ n ih=>
    simp only [power,←L.assoc,h]
    rw [L.assoc,ih,←L.assoc]

theorem commute_inv_right {a b:G}(h:a⋆b=b⋆a):a⋆L.inv b=L.inv b⋆a:=by
  apply left_cancel L (a:=b)
  rw [←L.assoc,←h,L.assoc,L.mul_inv,L.mul_one,←L.assoc,L.mul_inv,L.one_mul]

structure Relations (X:Nat→G):Prop where
  a0:X 4⋆X 9=X 9⋆X 4
  a1:X 4⋆X 10=X 9⋆X 4
  a2:X 0⋆X 5=X 5⋆X 0
  a3:X 0⋆X 5=X 5⋆X 11
  a4:X 10⋆X 5=X 5⋆X 0
  a5:X 4⋆X 0=X 11⋆X 4
  a6:X 4⋆X 5=X 9⋆X 11
  a7:X 4⋆X 1=X 11⋆X 5
  a8:X 0⋆X 6=X 5⋆X 1
  a9:X 4⋆X 2=X 11⋆X 6
  a10:X 0⋆X 7=X 5⋆X 2
  a11:X 4⋆X 3=X 11⋆X 7
  a12:X 0⋆X 8=X 5⋆X 3
  a13:X 4⋆X 4=X 8⋆X 10

/-- All generators are powers of one order-nine element times
a commuting width offset.  No commutativity of the ambient
group was assumed. -/
theorem rigid (X:Nat→G)(h:Relations L X):
    ∃A D:G,A⋆D=D⋆A∧power L D 9=L.one∧
    X 0=A∧X 1=A⋆power L D 2∧X 2=A⋆power L D 4∧X 3=A⋆power L D 6∧
    X 4=A⋆power L D 8∧X 5=A⋆power L D 1∧X 6=A⋆power L D 3∧
    X 7=A⋆power L D 5∧X 8=A⋆power L D 7∧X 9=A∧X 10=A∧X 11=A:=by
  let A:=X 0
  let B:=X 4
  let D:=L.inv B⋆A
  have e910:X 9=X 10:=left_cancel L (h.a0.trans h.a1.symm)
  have e011:X 0=X 11:=left_cancel L (h.a2.symm.trans h.a3)
  have e100:X 10=X 0:=right_cancel L (h.a4.trans h.a2.symm)
  have e90:X 9=A:=e910.trans e100
  have e110:X 11=A:=e011.symm
  have hAB:B⋆A=A⋆B:=by simpa only [A,B,e110] using h.a5
  have hAinv:A⋆L.inv B=L.inv B⋆A:=commute_inv_right L hAB.symm
  have hAD:A⋆D=D⋆A:=by
    dsimp [D]
    rw [←L.assoc,hAinv,L.assoc]
  have hBD:B⋆D=A:=by simp only [D,←L.assoc,L.mul_inv,L.one_mul]
  have hDB:D⋆B=A:=by
    dsimp [D]
    rw [L.assoc,hAB.symm,←L.assoc,L.inv_mul,L.one_mul]
  have mulpow (i j:Nat): (A⋆power L D i)⋆(A⋆power L D j)=A⋆(A⋆power L D (i+j)):=by
    rw [←L.assoc (A⋆power L D i) A (power L D j),L.assoc A (power L D i) A,
      ←commute_power L hAD i,←L.assoc A A (power L D i),L.assoc,
      ←power_add]
    exact L.assoc A A (power L D (i+j))
  have solveB {z u:G}{i:Nat}(hz:B⋆z=A⋆u)(hu:u=A⋆power L D i):
      z=A⋆power L D (i+1):=by
    apply left_cancel L (a:=B)
    rw [hz,hu,power,←L.assoc B A,hAB,L.assoc A B,←L.assoc B D,hBD]
  have solveA {z u v:G}{i j:Nat}(hz:A⋆z=u⋆v)(hu:u=A⋆power L D i)
      (hv:v=A⋆power L D j):z=A⋆power L D (i+j):=by
    apply left_cancel L (a:=A)
    rw [hz,hu,hv,mulpow]
  have e5:X 5=A⋆power L D 1:=by
    apply solveB (u:=A) (i:=0)
    · simpa only [A,B,e90,e110] using h.a6
    · simp [power,L.mul_one]
  have e1:X 1=A⋆power L D 2:=solveB (u:=X 5) (i:=1)
      (by simpa only [A,B,e110] using h.a7) e5
  have e6:X 6=A⋆power L D 3:=solveA (i:=1) (j:=2)
      (by simpa only [A] using h.a8) e5 e1
  have e2:X 2=A⋆power L D 4:=solveB (u:=X 6) (i:=3)
      (by simpa only [A,B,e110] using h.a9) e6
  have e7:X 7=A⋆power L D 5:=solveA (i:=1) (j:=4)
      (by simpa only [A] using h.a10) e5 e2
  have e3:X 3=A⋆power L D 6:=solveB (u:=X 7) (i:=5)
      (by simpa only [A,B,e110] using h.a11) e7
  have e8:X 8=A⋆power L D 7:=solveA (i:=1) (j:=6)
      (by simpa only [A] using h.a12) e5 e3
  have hBB:B⋆B=(A⋆power L D 7)⋆A:=by simpa only [A,B,e100,e8] using h.a13
  have pSucc (n:Nat):power L D n⋆D=power L D (n+1):=by
    rw [power_add,power_one]
  have hD9:power L D 9=L.one:=by
    have ee:=congrArg (fun x=>x⋆D⋆D) hBB
    change B⋆B⋆D⋆D=(A⋆power L D 7)⋆A⋆D⋆D at ee
    have lhs:B⋆B⋆D⋆D=A⋆A:=by
      rw [L.assoc B B D,hBD,hAB,L.assoc A B D,hBD]
    rw [lhs] at ee
    have rhs:(A⋆power L D 7)⋆A⋆D⋆D=A⋆(A⋆power L D 9):=by
      rw [L.assoc A (power L D 7) A,←commute_power L hAD 7,←L.assoc A A (power L D 7)]
      rw [L.assoc (A⋆A) (power L D 7) D,pSucc,L.assoc (A⋆A) (power L D 8) D,pSucc,L.assoc]
    rw [rhs] at ee
    have e:=left_cancel L ee
    have ee':A⋆L.one=A⋆power L D 9:=by simpa only [L.mul_one] using e
    exact (left_cancel L ee').symm
  have e4:X 4=A⋆power L D 8:=by
    apply right_cancel L (a:=D)
    change B⋆D=(A⋆power L D 8)⋆D
    rw [hBD,L.assoc,pSucc,hD9,L.mul_one]
  exact ⟨A,D,hAD,hD9,rfl,e1,e2,e3,e4,e5,e6,e7,e8,e90,e100,e110⟩


open Fusion196.GrowthGroupCollisions

def ev (X:Nat→G):List Nat→G
  |[]=>L.one
  |a::xs=>X a⋆ev X xs

theorem ev_append (X:Nat→G)(xs ys:List Nat):
    ev L X (xs++ys)=ev L X xs⋆ev L X ys:=by
  induction xs with
  |nil=>simp [ev,L.one_mul]
  |cons a xs ih=>simp only [List.cons_append,ev,ih,L.assoc]

def Respects (X:Nat→G):Prop:=
  ∀ (pre post:List Nat)(a b c d:Nat)(z:Option Nat)(dst:List Nat)(w:Option Nat),
    RootedCollide pre [a,b] [c,d] post z dst w→
    ev L X (pre++[a,b]++post)=ev L X (pre++[c,d]++post)

theorem strip_collision (X:Nat→G)(H:Respects L X)
    (pre post:List Nat)(a b c d:Nat)(z:Option Nat)(dst:List Nat)(w:Option Nat)
    (h:RootedCollide pre [a,b] [c,d] post z dst w):
    X a⋆X b=X c⋆X d:=by
  have e:=H pre post a b c d z dst w h
  simp only [List.append_assoc,ev_append] at e
  have f:=right_cancel L (left_cancel L e)
  simpa only [ev,L.mul_one] using f

theorem relations_of_respects (X:Nat→G)(H:Respects L X):Relations L X:=by
  constructor
  · exact strip_collision L X H [5] [5,4] 4 9 9 4 (some 0) [2,11,7,9,9,9] (none) rooted_col0
  · exact strip_collision L X H [5] [10] 4 10 9 4 (some 1) [2,11,8,9,1] (none) rooted_col1
  · exact strip_collision L X H [6,4] [4] 0 5 5 0 (some 6) [4,0,10,2,11,1] (none) rooted_col2
  · exact strip_collision L X H [6,4] [11] 0 5 5 11 (some 0) [4,0,10,1,11,1] (none) rooted_col3
  · exact strip_collision L X H [5,0,10] [4] 10 5 5 0 (some 6) [1,2,0,10,1,11,1] (none) rooted_col4
  · exact strip_collision L X H [5,1] [0,10] 4 0 11 4 (some 1) [1,3,1,8,1,0,1] (none) rooted_col5
  · exact strip_collision L X H [5,11,0] [11] 4 5 9 11 (some 0) [1,11,0,10,9,11,1] (none) rooted_col6
  · exact strip_collision L X H [5,1] [0,0] 4 1 11 5 (none) [1,3,1,1,2,0] (some 0) rooted_col7
  · exact strip_collision L X H [6,4] [3] 0 6 5 1 (some 8) [4,0,10,4,11,3] (none) rooted_col8
  · exact strip_collision L X H [5,1] [0,0] 4 2 11 6 (none) [1,3,1,3,4,0] (some 0) rooted_col9
  · exact strip_collision L X H [6,4] [2] 0 7 5 2 (some 8) [4,0,10,6,11,1] (none) rooted_col10
  · exact strip_collision L X H [5,1] [0,0] 4 3 11 7 (none) [1,3,1,5,6,0] (some 0) rooted_col11
  · exact strip_collision L X H [6,4] [1,8] 0 8 5 3 (some 2) [4,0,10,8,11,11,1] (none) rooted_col12
  · exact strip_collision L X H [6] [1,0] 4 4 8 10 (none) [4,0,8,1,2] (some 0) rooted_col13

/-- An arbitrary width-dependent injective score update at the
true h=2 return, with arbitrary center/width correction, must
respect original same-future collisions. -/
theorem respects_of_transfer (X:Nat→G)(Z:Nat→Option Nat→G)
    (F:Nat→Nat→G→G)
    (hi:∀ (m n:Nat)(a b:G),F m n a=F m n b→a=b)
    (h:∀ (p q:List Nat)(c d:Option Nat),Rooted p c→
      Fusion196.GrowthQuotientReturn.Return (kVal p c) (kLen p c) 2 (kVal q d) (kLen q d)→
      F (kLen p c) (kLen q d) (ev L X p⋆Z (kLen p c) c)=ev L X q⋆Z (kLen q d) d):
    Respects L X:=by
  intro pre post a b c d z dst w hc
  have hlen:kLen (pre++[a,b]++post) z=kLen (pre++[c,d]++post) z:=by
    simp [kLen,digits]
  have e1:=h _ _ z w hc.2.1 hc.1.1
  have e2:=h _ _ z w hc.2.2 hc.1.2
  rw [←hlen] at e2
  exact right_cancel L (hi _ _ _ _ (e1.trans e2.symm))

theorem rigid_of_transfer (X:Nat→G)(Z:Nat→Option Nat→G)
    (F:Nat→Nat→G→G)
    (hi:∀ (m n:Nat)(a b:G),F m n a=F m n b→a=b)
    (h:∀ (p q:List Nat)(c d:Option Nat),Rooted p c→
      Fusion196.GrowthQuotientReturn.Return (kVal p c) (kLen p c) 2 (kVal q d) (kLen q d)→
      F (kLen p c) (kLen q d) (ev L X p⋆Z (kLen p c) c)=ev L X q⋆Z (kLen q d) d):
    ∃A D:G,A⋆D=D⋆A∧power L D 9=L.one∧
    X 0=A∧X 1=A⋆power L D 2∧X 2=A⋆power L D 4∧X 3=A⋆power L D 6∧
    X 4=A⋆power L D 8∧X 5=A⋆power L D 1∧X 6=A⋆power L D 3∧
    X 7=A⋆power L D 5∧X 8=A⋆power L D 7∧X 9=A∧X 10=A∧X 11=A:=by
  exact rigid L X (relations_of_respects L X (respects_of_transfer L X Z F hi h))

#print axioms relations_of_respects
#print axioms rigid_of_transfer


def wt (x:Nat):Nat:=if x≤9 then (2*x)%9 else 0

theorem power_commute {a b:G}(h:a⋆b=b⋆a)(m n:Nat):
    power L a m⋆power L b n=power L b n⋆power L a m:=by
  exact (commute_power L (commute_power L h n).symm m).symm

theorem power_nine_period {D:G}(h:power L D 9=L.one)(n:Nat):
    power L D n=power L D (n%9):=by
  have hm:∀k:Nat,power L D (9*k)=L.one:=by
    intro k
    induction k with
    |zero=>rfl
    |succ k ih=>
      rw [show 9*(k+1)=9*k+9 by omega,power_add,ih,h,L.one_mul]
  rw [show n=9*(n/9)+n%9 by omega,power_add,hm,L.one_mul]
  congr 1
  omega

theorem eval_letter_form (X:Nat→G)(A D:G)(hAD:A⋆D=D⋆A)
    (hX:∀i,i≤11→X i=A⋆power L D (wt i))
    (xs:List Nat)(hxs:∀i∈xs,i≤11):
    ev L X xs=power L A xs.length⋆power L D ((xs.map wt).sum):=by
  induction xs with
  |nil=>simp [ev,power,L.one_mul]
  |cons x xs ih=>
    have hx:=hxs x (by simp)
    have hr:∀i∈xs,i≤11:=fun i hi=>hxs i (List.mem_cons_of_mem _ hi)
    simp only [ev,List.length_cons,List.map_cons,List.sum_cons,power]
    rw [hX x hx,ih hr,L.assoc A (power L D (wt x)) _,←L.assoc (power L D (wt x)) (power L A xs.length) _,
      power_commute L hAD.symm, L.assoc (power L A xs.length) (power L D (wt x)) _,
      ←power_add,←L.assoc]

theorem mass_only (X:Nat→G)(h:Relations L X)(xs ys:List Nat)
    (hx:∀i∈xs,i≤11)(hy:∀i∈ys,i≤11)(hlen:xs.length=ys.length)
    (hwt:(xs.map wt).sum%9=(ys.map wt).sum%9):
    ev L X xs=ev L X ys:=by
  obtain ⟨A,D,hAD,hD9,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11⟩:=rigid L X h
  have hX:∀i,i≤11→X i=A⋆power L D (wt i):=by
    intro i hi
    rcases (show i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8∨i=9∨i=10∨i=11 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact e1 | exact e2 | exact e3 | exact e4 | exact e5 | exact e6 | exact e7 | exact e8 |
      (change X _=A⋆power L D 0;simpa only [power,L.mul_one] using (by assumption:X _=A))
  rw [eval_letter_form L X A D hAD hX xs hx,eval_letter_form L X A D hAD hX ys hy,
    hlen,power_nine_period L hD9 ((xs.map wt).sum),power_nine_period L hD9 ((ys.map wt).sum),hwt]

/-- Even without commutativity assumptions on G, no return-respecting
ordered product of the paired symbols distinguishes equal-width
words with equal ordinary modulo-nine mass. -/
theorem mass_only_of_respects (X:Nat→G)(H:Respects L X)(xs ys:List Nat)
    (hx:∀i∈xs,i≤11)(hy:∀i∈ys,i≤11)(hlen:xs.length=ys.length)
    (hwt:(xs.map wt).sum%9=(ys.map wt).sum%9):
    ev L X xs=ev L X ys:=
  mass_only L X (relations_of_respects L X H) xs ys hx hy hlen hwt

#print axioms mass_only_of_respects

#print axioms rigid
end
end Fusion196.GrowthGroupRigidity
