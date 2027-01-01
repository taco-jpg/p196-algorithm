import FactorSkipRaw
namespace Fusion196.AdjacentWidthAlias
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily DecimalDigits Lychrel196
open Fusion196.FactorSkipRaw (lv lv_append lv_ofFn)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

def expand (w:Word):List Nat:=w.pairs++w.center.toList++w.pairs.reverse
def wid (w:Word):Nat:=(expand w).length
def fv (w:Word):Int:=Int.ofNat (lv (expand w))
def wrap (x:Nat)(w:Word):Word:=⟨x::w.pairs,w.center⟩

theorem expand_wrap (x:Nat)(w:Word):expand (wrap x w)=[x]++expand w++[x]:=by
  simp [expand,wrap,List.reverse_cons,List.append_assoc]
theorem wid_wrap (x:Nat)(w:Word):wid (wrap x w)=wid w+2:=by
  simp [wid,expand_wrap]
theorem fv_wrap (x:Nat)(w:Word):
    fv (wrap x w)=Int.ofNat x*((10:Int)^(wid w+1)+1)+10*fv w:=by
  unfold fv
  rw [expand_wrap,lv_append,lv_append]
  simp only [List.length_append,List.length_singleton,lv,Nat.mul_zero,Nat.add_zero,Nat.pow_one,Int.ofNat_add,Int.ofNat_mul,Int.natCast_pow]
  have hW:(expand w).length=wid w:=rfl
  rw [hW,Nat.add_comm 1]
  simp only [Int.mul_add,Int.mul_one]
  simp only [Int.ofNat_eq_coe,Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
  simp [Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm]

structure AState where
  a:Int
  b:Int
  v:Int
  deriving DecidableEq,Repr

inductive Alias:AState→Word→Word→Prop
  | oddEnd (s:AState)(c:Nat)(hc:Int.ofNat c=9*s.v-2*s.a):
      Alias s ⟨[],some c⟩ ⟨[],none⟩
  | evenEnd (s:AState)(u:Int)(x c:Nat)
      (hx:Int.ofNat x=9*s.v-u-s.a)(hc:Int.ofNat c=9*s.v-11*u):
      Alias s ⟨[x],none⟩ ⟨[],some c⟩
  | cons (s t:AState)(x y:Nat)(w z:Word)
      (hv:t.v=s.v+t.b-t.a)
      (hx:Int.ofNat x=9*s.v-t.b-s.a)
      (hy:Int.ofNat y=9*s.v-t.b-10*t.a)
      (h:Alias t w z):Alias s (wrap x w) (wrap y z)

theorem alias_width {s:AState}{w z:Word}(h:Alias s w z):wid w=wid z+1:=by
  induction h with
  | oddEnd=>rfl
  | evenEnd=>rfl
  | cons s t x y w z hv hx hy h ih=>
    rw [wid_wrap,wid_wrap,ih]

theorem alias_value {s:AState}{w z:Word}(h:Alias s w z):
    fv w-fv z=(9*s.v-s.a)*(10:Int)^wid z-s.a:=by
  induction h with
  | oddEnd s c hc=>
    simpa [fv,wid,expand,lv,show 9*s.v-s.a-s.a=9*s.v-2*s.a by omega] using hc
  | evenEnd s u x c hx hc=>
    change Int.ofNat (x+10*x)-Int.ofNat c=(9*s.v-s.a)*10-s.a
    simp only [Int.ofNat_eq_coe,Int.natCast_add,Int.natCast_mul] at hx hc ⊢
    omega
  | cons s t x y w z hv hx hy h ih=>
    rw [fv_wrap,fv_wrap,wid_wrap,alias_width h]
    have hx1:Int.ofNat x-Int.ofNat y=10*t.a-s.a:=by omega
    have hx2:10*Int.ofNat x-Int.ofNat y+9*t.v-t.a=90*s.v-10*s.a:=by omega
    rw [show wid z+1+1=wid z+2 by omega,Int.pow_succ _ (wid z+1)]
    let P:=(10:Int)^(wid z+1)
    have hP:P=10*(10:Int)^wid z:=by unfold P;rw [Int.pow_succ,Int.mul_comm]
    have hD:10*(fv w-fv z)=(9*t.v-t.a)*P-10*t.a:=by
      rw [ih,hP,Int.mul_sub]
      simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    change Int.ofNat x*(P*10+1)+10*fv w-(Int.ofNat y*(P+1)+10*fv z)=
      (9*s.v-s.a)*(P*10)-s.a
    calc
      _ = (10*Int.ofNat x-Int.ofNat y)*P+(Int.ofNat x-Int.ofNat y)+10*(fv w-fv z):=by
        simp only [Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
        omega
      _ = (10*Int.ofNat x-Int.ofNat y+9*t.v-t.a)*P+(Int.ofNat x-Int.ofNat y)-10*t.a:=by
        rw [hD]
        simp only [Int.add_mul,Int.sub_mul]
        omega
      _ = (90*s.v-10*s.a)*P-s.a:=by rw [hx2,hx1];omega
      _ = _ := by
        simp only [Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
        rw [show (9:Int)*(10*P)=90*P by change 9*(10*P)=(9*10)*P;rw [Int.mul_assoc]]

theorem real_full {n:Nat}{w:Word}(h:Realizes n w):
    ∃ L d,Canonical n d L ∧ List.ofFn (fun i:Fin L=>columnSum d L i.val)=expand w:=by
  obtain ⟨L,d,hcan,hfold⟩:=h
  refine ⟨L,d,hcan,?_⟩
  have hp:=congrArg Word.pairs hfold
  have hc:=congrArg Word.center hfold
  have hm:L/2=w.pairs.length:=by simpa [foldPrefix] using congrArg List.length hp
  have hmid:w.center.toList=if L%2=0 then [] else [columnSum d L (L/2)]:=by
    rw [←hc]
    change (inputCenter L (columnSum d L)).toList=_
    unfold inputCenter
    split <;> rfl
  have hlm:w.center.toList.length=L%2:=by
    by_cases e:L%2=0
    · simp [hmid,e]
    · simp [hmid,e];omega
  have hlen:L=2*w.pairs.length+w.center.toList.length:=by omega
  have hfull:(expand w).length=L:=by simp [expand];omega
  apply List.ext_getElem?
  intro i
  by_cases hi:i<L
  · rw [List.getElem?_ofFn,dif_pos hi]
    by_cases ho:i<L/2
    · have e:=congrArg (fun x:List Nat=>x[i]?) hp
      rw [foldPrefix] at e
      simp only [List.getElem?_ofFn,ho,dif_pos] at e
      unfold expand
      rw [List.getElem?_append_left (by simp;omega),List.getElem?_append_left (by omega)]
      exact e
    · by_cases he:i<L/2+w.center.toList.length
      · have e:L%2=1:=by omega
        have hi0:i=L/2:=by omega
        subst i
        unfold expand
        rw [List.getElem?_append_left (by simp;omega),List.getElem?_append_right (by omega)]
        rw [hmid,if_neg (by omega),show L/2-w.pairs.length=0 by omega]
        rfl
      · have hi':L-1-i<L/2:=by omega
        have e:=congrArg (fun x:List Nat=>x[L-1-i]?) hp
        rw [foldPrefix] at e
        simp only [List.getElem?_ofFn,hi',dif_pos] at e
        rw [columnSum_symmetric d L i hi]
        unfold expand
        rw [List.getElem?_append_right (by simp;omega),List.getElem?_reverse (by simp;omega)]
        have heq:w.pairs.length-1-(i-(w.pairs++w.center.toList).length)=L-1-i:=by simp;omega
        rw [heq]
        exact e
  · rw [List.getElem?_ofFn,dif_neg hi,List.getElem?_eq_none (by omega)]

theorem real_fv {n:Nat}{w:Word}(h:Realizes n w):Int.ofNat (step n)=fv w:=by
  obtain ⟨L,d,hd,he⟩:=real_full h
  have hstep:step n=value (columnSum d L) L:=by
    rw [←hd.2.2.2,Lychrel196.step,reverse10_value d L hd.2.1 (Or.inr hd.2.2.1)]
    exact (value_add d (reflected d L) L).symm
  rw [←lv_ofFn,he] at hstep
  simp [fv,hstep]

theorem numeric_alias {n m:Nat}{w z:Word}
    (hn:Realizes n w)(hm:Realizes m z)(h:Alias ⟨0,0,0⟩ w z):
    step n=step m:=by
  have hv:=alias_value h
  simp at hv
  rw [←real_fv hn,←real_fv hm] at hv
  simp only [Int.ofNat_eq_coe] at hv
  omega

def s0:AState:=⟨-1,-1,0⟩
def s2:AState:=⟨-1,1,2⟩
def s7:AState:=⟨1,1,2⟩
def prepend (xs:List Nat)(w:Word):Word:=⟨xs++w.pairs,w.center⟩

theorem repeat_alias (s:AState)(x y k:Nat)
    (hV:s.b=s.a)(hx:Int.ofNat x=9*s.v-s.b-s.a)
    (hy:Int.ofNat y=9*s.v-s.b-10*s.a)
    {w z:Word}(h:Alias s w z):
    Alias s (prepend (List.replicate k x) w) (prepend (List.replicate k y) z):=by
  induction k with
  | zero=>simpa [prepend] using h
  | succ k ih=>
    have hw:Alias s (wrap x (prepend (List.replicate k x) w)) (wrap y (prepend (List.replicate k y) z)):=
      Alias.cons s s x y _ _ (by omega) hx hy ih
    simpa [prepend,wrap,List.replicate_succ] using hw

def scalarLong (u v:Nat):Word:=⟨[1]++List.replicate (u+1) 2++[0,18]++List.replicate (v+1) 16,some 16⟩
def scalarShort (u v:Nat):Word:=⟨[11]++List.replicate (u+1) 11++[9,7]++List.replicate (v+1) 7,none⟩

theorem complementary_scalar_alias (u v:Nat):Alias ⟨0,0,0⟩ (scalarLong u v) (scalarShort u v):=by
  have hT:Alias s7 ⟨[],some 16⟩ ⟨[],none⟩:=Alias.oddEnd _ _ (by decide)
  have hV:=repeat_alias s7 16 7 (v+1) (by decide) (by decide) (by decide) hT
  have h2:=Alias.cons s2 s7 18 7 _ _ (by decide) (by decide) (by decide) hV
  have h1:=Alias.cons s0 s2 0 9 _ _ (by decide) (by decide) (by decide) h2
  have hU:=repeat_alias s0 2 11 (u+1) (by decide) (by decide) (by decide) h1
  have hH:=Alias.cons ⟨0,0,0⟩ s0 1 11 _ _ (by decide) (by decide) (by decide) hU
  simpa [scalarLong,scalarShort,wrap,prepend,List.replicate_succ,List.append_assoc] using hH

theorem complementary_scalar_numeric (u v n m:Nat)
    (hn:Realizes n (scalarLong u v))(hm:Realizes m (scalarShort u v)):
    step n=step m:=numeric_alias hn hm (complementary_scalar_alias u v)

#print axioms complementary_scalar_alias
#print axioms complementary_scalar_numeric
#print axioms real_full
#print axioms real_fv
#print axioms numeric_alias
#print axioms alias_width
#print axioms alias_value
end Fusion196.AdjacentWidthAlias
