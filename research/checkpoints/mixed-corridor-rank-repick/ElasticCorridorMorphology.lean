import ElasticCorridorRepick
namespace Fusion196.CorridorRankRepick.Elastic
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.DerivativeAmplitudeReset
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 500000

/-- Fixed signed quotient morphology: no coefficient grows with block precision. -/
def zEval (x:Int) : List Int→Int
  | []=>0
  | a::xs=>a+x*zEval x xs
def zAdd : List Int→List Int→List Int
  | [],ys=>ys
  | xs,[]=>xs
  | a::xs,b::ys=>(a+b)::zAdd xs ys
def zNeg (xs:List Int) := xs.map (fun a=> -a)

theorem zEval_add (x:Int) (xs ys:List Int) :
    zEval x (zAdd xs ys)=zEval x xs+zEval x ys := by
  induction xs generalizing ys with
  | nil=>simp [zAdd,zEval]
  | cons a xs ih=>
    cases ys with
    | nil=>simp [zAdd,zEval]
    | cons b ys=>
      simp only [zAdd,zEval,ih,Int.mul_add]
      ac_rfl
theorem zEval_neg (x:Int) (xs:List Int) :
    zEval x (zNeg xs)= -zEval x xs := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    change -a+x*zEval x (zNeg xs)= -(a+x*zEval x xs)
    rw [ih,Int.mul_neg,Int.neg_add]
theorem zEval_shift (x:Int) (xs:List Int) :
    zEval x (0::xs)=x*zEval x xs := by simp [zEval]

def zConst (xs:List Slice) : List Int :=
  xs.map fun (b,c)=> if b then (c:Int)-1000 else c
def zFlag (xs:List Slice) : List Int :=
  xs.map fun (b,_)=> if b then 1 else 0

theorem cast_pack (r:Nat) (b:Bool) (c:Nat) :
    ((1000*stockVal r b+c:Nat):Int)=
       (if b then (c:Int)-1000 else c)+(X r:Int)*(if b then 1 else 0) := by
  cases b
  · rw [pack_false]
    simp
  · change ((1000*(V r-1)+c:Nat):Int)=(c:Int)-1000+(X r:Int)*1
    rw [Nat.mul_sub,Nat.mul_one,←x_eq,Int.ofNat_add,Int.ofNat_sub (x_large r)]
    simp only [Int.mul_one]
    omega

theorem cast_evaluate (r:Nat) (xs:List Slice) :
    (ev (X r) (pack r xs):Int)=zEval (X r) (zConst xs)+(X r:Int)*zEval (X r) (zFlag xs) := by
  induction xs with
  | nil=>simp [pack,ev,zConst,zFlag,zEval]
  | cons a xs ih=>
    obtain ⟨b,c⟩:=a
    change ((1000*stockVal r b+c+X r*ev (X r) (pack r xs):Nat):Int)=_
    rw [Int.ofNat_add,Int.ofNat_mul,cast_pack,ih]
    change _=((if b then (c:Int)-1000 else c)+(X r:Int)*zEval (X r) (zConst xs))+
      (X r:Int)*((if b then 1 else 0)+(X r:Int)*zEval (X r) (zFlag xs))
    simp only [Int.mul_add]
    ac_rfl

def polynomialP : List Int := [66,-171,0,940,370,66,-176,0,-67,176,-940,-170,0,940,170,66,-176,0,-67,176,-940,-170,0,-60,171,66,-176,0,-67,176,60,-171,0,-566,776,66,-76,0,-66,176,566,-776,0,434,775,66,-76,0,-66,176,-434,-775,0,434,775,66,-76,0,-66,176,-436,-775,0,-566,176,0]
def polynomialQ : List Int := [-66,171,-66,-769,-436,-835,-260,-835,-193,-1011,747,-841,747,-1781,577,-1847,753,-1847,820,-2023,1760,-1853,1760,-1793,1589,-1859,1765,-1859,1832,-2035,1772,-1864,1772,-1298,996,-1364,1072,-1364,1138,-1540,572,-764,572,-1198,-203,-1264,-127,-1264,-61,-1440,373,-665,373,-1099,-402,-1165,-326,-1165,-260,-1341,176,-566,176,0]
def augmented : List Slice := newSlices++[(false,175)]
theorem aug_pack (r:Nat) : pack r augmented=pack r newSlices++[175] := by
  simp [pack,augmented,stockVal]
theorem polyP_eq : polynomialP=zAdd (zConst augmented) (0::zFlag augmented) := by decide +kernel
theorem polyQ_eq : polynomialP=zAdd (0::0::polynomialQ) (zNeg polynomialQ) := by decide +kernel

theorem quotient_polynomial (r:Nat) :
    (num (newWord r):Int)=((X r:Int)*(X r:Int)-1)*zEval (X r) polynomialQ := by
  rw [newWord_eval,←aug_pack,cast_evaluate]
  have hP : zEval (X r) polynomialP=zEval (X r) (zConst augmented)+(X r:Int)*zEval (X r) (zFlag augmented) := by
    rw [polyP_eq,zEval_add,zEval_shift]
  rw [←hP,polyQ_eq,zEval_add,zEval_shift,zEval_shift,zEval_neg,Int.sub_mul,Int.one_mul]
  rw [Int.sub_eq_add_neg]
  ac_rfl

#print axioms quotient_polynomial


/-- The shared successor is itself safe: leading digit 8, units 7.
This guards the entire finite common-future packet, not an additional clock. -/
theorem elastic_common_next_safe (r n : Nat) :
    ¬Palindrome (step (num (word r (p7 r) n))) := by
  let w:=(word r (p7 r) n)
  let a:=uniform r (vals (p7 r) n)
  let h:=width a
  let T:=10^h
  let y:=step (num w)
  have hT:0<T:=Nat.pow_pos (by decide)
  have ha : Bounded a := uniform_bound _ _ (vals_bound r n (p7 r) (cells7 r))
  have hnum:num w=num a+175*T := by
    change num (a++cap 3 175)=num a+175*T
    rw [num_append,cap_num _ _ (by decide),scale_eq]
    change num a+T*175=_
    rw [Nat.mul_comm T]
  have hlow:num a<T := num_lt _ ha
  let tail:=uniform r ((X r-176)::(reps (p7 r).mid n++(p7 r).hi))++cap 3 175
  have hw:w=(sz r,66)::tail := rfl
  have ht:Bounded tail := by
    have hh:=bound7 r n
    rw [←show w=word r (p7 r) n by rfl,hw] at hh
    exact hh.2
  have he:width tail+r=h := by
    have hf:width w=h+3 := by
      change width (a++cap 3 175)=h+3
      rw [width_append,cap_width]
    rw [hw] at hf
    change sz r+width tail=h+3 at hf
    unfold sz at hf
    omega
  have hb:backwards tail<10^(width tail) := by
    rw [←padded_num _ ht]
    exact paddedReverse_lt _ _
  have htel:10^(width tail)≤T := by
    change 10^(width tail)≤10^h
    rw [←he,Nat.pow_add]
    have hv:=v_pos r
    exact Nat.le_mul_of_pos_right _ hv
  have hback:backwards w=backwards tail+660*T := by
    rw [hw]
    change backwards tail+scale tail*paddedReverse (sz r) 66=_
    rw [rev_small _ _ (by decide),show paddedReverse 3 66=660 by decide +kernel,scale_eq]
    have heq:10^(width tail)*V r=T := by
      change 10^(width tail)*10^r=10^h
      rw [←Nat.pow_add,he]
    calc
      _=backwards tail+660*(10^(width tail)*V r) := by ac_rfl
      _=_ := by rw [heq]
  have hy:y=num a+175*T+(backwards tail+660*T) := by
    change step (num w)=_
    rw [step,actual_reverse _ (bound7 r n) (full7 r n),hnum,hback]
  have hylo:800*T≤y := by omega
  have hyhi:y<900*T := by omega
  let H:=100*T
  let l:=y-8*H
  have hyl:y=l+H*8 := by
    unfold l H
    omega
  have hl:l<H := by unfold l H; omega
  have hpH:H=10^(h+2) := by
    change 100*10^h=10^(h+2)
    rw [Nat.pow_add,show 10^2=100 by decide,Nat.mul_comm]
  have hnlo:10^((h+2+1)-1)≤y := by
    rw [show h+2+1-1=h+2 by omega,←hpH]
    unfold H
    omega
  have hnhi:y<10^(h+2+1) := by
    rw [Nat.pow_succ,←hpH]
    unfold H
    omega
  have hre:reverse10 y=paddedReverse (h+2+1) y :=
    reverse_canonical _ _ (by omega) hnlo hnhi
  rw [hyl, hpH, reverse_blocks (h+2) 1 l 8 (by simpa only [←hpH] using hl) (by decide)] at hre
  rw [show paddedReverse 1 8=8 by decide +kernel,show 10^1=10 by decide] at hre
  -- The last digit of the authentic common successor is seven.
  have hyu:y%10=7 := by
    change step (num w)%10=7
    rw [step,actual_reverse _ (bound7 r n) (full7 r n)]
    have hmod:num w%100=66 := mod7 r n
    have hmod10:num w%10=6 := by
      have heq:=congrArg (fun z:Nat=>z%10) hmod
      change num w%100%10=66%10 at heq
      rwa [Nat.mod_mod_of_dvd _ (by decide : 10∣100)] at heq
    have hrev10:backwards w%10=1 := by
      change backwards (word r (p7 r) n)%10=1
      rw [word_back _ _ _ (by change 175<10^3;decide)]
      change (paddedReverse 3 175+1000*ev (X r) (revs r (vals (p7 r) n)))%10=1
      rw [show paddedReverse 3 175=571 by decide +kernel,Nat.add_mod,Nat.mul_mod]
      simp
    rw [Nat.add_mod,hmod10,hrev10]
  rw [←hpH,←hyl] at hre
  intro hpal
  change reverse10 y=y at hpal
  rw [←hpal,hre,Nat.add_mod,Nat.mul_mod] at hyu
  simp at hyu

#print axioms elastic_common_next_safe

end Fusion196.CorridorRankRepick.Elastic
