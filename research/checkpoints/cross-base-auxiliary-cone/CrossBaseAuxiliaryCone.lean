import P196.Foundations.LychrelDigitSums
namespace Fusion196.CrossBaseAuxiliaryCone
set_option autoImplicit false
set_option warningAsError true
def adjacent : List Int → List Int
  | a::b::xs => (a+b)::adjacent (b::xs)
  | _ => []
def F (xs force : List Int):List Int:=List.zipWith (·+·) (xs.map (2*·)) force
def G (xs force : List Int):List Int:=List.zipWith (·+·) (adjacent xs) force
def run : List Int → List (Bool×List Int) → List Int
  | xs,[]=>xs
  | xs,(grow,force)::rest=>run (if grow then G xs force else F xs force) rest
def forceX : List (Bool×List Int) :=
  [(false,[4,4,4,4,4,4,8]),(true,[4,4,4,4,4,0]),(false,[4,4,4,4,4,8]),(true,[4,4,4,4,0]),(false,[4,4,4,4,8]),(true,[4,4,4,0]),(false,[4,4,4,8]),(true,[4,4,4]),(false,[4,4,4]),(true,[4,4]),(false,[4,4]),(true,[4])]
def forceY : List (Bool×List Int) :=
  [(false,[4,4,4,4,4,4,0]),(true,[4,4,4,4,4,8]),(false,[4,4,4,4,4,0]),(true,[4,4,4,4,8]),(false,[4,4,4,4,0]),(true,[4,4,4,8]),(false,[4,4,4,0]),(true,[4,4,4]),(false,[4,4,4]),(true,[4,4]),(false,[4,4]),(true,[4])]
theorem Fdiff (a b cin cout:Int):
    (2*a+cin-6*cout)-(2*b+cin-10*cout)=2*(a-b)+4*cout:=by omega
theorem Gdiff (a a' b b' cin cout:Int):
    (a+a'+cin-6*cout)-(b+b'+cin-10*cout)=(a-b)+(a'-b')+4*cout:=by omega
theorem x_value (a b c d e f g : Int):
  run [a,b,c,d,e,f,g] forceX=[64*(a+6*b+15*c+20*d+15*e+6*f+g)+16396]:=by
  simp [run,F,G,adjacent,forceX]
  omega
theorem y_value (a b c d e f g : Int):
  run [a,b,c,d,e,f,g] forceY=[64*(a+6*b+15*c+20*d+15*e+6*f+g)+16364]:=by
  simp [run,F,G,adjacent,forceY]
  omega
theorem x_impossible (a b c d e f g q:Int)(h0:0≤q)(h18:q≤18)
    (h:run [a,b,c,d,e,f,g] forceX=[5-q]):False:=by
  have h' := x_value a b c d e f g
  rw [h] at h'
  simp only [List.cons.injEq, and_true] at h'
  omega
theorem y_impossible (a b c d e f g q:Int)(h0:0≤q)(h18:q≤18)
    (h:run [a,b,c,d,e,f,g] forceY=[5-q]):False:=by
  have h' := y_value a b c d e f g
  rw [h] at h'
  simp only [List.cons.injEq, and_true] at h'
  omega

def mid6 : List Nat := [5,1,2,0,5,3,3,3,3,1,1,1,4,0,1,2,0,3,1,4,0,2,3,3,3,3,4,5,5,0,3,3,4,5,4,4,4,5,0,4,5,1,1,1,1,4,3,0,3,0,3,0,3,4,0,2,1,0,5,4,1,0,4,3,5,0,4,2,4,1,5,5,3,3,4,3,3,1,5,4,1,3,1,1,1,0,3,2,2,1,3,3,3,3,5,0,1,1]
def seed6 (y:Bool)(m:Nat):List Nat :=
  (if y then [1,3,3,4,3]++List.replicate m 0++
      mid6.map (fun d=>5-d)++List.replicate m 5++[5,2,4,4,3]
    else [1,3,3,5,3,5]++List.replicate m 5++mid6++
      List.replicate m 0++[0,0,3,4,4,3]).reverse
def normalize6 : List Nat→Nat→List Nat×List Nat×Nat
  | [],c=>([],[],c)
  | a::as,c=>
    let z:=a+c
    let (d,cs,g):=normalize6 as (z/6)
    (z%6::d,z/6::cs,g)
def collect : Nat→Nat→Nat→List Nat→List (Bool×List Int)
  | 0,_,_,_=>[]
  | t+1,l,h,ds=>
    let q:=List.zipWith (·+·) ds ds.reverse
    let (dn,cs,g):=normalize6 q 0
    let l':=l+g
    let force:=(List.range (h+1-l')).map (fun k=>
      let i:=k+l'
      (4: Int)*(Int.ofNat (cs.getD i 0)+
        Int.ofNat (cs.getD (if g=1 then q.length-i else q.length-1-i) 0)))
    (g=1,force)::collect t l' h (if g=1 then dn++[1] else dn)
def data (y:Bool)(m:Nat):List (Bool×List Int):=
  let ds:=seed6 y m
  let hi:=(ds.length+6)/2-52
  collect 12 (hi-6) hi ds
set_option maxRecDepth 100000 in
theorem actual_data_x12:data false 12=forceX:=by decide +kernel
set_option maxRecDepth 100000 in
theorem actual_data_y12:data true 12=forceY:=by decide +kernel
set_option maxRecDepth 100000 in
theorem actual_data_x40:data false 40=forceX:=by decide +kernel
set_option maxRecDepth 100000 in
theorem actual_data_y40:data true 40=forceY:=by decide +kernel

#print axioms actual_data_x12
#print axioms actual_data_y12
#print axioms actual_data_x40
#print axioms actual_data_y40
#print axioms x_impossible
#print axioms y_impossible
end Fusion196.CrossBaseAuxiliaryCone
