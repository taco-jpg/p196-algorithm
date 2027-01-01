import SingletonRelay
namespace Fusion196.PairedMarkerUniversalDefect
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (decode check_sound repSum)
set_option autoImplicit false
set_option warningAsError true

def w0 (u v : Nat) : Word :=
 ⟨[4,14,14] ++ List.replicate u 9 ++ [4,4] ++ List.replicate (v+1) 9, none⟩
def w1 (u v : Nat) : Word :=
 ⟨List.replicate (u+4) 9 ++ [8] ++ List.replicate (v+1) 18, none⟩
def w2 (u v : Nat) : Word :=
 ⟨List.replicate (u+4) 18 ++ [17,17] ++ List.replicate v 18, none⟩

theorem repCopies (a n : Nat) : copies [a] n = List.replicate n a := by
 induction n with
 | zero => rfl
 | succ n ih => simp [copies,ih,List.replicate_succ]

theorem ep0 : Walk (initial 0) (decode 0 20) [4,14,14] [9,9,9] :=
 check_sound _ _ _ _ (([10,30,20] : List Nat).map (decode 0)) (by decide +kernel)
theorem el0 : Walk (decode 0 20) (decode 0 20) [9] [9] :=
 check_sound _ _ _ _ (([20] : List Nat).map (decode 0)) (by decide +kernel)
theorem ec0 : Walk (decode 0 20) (decode 0 0) [4,4] [9,8] :=
 check_sound _ _ _ _ (([0,0] : List Nat).map (decode 0)) (by decide +kernel)
theorem er0 : Walk (decode 0 0) (decode 0 0) [9] [18] :=
 check_sound _ _ _ _ (([0] : List Nat).map (decode 0)) (by decide +kernel)

theorem path0 (u v : Nat) : Walk (initial 0) (decode 0 0) (w0 u v).pairs (w1 u v).pairs := by
 have h := appendWalk (appendWalk (appendWalk ep0 (repeatWalk el0 u)) ec0) (repeatWalk er0 (v+1))
 simp only [repCopies] at h
 have hr : [9,9,9] ++ List.replicate u 9 ++ [9,8] = List.replicate (u+4) 9 ++ [8] := by
  change List.replicate 3 9 ++ List.replicate u 9 ++ (List.replicate 1 9 ++ [8]) = _
  simp only [List.append_assoc,←repSum]
  rw [←List.append_assoc,←repSum,show 3+u+1=u+4 by omega]
 simpa only [w0,w1,←List.append_assoc,hr] using h

theorem step0 (u v : Nat) : CompleteStep (w0 u v) (w1 u v) := by
 refine ⟨0,decode 0 0,(w1 u v).pairs,by decide,path0 u v,?_,?_,?_⟩
 · change Terminal (decode 0 0) none
   decide +kernel
 · simp only [w0]
   have h : terminalExtra (decode 0 0) none = none := by decide +kernel
   simp [h]
 · change terminalCenter (decode 0 0) none = none
   decide +kernel

theorem ep1 : Walk (initial 0) (decode 0 0) [9] [18] :=
 check_sound _ _ _ _ (([0] : List Nat).map (decode 0)) (by decide +kernel)
theorem el1 : Walk (decode 0 0) (decode 0 0) [9] [18] :=
 check_sound _ _ _ _ (([0] : List Nat).map (decode 0)) (by decide +kernel)
theorem ec1 : Walk (decode 0 0) (decode 0 30) [8,18] [17,17] :=
 check_sound _ _ _ _ (([10,30] : List Nat).map (decode 0)) (by decide +kernel)
theorem er1 : Walk (decode 0 30) (decode 0 30) [18] [18] :=
 check_sound _ _ _ _ (([30] : List Nat).map (decode 0)) (by decide +kernel)

theorem path1 (u v : Nat) : Walk (initial 0) (decode 0 30) (w1 u v).pairs (w2 u v).pairs := by
 have h := appendWalk (appendWalk (appendWalk ep1 (repeatWalk el1 (u+3))) ec1) (repeatWalk er1 v)
 simp only [repCopies] at h
 have h9 : [9] ++ List.replicate (u+3) 9 = List.replicate (u+4) 9 := by
  change List.replicate 1 9 ++ List.replicate (u+3) 9 = _
  rw [←repSum,show 1+(u+3)=u+4 by omega]
 have h18 : [18] ++ List.replicate (u+3) 18 = List.replicate (u+4) 18 := by
  change List.replicate 1 18 ++ List.replicate (u+3) 18 = _
  rw [←repSum,show 1+(u+3)=u+4 by omega]
 have hh : [8,18] ++ List.replicate v 18 = [8] ++ List.replicate (v+1) 18 := by
  simp [List.replicate_succ]
 simpa only [w1,w2,h9,h18,hh,List.append_assoc] using h

theorem step1 (u v : Nat) : CompleteStep (w1 u v) (w2 u v) := by
 refine ⟨0,decode 0 30,(w2 u v).pairs,by decide,path1 u v,?_,?_,?_⟩
 · change Terminal (decode 0 30) none
   decide +kernel
 · simp only [w1]
   have h : terminalExtra (decode 0 30) none = none := by decide +kernel
   simp [h]
 · change terminalCenter (decode 0 30) none = none
   decide +kernel

theorem safe0 (u v : Nat) : ∃q,q∈(w0 u v).pairs ∧ 9<q ∧ q≠11 := by
 exact ⟨14,by simp [w0],by decide,by decide⟩
theorem safe1 (u v : Nat) : ∃q,q∈(w1 u v).pairs ∧ 9<q ∧ q≠11 := by
 exact ⟨18,by simp [w1,List.replicate_succ],by decide,by decide⟩
theorem safe2 (u v : Nat) : ∃q,q∈(w2 u v).pairs ∧ 9<q ∧ q≠11 := by
 exact ⟨17,by simp [w2],by decide,by decide⟩

#print axioms step0
#print axioms step1
#print axioms safe0
#print axioms safe1
#print axioms safe2
open DecimalDigits FoldedDecimal

def rawValue : List Nat → Nat
 | [] => 0
 | x::xs => x+10*rawValue xs

theorem rawValue_original (xs : List Nat) :
 rawValue xs = value (fun i=>xs.getD i 0) xs.length := by
 induction xs with
 | nil => rfl
 | cons x xs ih => rw [rawValue,List.length_cons,value_shift,ih] <;> rfl

theorem rawValue_append (x y : List Nat) :
 rawValue (x++y)=rawValue x+10^x.length*rawValue y := by
 induction x with
 | nil => simp [rawValue]
 | cons a x ih =>
   simp only [List.cons_append,List.length_cons,rawValue,ih,Nat.pow_succ,Nat.mul_add]
   ac_rfl

theorem rawValue_nine (n : Nat) : rawValue (List.replicate n 9)+1=10^n := by
 induction n with
 | zero => rfl
 | succ n ih =>
   simp only [List.replicate_succ,rawValue,Nat.pow_succ]
   omega

theorem rawValue_eighteen (n : Nat) : rawValue (List.replicate n 18)+2=2*10^n := by
 induction n with
 | zero => rfl
 | succ n ih =>
   simp only [List.replicate_succ,rawValue,Nat.pow_succ]
   omega

def mid (b : Nat) : List Nat := [8]++List.replicate (2*b) 18++[8]

theorem midLength (b : Nat) : (mid b).length=2*b+2 := by
 simp [mid,List.length_append,List.length_replicate] <;> omega

theorem midValue (b : Nat) : rawValue (mid b)+12=10^(2*b+2) := by
 unfold mid
 simp only [List.append_assoc]
 rw [rawValue_append,show rawValue [8]=8 by decide,show ([8]:List Nat).length=1 by decide]
 rw [rawValue_append,List.length_replicate,show rawValue [8]=8 by decide]
 have h := rawValue_eighteen (2*b)
 rw [Nat.pow_add]
 omega

def fullRaw (u v : Nat) : List Nat := (w1 u v).pairs++(w1 u v).pairs.reverse

theorem fullRawShape (u v : Nat) :
 fullRaw u v = List.replicate (u+4) 9 ++ mid (v+1) ++ List.replicate (u+4) 9 := by
 simp only [fullRaw,w1,List.reverse_append,List.reverse_replicate,List.reverse_cons,List.reverse_nil, List.nil_append, mid,List.append_assoc,Fusion196.SingletonRelay.repJoin]
 rw [show v+1+(v+1)=2*(v+1) by omega]

theorem fullRawLength (u v : Nat) : (fullRaw u v).length=2*(u+v+6) := by
 simp only [fullRawShape,List.length_append,List.length_replicate,midLength]
 omega

theorem fullAdd (a b : Nat) :
 rawValue (List.replicate a 9++mid b++List.replicate a 9)+11*10^a+1=10^(2*(a+b+1)) := by
 simp only [List.append_assoc,rawValue_append,List.length_replicate,midLength]
 let P := rawValue (List.replicate a 9)
 let M := rawValue (mid b)
 have hp : P+1=10^a := rawValue_nine a
 have hm : M+12=10^(2*b+2) := midValue b
 change P+10^a*(M+10^(2*b+2)*P)+11*10^a+1=_
 calc
  P+10^a*(M+10^(2*b+2)*P)+11*10^a+1
      = (P+1)+10^a*(M+11+10^(2*b+2)*P) := by simp only [Nat.mul_add]; ac_rfl
  _ = 10^a*(M+12+10^(2*b+2)*P) := by rw [hp]; simp only [Nat.mul_add]; omega
  _ = 10^a*(10^(2*b+2)*(P+1)) := by rw [hm, Nat.mul_add (10^(2*b+2)) P 1, Nat.mul_one]; ac_rfl
  _ = 10^(2*(a+b+1)) := by rw [hp,←Nat.pow_add,←Nat.pow_add]; congr 1; omega

theorem fullRawValue (u v : Nat) :
 rawValue (fullRaw u v)+11*10^(u+4)+1=10^(2*(u+v+6)) := by
 rw [fullRawShape]
 have h := fullAdd (u+4) (v+1)
 rw [show 2*(u+4+(v+1)+1)=2*(u+v+6) by omega] at h
 exact h

theorem final_numeric (u v n L : Nat) (d : Nat → Nat)
    (hcan : Canonical n d L) (hL : L=2*(u+v+6))
    (hrep : ∀i,i<L→columnSum d L i=(fullRaw u v).getD i 0) :
    Lychrel196.step n=10^(2*(u+v+6))-11*10^(u+4)-1 := by
 rw [step_eq_word_value n d (fun i=>(fullRaw u v).getD i 0) L hcan hrep]
 have hlen : (fullRaw u v).length=L := by rw [fullRawLength,hL]
 rw [←hlen,←rawValue_original]
 have h:=fullRawValue u v
 omega

#print axioms fullRawShape
#print axioms fullRawValue
#print axioms final_numeric

end Fusion196.PairedMarkerUniversalDefect
