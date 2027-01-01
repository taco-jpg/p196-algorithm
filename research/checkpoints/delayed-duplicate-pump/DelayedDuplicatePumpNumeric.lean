import DelayedDuplicatePump
namespace Fusion196.DelayedDuplicatePumpNumeric
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (repSum)
open Fusion196.DelayedDuplicatePump
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem copiesNines (k:Nat):
    copies (List.replicate 14 9) k=List.replicate (14*k) 9:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [copies,ih,←repSum];congr 1;omega

theorem penultimate (k:Nat):
    DelayedDuplicatePump.row 6 k=⟨[8,10]++List.replicate (39+28*k) 9++[10,8],none⟩:=by
  change (⟨([8,10]++List.replicate 8 9)++copies (List.replicate 14 9) k++List.replicate 23 9++copies (List.replicate 14 9) k++(List.replicate 8 9++[10,8]),none⟩:Word)=_
  simp only [copiesNines,←List.append_assoc]
  simp only [List.append_assoc,Fusion196.SingletonRelay.repJoin]
  rw [show 8+14*k+23+14*k+8=39+28*k by omega] <;> rfl

def rawValue : List Nat→Nat
  | []=>0
  | x::xs=>x+10*rawValue xs

theorem rawValue_original (xs:List Nat):
    rawValue xs = value (fun i=>xs.getD i 0) xs.length:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>rw [rawValue,List.length_cons,value_shift,ih] <;> rfl

theorem rawValue_append (x y:List Nat):
    rawValue (x++y)=rawValue x+10^x.length*rawValue y:=by
  induction x with
  | nil=>simp [rawValue]
  | cons a x ih=>
    simp only [List.cons_append,List.length_cons,rawValue,ih,Nat.pow_succ,Nat.mul_add]
    ac_rfl

theorem rawValue_nines (n:Nat):
    rawValue (List.replicate n 9)+1=10^n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    simp only [List.replicate_succ,rawValue,Nat.pow_succ]
    omega

def block (n:Nat):List Nat:=[8,10]++List.replicate n 9++[10,8]

theorem blockLength (n:Nat): (block n).length=n+4:=by
  simp [block,List.length_append,List.length_replicate] <;> omega

theorem blockReverse (n:Nat): (block n).reverse=block n:=by
  simp [block,List.reverse_append,List.append_assoc]

theorem blockValue (n:Nat):rawValue (block n)=91*10^(n+2)+8:=by
  unfold block
  simp only [List.append_assoc]
  rw [rawValue_append,show rawValue [8,10]=108 by decide,
      show ([8,10]:List Nat).length=2 by decide]
  rw [rawValue_append,List.length_replicate,show rawValue [10,8]=90 by decide]
  have h:=rawValue_nines n
  rw [Nat.pow_add]
  omega

def fullRaw (k:Nat):List Nat:=(DelayedDuplicatePump.row 6 k).pairs++(DelayedDuplicatePump.row 6 k).pairs.reverse

theorem fullRawShape (k:Nat):
    fullRaw k=block (39+28*k)++block (39+28*k):=by
  unfold fullRaw
  rw [penultimate]
  change block (39+28*k)++(block (39+28*k)).reverse=_
  rw [blockReverse]

theorem fullRawLength (k:Nat):(fullRaw k).length=2*(43+28*k):=by
  rw [fullRawShape,List.length_append,blockLength]
  omega

theorem fullRawValue (k:Nat):
    rawValue (fullRaw k)=(91*10^(41+28*k)+8)*(10^(43+28*k)+1):=by
  rw [fullRawShape,rawValue_append,blockLength,blockValue]
  rw [show 39+28*k+2=41+28*k by omega,show 39+28*k+4=43+28*k by omega]
  simp only [Nat.mul_add,Nat.add_mul]
  ac_rfl

theorem final_numeric (k n L:Nat) (d:Nat→Nat)
    (hcan:Canonical n d L) (hL:L=2*(43+28*k))
    (hrep:∀i,i<L→columnSum d L i=(fullRaw k).getD i 0):
    Lychrel196.step n=(91*10^(41+28*k)+8)*(10^(43+28*k)+1):=by
  rw [step_eq_word_value n d (fun i=>(fullRaw k).getD i 0) L hcan hrep]
  have hlen:(fullRaw k).length=L:=by rw [fullRawLength,hL]
  rw [←hlen,←rawValue_original,fullRawValue]

#print axioms penultimate
#print axioms fullRawValue
#print axioms final_numeric
end Fusion196.DelayedDuplicatePumpNumeric
