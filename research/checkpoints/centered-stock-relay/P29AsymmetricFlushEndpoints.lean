import P29AsymmetricFlush
namespace Fusion196.P29AsymmetricFlush
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.BlockCutMacro
open Fusion196.MultiwallRecharge (Phase)
open Fusion196.MultiwallCutMacro (segment raw)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def front (p:Phase) (u v w:Nat) : List Nat :=
  segment p 0 32 ++ copies (segment p 32 33) u ++
  segment p 32 69 ++ copies (segment p 69 70) v ++
  segment p 69 108 ++ copies (segment p 108 109) w ++ segment p 108 114

theorem copies_add (x:List Nat) (a b:Nat) :
    copies x (a+b)=copies x a++copies x b := by
  induction a with
  |zero=>simp [copies]
  |succ a ih=>rw [Nat.succ_add,copies,copies,ih,List.append_assoc]

theorem copies_four (x r:Nat) :
    copies [x,x,x,x] r=List.replicate (4*r) x:=by
  induction r with
  |zero=>rfl
  |succ r ih=>
    rw [copies,ih,Nat.mul_succ]
    change List.replicate 4 x++List.replicate (4*r) x = List.replicate (4*r+4) x
    rw [List.replicate_append_replicate,Nat.add_comm]

theorem old_shape (u v w r:Nat) :
    word p0 (param u v w r) cuts = ⟨front p0 u v w ++ [15] ++ copies [1,1,1,6] (r+3),some 2⟩ := by
  have h1 : segment p0 108 119 = segment p0 108 114 ++ [15] ++ [1,1,1,6] := by decide +kernel
  have h2 : segment p0 119 123 = [1,1,1,6] := by decide +kernel
  have h3 : (raw p0).drop 119 = copies [1,1,1,6] 2 := by decide +kernel
  simp only [word,stretch,cuts,param,front,if_true,if_false,Nat.reduceEqDiff,Nat.reduceAdd]
  change (⟨_,some 2⟩ : Word) = ⟨_,some 2⟩
  rw [h1,h2,h3]
  rw [show r+3=1+r+2 by omega,copies_add,copies_add]
  simp only [copies,List.append_nil,List.append_assoc]

theorem relay_shape (u v w r:Nat) :
    word p3 (param u v w r) cuts = ⟨front p3 u v w ++ [4] ++ List.replicate (4*r+12) 9 ++ [14],none⟩ := by
  have h1 : segment p3 108 119 = segment p3 108 114 ++ [4] ++ List.replicate 4 9 := by decide +kernel
  have h2 : segment p3 119 123 = [9,9,9,9] := by decide +kernel
  have h3 : (raw p3).drop 119 = List.replicate 8 9 ++ [14] := by decide +kernel
  simp only [word,stretch,cuts,param,front,if_true,if_false,Nat.reduceEqDiff,Nat.reduceAdd]
  change (⟨_,none⟩ : Word) = ⟨_,none⟩
  rw [h1,h2,h3,copies_four]
  simp only [List.append_assoc]
  rw [←List.append_assoc (List.replicate (4*r) 9) (List.replicate 8 9) [14],
      List.replicate_append_replicate,
      ←List.append_assoc (List.replicate 4 9) (List.replicate (4*r+8) 9) [14],
      List.replicate_append_replicate,show 4+(4*r+8)=4*r+12 by omega]

theorem flush_shape (u v w r:Nat) :
    word p5 (param u v w r) cuts = ⟨front p5 u v w ++ List.replicate (4*r+14) 18,none⟩ := by
  have h1 : segment p5 108 119 = segment p5 108 114 ++ List.replicate 5 18 := by decide +kernel
  have h2 : segment p5 119 123 = [18,18,18,18] := by decide +kernel
  have h3 : (raw p5).drop 119 = List.replicate 9 18 := by decide +kernel
  simp only [word,stretch,cuts,param,front,if_true,if_false,Nat.reduceEqDiff,Nat.reduceAdd]
  change (⟨_,none⟩ : Word) = ⟨_,none⟩
  rw [h1,h2,h3,copies_four]
  simp only [List.append_assoc]
  rw [List.replicate_append_replicate,List.replicate_append_replicate,show 5+(4*r+9)=4*r+14 by omega]
#print axioms old_shape
#print axioms relay_shape
#print axioms flush_shape
end Fusion196.P29AsymmetricFlush
