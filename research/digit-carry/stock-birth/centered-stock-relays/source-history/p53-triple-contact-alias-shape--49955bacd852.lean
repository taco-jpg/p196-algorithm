import P53TripleContactAlias
namespace Fusion196.P53TripleContactAliasShape
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallCutMacro
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem repSum (a b x:Nat):List.replicate (a+b) x=List.replicate a x++List.replicate b x:=by
  induction a with
  |zero=>simp
  |succ a ih=>rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih];rfl

theorem repJoin (a b x:Nat)(s:List Nat):
    List.replicate a x++(List.replicate b x++s)=List.replicate (a+b) x++s:=by rw [←List.append_assoc,←repSum]
def cap0:List Nat:=[1, 5, 10, 12, 13, 10, 3, 7, 14, 11, 4, 2, 3, 9, 15, 7, 9, 15, 11, 14, 13, 13, 14, 5, 5, 12, 6, 15, 6, 7, 11, 12, 8, 4, 4, 9, 16, 8, 2, 10, 15, 13, 12, 12, 11, 12, 17, 4, 5, 4, 7, 2, 9, 9, 9, 9, 9, 9, 9, 9, 16, 11, 14, 13, 14, 1, 6, 7, 6, 6, 5, 3, 8, 16, 10, 2, 9, 14, 14, 10, 6, 7, 11, 12, 3, 12, 6, 13, 13, 4, 5, 5, 4, 7, 3, 9, 11, 3, 9, 15, 16, 14, 7, 4, 11, 15, 8, 5, 6, 8, 13, 17]
def cap1:List Nat:=[17, 13, 8, 6, 5, 8, 15, 11, 4, 7, 14, 16, 15, 9, 3, 11, 9, 3, 7, 4, 5, 5, 4, 13, 13, 6, 12, 3, 12, 11, 7, 6, 10, 14, 14, 9, 2, 10, 16, 8, 3, 5, 6, 6, 7, 6, 1, 14, 13, 14, 11, 16, 9, 9, 9, 9, 9, 2, 7, 4, 5, 4, 17, 12, 11, 12, 12, 13, 15, 10, 2, 8, 16, 9, 4, 4, 8, 12, 11, 7, 6, 15, 6, 12, 5, 5, 14, 13, 13, 14, 11, 15, 9, 7, 15, 9, 3, 2, 4, 11, 14, 7, 3, 10, 13, 12, 10, 5, 1]
def cap2:List Nat:=[1, 5, 10, 12, 13, 10, 3, 7, 14, 11, 4, 2, 3, 9, 15, 7, 9, 15, 11, 14, 13, 13, 14, 5, 5, 12, 6, 15, 6, 7, 11, 12, 8, 4, 4, 9, 16, 8, 2, 10, 15, 13, 12, 12, 11, 12, 17, 4, 5, 4, 7, 2, 9, 9, 9, 9, 9, 16, 11, 14, 13, 14, 1, 6, 7, 6, 6, 5, 3, 8, 16, 10, 2, 9, 14, 14, 10, 6, 7, 11, 12, 3, 12, 6, 13, 13, 4, 5, 5, 4, 7, 3, 9, 11, 3, 9, 15, 16, 14, 7, 4, 11, 15, 8, 5, 6, 8, 13, 17]
def cap3:List Nat:=[]
def shape (v w k:Nat):Word:=⟨cap0++List.replicate (4+v) 18++cap1++List.replicate (5+w) 0++cap2++List.replicate (7+k) 18++cap3,some 18⟩

theorem shapeC (v w k:Nat):Fusion196.P53TripleContactAlias.row 18 v w k = shape v w k:=by
  change (⟨(segment (Fusion196.P53TripleContactAlias.phase 18) 0 112++List.replicate (v) (qAt (Fusion196.P53TripleContactAlias.phase 18) 112)++((segment (Fusion196.P53TripleContactAlias.phase 18) 112 225++List.replicate (w) (qAt (Fusion196.P53TripleContactAlias.phase 18) 225)++((segment (Fusion196.P53TripleContactAlias.phase 18) 225 339++List.replicate (k) (qAt (Fusion196.P53TripleContactAlias.phase 18) 339)++((raw (Fusion196.P53TripleContactAlias.phase 18)).drop 339)))))),(Fusion196.P53TripleContactAlias.phase 18).center⟩:Word)=_
  have h0:segment (Fusion196.P53TripleContactAlias.phase 18) 0 112=cap0++List.replicate 0 18:=by decide +kernel
  have hx0:qAt (Fusion196.P53TripleContactAlias.phase 18) 112=18:=by decide +kernel
  have h1:segment (Fusion196.P53TripleContactAlias.phase 18) 112 225=List.replicate 4 18++cap1++List.replicate 0 0:=by decide +kernel
  have hx1:qAt (Fusion196.P53TripleContactAlias.phase 18) 225=0:=by decide +kernel
  have h2:segment (Fusion196.P53TripleContactAlias.phase 18) 225 339=List.replicate 5 0++cap2++List.replicate 0 18:=by decide +kernel
  have hx2:qAt (Fusion196.P53TripleContactAlias.phase 18) 339=18:=by decide +kernel
  have hTail:(raw (Fusion196.P53TripleContactAlias.phase 18)).drop 339=List.replicate 7 18++cap3:=by decide +kernel
  have hC:(Fusion196.P53TripleContactAlias.phase 18).center=some 18:=by decide +kernel
  rw [h0,hx0,h1,hx1,h2,hx2,hTail,hC]
  unfold shape
  simp only [List.append_assoc,repJoin]
  rw [show 0+((v)+4)=4+v by omega]
  rw [show 0+((w)+5)=5+w by omega]
  rw [show 0+((k)+7)=7+k by omega]

theorem shapeA (v w k:Nat):Fusion196.P53PureDoubleSplit.row 3 0 v 0 w 0 k = shape v w k:=by
  change (⟨(segment (Fusion196.P53PureDoubleSplit.phase 3) 0 54++List.replicate (0) (qAt (Fusion196.P53PureDoubleSplit.phase 3) 54)++((segment (Fusion196.P53PureDoubleSplit.phase 3) 54 112++List.replicate (v) (qAt (Fusion196.P53PureDoubleSplit.phase 3) 112)++((segment (Fusion196.P53PureDoubleSplit.phase 3) 112 169++List.replicate (0) (qAt (Fusion196.P53PureDoubleSplit.phase 3) 169)++((segment (Fusion196.P53PureDoubleSplit.phase 3) 169 226++List.replicate (w) (qAt (Fusion196.P53PureDoubleSplit.phase 3) 226)++((segment (Fusion196.P53PureDoubleSplit.phase 3) 226 283++List.replicate (0) (qAt (Fusion196.P53PureDoubleSplit.phase 3) 283)++((segment (Fusion196.P53PureDoubleSplit.phase 3) 283 340++List.replicate (k) (qAt (Fusion196.P53PureDoubleSplit.phase 3) 340)++((raw (Fusion196.P53PureDoubleSplit.phase 3)).drop 340)))))))))))),(Fusion196.P53PureDoubleSplit.phase 3).center⟩:Word)=_
  have hMerge0 (s:List Nat):segment (Fusion196.P53PureDoubleSplit.phase 3) 0 54 ++ (segment (Fusion196.P53PureDoubleSplit.phase 3) 54 112 ++ s)=segment (Fusion196.P53PureDoubleSplit.phase 3) 0 112 ++ s:=by
    rw [←List.append_assoc,show segment (Fusion196.P53PureDoubleSplit.phase 3) 0 54 ++ segment (Fusion196.P53PureDoubleSplit.phase 3) 54 112=segment (Fusion196.P53PureDoubleSplit.phase 3) 0 112 by decide +kernel]
  have hMerge1 (s:List Nat):segment (Fusion196.P53PureDoubleSplit.phase 3) 112 169 ++ (segment (Fusion196.P53PureDoubleSplit.phase 3) 169 226 ++ s)=segment (Fusion196.P53PureDoubleSplit.phase 3) 112 226 ++ s:=by
    rw [←List.append_assoc,show segment (Fusion196.P53PureDoubleSplit.phase 3) 112 169 ++ segment (Fusion196.P53PureDoubleSplit.phase 3) 169 226=segment (Fusion196.P53PureDoubleSplit.phase 3) 112 226 by decide +kernel]
  have hMerge2 (s:List Nat):segment (Fusion196.P53PureDoubleSplit.phase 3) 226 283 ++ (segment (Fusion196.P53PureDoubleSplit.phase 3) 283 340 ++ s)=segment (Fusion196.P53PureDoubleSplit.phase 3) 226 340 ++ s:=by
    rw [←List.append_assoc,show segment (Fusion196.P53PureDoubleSplit.phase 3) 226 283 ++ segment (Fusion196.P53PureDoubleSplit.phase 3) 283 340=segment (Fusion196.P53PureDoubleSplit.phase 3) 226 340 by decide +kernel]
  simp only [List.replicate_zero,List.nil_append,List.append_assoc,hMerge0,hMerge1,hMerge2]
  have h0:segment (Fusion196.P53PureDoubleSplit.phase 3) 0 112=cap0++List.replicate 0 18:=by decide +kernel
  have hx0:qAt (Fusion196.P53PureDoubleSplit.phase 3) 112=18:=by decide +kernel
  have h1:segment (Fusion196.P53PureDoubleSplit.phase 3) 112 226=List.replicate 4 18++cap1++List.replicate 1 0:=by decide +kernel
  have hx1:qAt (Fusion196.P53PureDoubleSplit.phase 3) 226=0:=by decide +kernel
  have h2:segment (Fusion196.P53PureDoubleSplit.phase 3) 226 340=List.replicate 4 0++cap2++List.replicate 1 18:=by decide +kernel
  have hx2:qAt (Fusion196.P53PureDoubleSplit.phase 3) 340=18:=by decide +kernel
  have hTail:(raw (Fusion196.P53PureDoubleSplit.phase 3)).drop 340=List.replicate 6 18++cap3:=by decide +kernel
  have hC:(Fusion196.P53PureDoubleSplit.phase 3).center=some 18:=by decide +kernel
  rw [h0,hx0,h1,hx1,h2,hx2,hTail,hC]
  unfold shape
  simp only [List.append_assoc,repJoin]
  rw [show 0+((v)+4)=4+v by omega]
  rw [show 1+((w)+4)=5+w by omega]
  rw [show 1+((k)+6)=7+k by omega]

theorem same_target (v w k:Nat):
    Fusion196.P53TripleContactAlias.row 18 v w k =
    Fusion196.P53PureDoubleSplit.row 3 0 v 0 w 0 k:=by rw [shapeC,shapeA]

#print axioms same_target
end Fusion196.P53TripleContactAliasShape
