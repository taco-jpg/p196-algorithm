import P53InteriorContactAlias
namespace Fusion196.P53InteriorContactAliasShape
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
def cap0:List Nat:=[1, 5, 10, 12, 13, 10, 3, 7, 14, 11, 4, 2, 3, 9, 15, 7, 9, 15, 11, 14, 13, 13, 14, 5, 5, 12, 6, 15, 6, 7, 11, 12, 8, 4, 4, 9, 16, 8, 2, 10, 15, 13, 12, 12, 11, 12, 17, 4, 5, 4, 7, 2]
def cap1:List Nat:=[16, 11, 14, 13, 14, 1, 6, 7, 6, 6, 5, 3, 8, 16, 10, 2, 9, 14, 14, 10, 6, 7, 11, 12, 3, 12, 6, 13, 13, 4, 5, 5, 4, 7, 3, 9, 11, 3, 9, 15, 16, 14, 7, 4, 11, 15, 8, 5, 6, 8, 13, 17]
def cap2:List Nat:=[17, 13, 8, 6, 5, 8, 15, 11, 4, 7, 14, 16, 15, 9, 3, 11, 9, 3, 7, 4, 5, 5, 4, 13, 13, 6, 12, 3, 12, 11, 7, 6, 10, 14, 14, 9, 2, 10, 16, 8, 3, 5, 6, 6, 7, 6, 1, 14, 13, 14, 11, 16, 9, 9, 9, 9, 9, 2, 7, 4, 5, 4, 17, 12, 11, 12, 12, 13, 15, 10, 2, 8, 16, 9, 4, 4, 8, 12, 11, 7, 6, 15, 6, 12, 5, 5, 14, 13, 13, 14, 11, 15, 9, 7, 15, 9, 3, 2, 4, 11, 14, 7, 3, 10, 13, 12, 10, 5, 1]
def cap3:List Nat:=[1, 5, 10, 12, 13, 10, 3, 7, 14, 11, 4, 2, 3, 9, 15, 7, 9, 15, 11, 14, 13, 13, 14, 5, 5, 12, 6, 15, 6, 7, 11, 12, 8, 4, 4, 9, 16, 8, 2, 10, 15, 13, 12, 12, 11, 12, 17, 4, 5, 4, 7, 2]
def cap4:List Nat:=[16, 11, 14, 13, 14, 1, 6, 7, 6, 6, 5, 3, 8, 16, 10, 2, 9, 14, 14, 10, 6, 7, 11, 12, 3, 12, 6, 13, 13, 4, 5, 5, 4, 7, 3, 9, 11, 3, 9, 15, 16, 14, 7, 4, 11, 15, 8, 5, 6, 8, 13, 17]
def cap5:List Nat:=[]
def shape (u v w z k:Nat):Word:=⟨cap0++List.replicate (28+u) 9++cap1++List.replicate (24+v) 18++cap2++List.replicate (25+w) 0++cap3++List.replicate (25+z) 9++cap4++List.replicate (27+k) 18++cap5,some 18⟩

theorem shapeC (u v w z k:Nat):Fusion196.P53InteriorContactAlias.row 18 u v w z k = shape u v w z k:=by
  change (⟨(segment (P53InteriorContactAlias.phase 18) 0 63++List.replicate (u) (qAt (P53InteriorContactAlias.phase 18) 63)++((segment (P53InteriorContactAlias.phase 18) 63 141++List.replicate (v) (qAt (P53InteriorContactAlias.phase 18) 141)++((segment (P53InteriorContactAlias.phase 18) 141 275++List.replicate (w) (qAt (P53InteriorContactAlias.phase 18) 275)++((segment (P53InteriorContactAlias.phase 18) 275 352++List.replicate (z) (qAt (P53InteriorContactAlias.phase 18) 352)++((segment (P53InteriorContactAlias.phase 18) 352 429++List.replicate (k) (qAt (P53InteriorContactAlias.phase 18) 429)++((raw (P53InteriorContactAlias.phase 18)).drop 429)))))))))),(P53InteriorContactAlias.phase 18).center⟩:Word)=_
  have h0:segment (Fusion196.P53InteriorContactAlias.phase 18) 0 63=cap0++List.replicate 11 9:=by decide +kernel
  have hx0:qAt (Fusion196.P53InteriorContactAlias.phase 18) 63=9:=by decide +kernel
  have h1:segment (Fusion196.P53InteriorContactAlias.phase 18) 63 141=List.replicate 17 9++cap1++List.replicate 9 18:=by decide +kernel
  have hx1:qAt (Fusion196.P53InteriorContactAlias.phase 18) 141=18:=by decide +kernel
  have h2:segment (Fusion196.P53InteriorContactAlias.phase 18) 141 275=List.replicate 15 18++cap2++List.replicate 10 0:=by decide +kernel
  have hx2:qAt (Fusion196.P53InteriorContactAlias.phase 18) 275=0:=by decide +kernel
  have h3:segment (Fusion196.P53InteriorContactAlias.phase 18) 275 352=List.replicate 15 0++cap3++List.replicate 10 9:=by decide +kernel
  have hx3:qAt (Fusion196.P53InteriorContactAlias.phase 18) 352=9:=by decide +kernel
  have h4:segment (Fusion196.P53InteriorContactAlias.phase 18) 352 429=List.replicate 15 9++cap4++List.replicate 10 18:=by decide +kernel
  have hx4:qAt (Fusion196.P53InteriorContactAlias.phase 18) 429=18:=by decide +kernel
  have hTail:(raw (Fusion196.P53InteriorContactAlias.phase 18)).drop 429=List.replicate 17 18++cap5:=by decide +kernel
  have hC:(Fusion196.P53InteriorContactAlias.phase 18).center=some 18:=by decide +kernel
  rw [h0,hx0,h1,hx1,h2,hx2,h3,hx3,h4,hx4,hTail,hC]
  unfold shape
  simp only [List.append_assoc,repJoin]
  rw [show 11+((u)+17)=28+u by omega]
  rw [show 9+((v)+15)=24+v by omega]
  rw [show 10+((w)+15)=25+w by omega]
  rw [show 10+((z)+15)=25+z by omega]
  rw [show 10+((k)+17)=27+k by omega]

theorem shapeA (u v w z k:Nat):Fusion196.P53PureDoubleSplit.row 3 (20+u) (20+v) 0 (20+w) (20+z) (20+k) = shape u v w z k:=by
  change (⟨(segment (P53PureDoubleSplit.phase 3) 0 54++List.replicate (20+u) (qAt (P53PureDoubleSplit.phase 3) 54)++((segment (P53PureDoubleSplit.phase 3) 54 112++List.replicate (20+v) (qAt (P53PureDoubleSplit.phase 3) 112)++((segment (P53PureDoubleSplit.phase 3) 112 169++List.replicate (0) (qAt (P53PureDoubleSplit.phase 3) 169)++((segment (P53PureDoubleSplit.phase 3) 169 226++List.replicate (20+w) (qAt (P53PureDoubleSplit.phase 3) 226)++((segment (P53PureDoubleSplit.phase 3) 226 283++List.replicate (20+z) (qAt (P53PureDoubleSplit.phase 3) 283)++((segment (P53PureDoubleSplit.phase 3) 283 340++List.replicate (20+k) (qAt (P53PureDoubleSplit.phase 3) 340)++((raw (P53PureDoubleSplit.phase 3)).drop 340)))))))))))),(P53PureDoubleSplit.phase 3).center⟩:Word)=_
  have hMerge (s:List Nat):segment (Fusion196.P53PureDoubleSplit.phase 3) 112 169 ++ (segment (Fusion196.P53PureDoubleSplit.phase 3) 169 226 ++ s)=segment (Fusion196.P53PureDoubleSplit.phase 3) 112 226 ++ s:=by
    rw [←List.append_assoc,show segment (Fusion196.P53PureDoubleSplit.phase 3) 112 169 ++ segment (Fusion196.P53PureDoubleSplit.phase 3) 169 226=segment (Fusion196.P53PureDoubleSplit.phase 3) 112 226 by decide +kernel]
  simp only [List.replicate_zero,List.nil_append,List.append_assoc,hMerge]
  have h0:segment (Fusion196.P53PureDoubleSplit.phase 3) 0 54=cap0++List.replicate 2 9:=by decide +kernel
  have hx0:qAt (Fusion196.P53PureDoubleSplit.phase 3) 54=9:=by decide +kernel
  have h1:segment (Fusion196.P53PureDoubleSplit.phase 3) 54 112=List.replicate 6 9++cap1++List.replicate 0 18:=by decide +kernel
  have hx1:qAt (Fusion196.P53PureDoubleSplit.phase 3) 112=18:=by decide +kernel
  have h2:segment (Fusion196.P53PureDoubleSplit.phase 3) 112 226=List.replicate 4 18++cap2++List.replicate 1 0:=by decide +kernel
  have hx2:qAt (Fusion196.P53PureDoubleSplit.phase 3) 226=0:=by decide +kernel
  have h3:segment (Fusion196.P53PureDoubleSplit.phase 3) 226 283=List.replicate 4 0++cap3++List.replicate 1 9:=by decide +kernel
  have hx3:qAt (Fusion196.P53PureDoubleSplit.phase 3) 283=9:=by decide +kernel
  have h4:segment (Fusion196.P53PureDoubleSplit.phase 3) 283 340=List.replicate 4 9++cap4++List.replicate 1 18:=by decide +kernel
  have hx4:qAt (Fusion196.P53PureDoubleSplit.phase 3) 340=18:=by decide +kernel
  have hTail:(raw (Fusion196.P53PureDoubleSplit.phase 3)).drop 340=List.replicate 6 18++cap5:=by decide +kernel
  have hC:(Fusion196.P53PureDoubleSplit.phase 3).center=some 18:=by decide +kernel
  rw [h0,hx0,h1,hx1,h2,hx2,h3,hx3,h4,hx4,hTail,hC]
  unfold shape
  simp only [List.append_assoc,repJoin]
  rw [show 2+((20+u)+6)=28+u by omega]
  rw [show 0+((20+v)+4)=24+v by omega]
  rw [show 1+((20+w)+4)=25+w by omega]
  rw [show 1+((20+z)+4)=25+z by omega]
  rw [show 1+((20+k)+6)=27+k by omega]

theorem same_target (u v w z k:Nat):
    Fusion196.P53InteriorContactAlias.row 18 u v w z k =
    Fusion196.P53PureDoubleSplit.row 3 (20+u) (20+v) 0 (20+w) (20+z) (20+k):=by rw [shapeC,shapeA]

#print axioms same_target
end Fusion196.P53InteriorContactAliasShape
