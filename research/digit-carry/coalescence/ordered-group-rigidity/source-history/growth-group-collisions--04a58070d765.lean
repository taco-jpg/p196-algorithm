import GrowthQuotientReturn
namespace Fusion196.GrowthGroupCollisions
open Lychrel196 DecimalQuantitativeMass Fusion196.GrowthQuotientReturn
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option Elab.async false

def low (x:Nat):Nat:=if x=10 then 0 else if x=11 then 9 else x
def high (x:Nat):Nat:=if x=10 then 9 else if x=11 then 0 else x
def digits (xs:List Nat)(c:Option Nat):List Nat:=xs.map high++c.toList++(xs.map low).reverse
def kVal (xs:List Nat)(c:Option Nat):Nat:=(digits xs c).foldl (fun n d=>10*n+d) 0
def kLen (xs:List Nat)(c:Option Nat):Nat:=(digits xs c).length

def Collide (pre x y post:List Nat)(c:Option Nat)(dest:List Nat)(d:Option Nat):Prop:=
  Return (kVal (pre++x++post) c) (kLen (pre++x++post) c) 2 (kVal dest d) (kLen dest d) ∧
  Return (kVal (pre++y++post) c) (kLen (pre++y++post) c) 2 (kVal dest d) (kLen dest d)

theorem col0:Collide [5] [4,9] [9,4] [5,4] (some 0) [2,11,7,9,9,9] (none):=by
  change Return 54954045945 11 2 207999999792 12 ∧ Return 59454045495 11 2 207999999792 12
  constructor
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 604494505395=12
      simp [decimalLength]
    · intro j hj
      omega
    · change 12=decimalLength 604494505395
      simp [decimalLength]
    · change decimalLength 1197999999801=13
      simp [decimalLength]
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 653994500445=12
      simp [decimalLength]
    · intro j hj
      omega
    · change 12=decimalLength 653994500445
      simp [decimalLength]
    · change decimalLength 1197999999801=13
      simp [decimalLength]

theorem roots0: orbit 94954000005 2 = 604494505395 ∧ orbit 99454000095 2 = 653994500445 ∧
  orbit 94954000005 4 = 2287999997712 ∧ orbit 99454000095 4 = 2287999997712 := by decide +kernel

theorem col1:Collide [5] [4,10] [9,4] [10] (some 1) [2,11,8,9,1] (none):=by
  change Return 549910045 9 2 2089119892 10 ∧ Return 594910495 9 2 2089119892 10
  constructor
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 6049010495=10
      simp [decimalLength]
    · intro j hj
      omega
    · change 10=decimalLength 6049010495
      simp [decimalLength]
    · change decimalLength 11989119901=11
      simp [decimalLength]
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 6544015445=10
      simp [decimalLength]
    · intro j hj
      omega
    · change 10=decimalLength 6544015445
      simp [decimalLength]
    · change decimalLength 11989119901=11
      simp [decimalLength]

theorem roots1: orbit 949950005 2 = 6049010495 ∧ orbit 994950095 2 = 6544015445 ∧
  orbit 949950005 4 = 22980318812 ∧ orbit 994950095 4 = 22980318812 := by decide +kernel

theorem col2:Collide [6,4] [0,5] [5,0] [4] (some 6) [4,0,10,2,11,1] (none):=by
  change Return 64054645046 11 2 409201192004 12 ∧ Return 64504640546 11 2 409201192004 12
  constructor
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 704601095506=12
      simp [decimalLength]
    · intro j hj
      omega
    · change 12=decimalLength 704601095506
      simp [decimalLength]
    · change decimalLength 1310191201913=13
      simp [decimalLength]
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 709551046006=12
      simp [decimalLength]
    · intro j hj
      omega
    · change 12=decimalLength 709551046006
      simp [decimalLength]
    · change decimalLength 1310191201913=13
      simp [decimalLength]

theorem roots2: orbit 94054300006 2 = 704601095506 ∧ orbit 94504300006 2 = 709551046006 ∧
  orbit 94054300006 4 = 4501213112044 ∧ orbit 94504300006 4 = 4501213112044 := by decide +kernel

theorem col3:Collide [6,4] [0,5] [5,11] [11] (some 0) [4,0,10,1,11,1] (none):=by
  change Return 64050095046 11 2 409101191004 12 ∧ Return 64500099546 11 2 409101191004 12
  constructor
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 704551045506=12
      simp [decimalLength]
    · intro j hj
      omega
    · change 12=decimalLength 704551045506
      simp [decimalLength]
    · change decimalLength 1310091200913=13
      simp [decimalLength]
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 709501095006=12
      simp [decimalLength]
    · intro j hj
      omega
    · change 12=decimalLength 709501095006
      simp [decimalLength]
    · change decimalLength 1310091200913=13
      simp [decimalLength]

theorem roots3: orbit 94099005006 2 = 704551045506 ∧ orbit 94999000506 2 = 709501095006 ∧
  orbit 94099005006 4 = 4500113101044 ∧ orbit 94999000506 4 = 4500113101044 := by decide +kernel

theorem col4:Collide [5,0,10] [10,5] [5,0] [4] (some 6) [1,2,0,10,1,11,1] (none):=by
  change Return 5099546450005 13 2 12091011910021 14 ∧ Return 5095046405005 13 2 12091011910021 14
  constructor
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 56095010950055=14
      simp [decimalLength]
    · intro j hj
      omega
    · change 14=decimalLength 56095010950055
      simp [decimalLength]
    · change decimalLength 111100912009120=15
      simp [decimalLength]
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 56045510455055=14
      simp [decimalLength]
    · intro j hj
      omega
    · change 14=decimalLength 56045510455055
      simp [decimalLength]
    · change decimalLength 111100912009120=15
      simp [decimalLength]

theorem roots4: orbit 9099943050005 2 = 56095010950055 ∧ orbit 9099043005005 2 = 56045510455055 ∧
  orbit 9099943050005 4 = 133001131010231 ∧ orbit 9099043005005 4 = 133001131010231 := by decide +kernel

theorem col5:Collide [5,1] [4,0] [11,4] [0,10] (some 1) [1,3,1,8,1,0,1] (none):=by
  change Return 5140091000415 13 2 13181011018131 14 ∧ Return 5104091004915 13 2 13181011018131 14
  constructor
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 56541001004565=14
      simp [decimalLength]
    · intro j hj
      omega
    · change 14=decimalLength 56541001004565
      simp [decimalLength]
    · change decimalLength 113081011019130=15
      simp [decimalLength]
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 56145001054065=14
      simp [decimalLength]
    · intro j hj
      omega
    · change 14=decimalLength 56145001054065
      simp [decimalLength]
    · change decimalLength 112190011108230=15
      simp [decimalLength]

theorem roots5: orbit 9140095000005 2 = 56541001004565 ∧ orbit 9994095000015 2 = 56145001054065 ∧
  orbit 9140095000005 4 = 144991121199441 ∧ orbit 9994095000015 4 = 144991121199441 := by decide +kernel

theorem col6:Collide [5,11,0] [4,5] [9,11] [11] (some 0) [1,11,0,10,9,11,1] (none):=by
  change Return 5004500954095 13 2 10099011990091 14 ∧ Return 5009000999095 13 2 10099011990091 14
  constructor
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 55049510495045=14
      simp [decimalLength]
    · intro j hj
      omega
    · change 14=decimalLength 55049510495045
      simp [decimalLength]
    · change decimalLength 109108912089100=15
      simp [decimalLength]
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 55099010990045=14
      simp [decimalLength]
    · intro j hj
      omega
    · change 14=decimalLength 55099010990045
      simp [decimalLength]
    · change decimalLength 109108912089100=15
      simp [decimalLength]

theorem roots6: orbit 9904990050005 2 = 55049510495045 ∧ orbit 9909990009005 2 = 55099010990045 ∧
  orbit 9904990050005 4 = 111089131891001 ∧ orbit 9909990009005 4 = 111089131891001 := by decide +kernel

theorem col7:Collide [5,1] [4,1] [11,5] [0,0] (none) [1,3,1,1,2,0] (some 0):=by
  change Return 514100001415 12 2 1311200021131 13 ∧ Return 510500005915 12 2 1311200021131 13
  constructor
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 5655100015565=13
      simp [decimalLength]
    · intro j hj
      omega
    · change 13=decimalLength 5655100015565
      simp [decimalLength]
    · change decimalLength 11310200031130=14
      simp [decimalLength]
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 5615500065065=13
      simp [decimalLength]
    · intro j hj
      omega
    · change 13=decimalLength 5615500065065
      simp [decimalLength]
    · change decimalLength 11221100120230=14
      simp [decimalLength]

theorem roots7: orbit 914100000005 2 = 5655100015565 ∧ orbit 999500000015 2 = 5615500065065 ∧
  orbit 914100000005 4 = 14423200232441 ∧ orbit 999500000015 4 = 14423200232441 := by decide +kernel

theorem col8:Collide [6,4] [0,6] [5,1] [3] (some 8) [4,0,10,4,11,3] (none):=by
  change Return 64063836046 11 2 409403394004 12 ∧ Return 64513831546 11 2 409403394004 12
  constructor
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 704702196506=12
      simp [decimalLength]
    · intro j hj
      omega
    · change 12=decimalLength 704702196506
      simp [decimalLength]
    · change decimalLength 1310393403913=13
      simp [decimalLength]
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 709652147006=12
      simp [decimalLength]
    · intro j hj
      omega
    · change 12=decimalLength 709652147006
      simp [decimalLength]
    · change decimalLength 1310393403913=13
      simp [decimalLength]

theorem roots8: orbit 94063400006 2 = 704702196506 ∧ orbit 94513400006 2 = 709652147006 ∧
  orbit 94063400006 4 = 4503437334044 ∧ orbit 94513400006 4 = 4503437334044 := by decide +kernel

theorem col9:Collide [5,1] [4,2] [11,6] [0,0] (none) [1,3,1,3,4,0] (some 0):=by
  change Return 514200002415 12 2 1313400043131 13 ∧ Return 510600006915 12 2 1313400043131 13
  constructor
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 5656200026565=13
      simp [decimalLength]
    · intro j hj
      omega
    · change 13=decimalLength 5656200026565
      simp [decimalLength]
    · change decimalLength 11312400053130=14
      simp [decimalLength]
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 5616600076065=13
      simp [decimalLength]
    · intro j hj
      omega
    · change 13=decimalLength 5616600076065
      simp [decimalLength]
    · change decimalLength 11223300142230=14
      simp [decimalLength]

theorem roots9: orbit 914200000005 2 = 5656200026565 ∧ orbit 999600000015 2 = 5616600076065 ∧
  orbit 914200000005 4 = 14447400474441 ∧ orbit 999600000015 4 = 14447400474441 := by decide +kernel

theorem col10:Collide [6,4] [0,7] [5,2] [2] (some 8) [4,0,10,6,11,1] (none):=by
  change Return 64072827046 11 2 409601196004 12 ∧ Return 64522822546 11 2 409601196004 12
  constructor
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 704801097506=12
      simp [decimalLength]
    · intro j hj
      omega
    · change 12=decimalLength 704801097506
      simp [decimalLength]
    · change decimalLength 1310591205913=13
      simp [decimalLength]
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 709751048006=12
      simp [decimalLength]
    · intro j hj
      omega
    · change 12=decimalLength 709751048006
      simp [decimalLength]
    · change decimalLength 1310591205913=13
      simp [decimalLength]

theorem roots10: orbit 94072400006 2 = 704801097506 ∧ orbit 94522400006 2 = 709751048006 ∧
  orbit 94072400006 4 = 4505613156044 ∧ orbit 94522400006 4 = 4505613156044 := by decide +kernel

theorem col11:Collide [5,1] [4,3] [11,7] [0,0] (none) [1,3,1,5,6,0] (some 0):=by
  change Return 514300003415 12 2 1315600065131 13 ∧ Return 510700007915 12 2 1315600065131 13
  constructor
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 5657300037565=13
      simp [decimalLength]
    · intro j hj
      omega
    · change 13=decimalLength 5657300037565
      simp [decimalLength]
    · change decimalLength 11314600075130=14
      simp [decimalLength]
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 5617700087065=13
      simp [decimalLength]
    · intro j hj
      omega
    · change 13=decimalLength 5617700087065
      simp [decimalLength]
    · change decimalLength 11225500164230=14
      simp [decimalLength]

theorem roots11: orbit 914300000005 2 = 5657300037565 ∧ orbit 999700000015 2 = 5617700087065 ∧
  orbit 914300000005 4 = 14471600716441 ∧ orbit 999700000015 4 = 14471600716441 := by decide +kernel

theorem col12:Collide [6,4] [0,8] [5,3] [1,8] (some 2) [4,0,10,8,11,11,1] (none):=by
  change Return 6408182818046 13 2 40980011998004 14 ∧ Return 6453182813546 13 2 40980011998004 14
  constructor
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 70490010998506=14
      simp [decimalLength]
    · intro j hj
      omega
    · change 14=decimalLength 70490010998506
      simp [decimalLength]
    · change decimalLength 131079912007913=15
      simp [decimalLength]
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 70985010949006=14
      simp [decimalLength]
    · intro j hj
      omega
    · change 14=decimalLength 70985010949006
      simp [decimalLength]
    · change decimalLength 131079912007913=15
      simp [decimalLength]

theorem roots12: orbit 9408181000006 2 = 70490010998506 ∧ orbit 9453181000006 2 = 70985010949006 ∧
  orbit 9408181000006 4 = 450780131978044 ∧ orbit 9453181000006 4 = 450780131978044 := by decide +kernel

theorem col13:Collide [6] [4,4] [8,10] [1,0] (none) [4,0,8,1,2] (some 0):=by
  change Return 6441001446 10 2 40812021804 11 ∧ Return 6891001086 10 2 40812021804 11
  constructor
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 70851015906=11
      simp [decimalLength]
    · intro j hj
      omega
    · change 11=decimalLength 70851015906
      simp [decimalLength]
    · change decimalLength 131802031713=12
      simp [decimalLength]
  · unfold Return
    refine ⟨by decide,by decide,by decide +kernel,Or.inr ⟨by decide,?_,?_,?_,?_⟩⟩
    · change decimalLength 75801011946=11
      simp [decimalLength]
    · intro j hj
      omega
    · change 11=decimalLength 75801011946
      simp [decimalLength]
    · change decimalLength 140712022803=12
      simp [decimalLength]

theorem roots13: orbit 9441000006 2 = 70851015906 ∧ orbit 9899001006 2 = 75801011946 ∧
  orbit 9441000006 4 = 448932239844 ∧ orbit 9899001006 4 = 448932239844 := by decide +kernel

#print axioms col0
#print axioms roots0
#print axioms col1
#print axioms roots1
#print axioms col2
#print axioms roots2
#print axioms col3
#print axioms roots3
#print axioms col4
#print axioms roots4
#print axioms col5
#print axioms roots5
#print axioms col6
#print axioms roots6
#print axioms col7
#print axioms roots7
#print axioms col8
#print axioms roots8
#print axioms col9
#print axioms roots9
#print axioms col10
#print axioms roots10
#print axioms col11
#print axioms roots11
#print axioms col12
#print axioms roots12
#print axioms col13
#print axioms roots13
theorem root_widths0:
  decimalLength (orbit 94954000005 0)=11 ∧
  decimalLength (orbit 94954000005 1)=12 ∧
  decimalLength (orbit 94954000005 2)=12 ∧
  decimalLength (orbit 94954000005 3)=13 ∧
  decimalLength (orbit 94954000005 4)=13 ∧
  decimalLength (orbit 99454000095 0)=11 ∧
  decimalLength (orbit 99454000095 1)=12 ∧
  decimalLength (orbit 99454000095 2)=12 ∧
  decimalLength (orbit 99454000095 3)=13 ∧
  decimalLength (orbit 99454000095 4)=13:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change decimalLength 94954000005=11
    simp [decimalLength]
  · change decimalLength 144954045954=12
    simp [decimalLength]
  · change decimalLength 604494505395=12
    simp [decimalLength]
  · change decimalLength 1197999999801=13
    simp [decimalLength]
  · change decimalLength 2287999997712=13
    simp [decimalLength]
  · change decimalLength 99454000095=11
    simp [decimalLength]
  · change decimalLength 158454045594=12
    simp [decimalLength]
  · change decimalLength 653994500445=12
    simp [decimalLength]
  · change decimalLength 1197999999801=13
    simp [decimalLength]
  · change decimalLength 2287999997712=13
    simp [decimalLength]
#print axioms root_widths0

theorem root_widths1:
  decimalLength (orbit 949950005 0)=9 ∧
  decimalLength (orbit 949950005 1)=10 ∧
  decimalLength (orbit 949950005 2)=10 ∧
  decimalLength (orbit 949950005 3)=11 ∧
  decimalLength (orbit 949950005 4)=11 ∧
  decimalLength (orbit 994950095 0)=9 ∧
  decimalLength (orbit 994950095 1)=10 ∧
  decimalLength (orbit 994950095 2)=10 ∧
  decimalLength (orbit 994950095 3)=11 ∧
  decimalLength (orbit 994950095 4)=11:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change decimalLength 949950005=9
    simp [decimalLength]
  · change decimalLength 1450009954=10
    simp [decimalLength]
  · change decimalLength 6049010495=10
    simp [decimalLength]
  · change decimalLength 11989119901=11
    simp [decimalLength]
  · change decimalLength 22980318812=11
    simp [decimalLength]
  · change decimalLength 994950095=9
    simp [decimalLength]
  · change decimalLength 1585009594=10
    simp [decimalLength]
  · change decimalLength 6544015445=10
    simp [decimalLength]
  · change decimalLength 11989119901=11
    simp [decimalLength]
  · change decimalLength 22980318812=11
    simp [decimalLength]
#print axioms root_widths1

theorem root_widths2:
  decimalLength (orbit 94054300006 0)=11 ∧
  decimalLength (orbit 94054300006 1)=12 ∧
  decimalLength (orbit 94054300006 2)=12 ∧
  decimalLength (orbit 94054300006 3)=13 ∧
  decimalLength (orbit 94054300006 4)=13 ∧
  decimalLength (orbit 94504300006 0)=11 ∧
  decimalLength (orbit 94504300006 1)=12 ∧
  decimalLength (orbit 94504300006 2)=12 ∧
  decimalLength (orbit 94504300006 3)=13 ∧
  decimalLength (orbit 94504300006 4)=13:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change decimalLength 94054300006=11
    simp [decimalLength]
  · change decimalLength 154054645055=12
    simp [decimalLength]
  · change decimalLength 704601095506=12
    simp [decimalLength]
  · change decimalLength 1310191201913=13
    simp [decimalLength]
  · change decimalLength 4501213112044=13
    simp [decimalLength]
  · change decimalLength 94504300006=11
    simp [decimalLength]
  · change decimalLength 154504640555=12
    simp [decimalLength]
  · change decimalLength 709551046006=12
    simp [decimalLength]
  · change decimalLength 1310191201913=13
    simp [decimalLength]
  · change decimalLength 4501213112044=13
    simp [decimalLength]
#print axioms root_widths2

theorem root_widths3:
  decimalLength (orbit 94099005006 0)=11 ∧
  decimalLength (orbit 94099005006 1)=12 ∧
  decimalLength (orbit 94099005006 2)=12 ∧
  decimalLength (orbit 94099005006 3)=13 ∧
  decimalLength (orbit 94099005006 4)=13 ∧
  decimalLength (orbit 94999000506 0)=11 ∧
  decimalLength (orbit 94999000506 1)=12 ∧
  decimalLength (orbit 94999000506 2)=12 ∧
  decimalLength (orbit 94999000506 3)=13 ∧
  decimalLength (orbit 94999000506 4)=13:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change decimalLength 94099005006=11
    simp [decimalLength]
  · change decimalLength 154149104055=12
    simp [decimalLength]
  · change decimalLength 704551045506=12
    simp [decimalLength]
  · change decimalLength 1310091200913=13
    simp [decimalLength]
  · change decimalLength 4500113101044=13
    simp [decimalLength]
  · change decimalLength 94999000506=11
    simp [decimalLength]
  · change decimalLength 155499100455=12
    simp [decimalLength]
  · change decimalLength 709501095006=12
    simp [decimalLength]
  · change decimalLength 1310091200913=13
    simp [decimalLength]
  · change decimalLength 4500113101044=13
    simp [decimalLength]
#print axioms root_widths3

theorem root_widths4:
  decimalLength (orbit 9099943050005 0)=13 ∧
  decimalLength (orbit 9099943050005 1)=14 ∧
  decimalLength (orbit 9099943050005 2)=14 ∧
  decimalLength (orbit 9099943050005 3)=15 ∧
  decimalLength (orbit 9099943050005 4)=15 ∧
  decimalLength (orbit 9099043005005 0)=13 ∧
  decimalLength (orbit 9099043005005 1)=14 ∧
  decimalLength (orbit 9099043005005 2)=14 ∧
  decimalLength (orbit 9099043005005 3)=15 ∧
  decimalLength (orbit 9099043005005 4)=15:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change decimalLength 9099943050005=13
    simp [decimalLength]
  · change decimalLength 14100446549914=14
    simp [decimalLength]
  · change decimalLength 56095010950055=14
    simp [decimalLength]
  · change decimalLength 111100912009120=15
    simp [decimalLength]
  · change decimalLength 133001131010231=15
    simp [decimalLength]
  · change decimalLength 9099043005005=13
    simp [decimalLength]
  · change decimalLength 14104046414914=14
    simp [decimalLength]
  · change decimalLength 56045510455055=14
    simp [decimalLength]
  · change decimalLength 111100912009120=15
    simp [decimalLength]
  · change decimalLength 133001131010231=15
    simp [decimalLength]
#print axioms root_widths4

theorem root_widths5:
  decimalLength (orbit 9140095000005 0)=13 ∧
  decimalLength (orbit 9140095000005 1)=14 ∧
  decimalLength (orbit 9140095000005 2)=14 ∧
  decimalLength (orbit 9140095000005 3)=15 ∧
  decimalLength (orbit 9140095000005 4)=15 ∧
  decimalLength (orbit 9994095000015 0)=13 ∧
  decimalLength (orbit 9994095000015 1)=14 ∧
  decimalLength (orbit 9994095000015 2)=14 ∧
  decimalLength (orbit 9994095000015 3)=15 ∧
  decimalLength (orbit 9994095000015 4)=15:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change decimalLength 9140095000005=13
    simp [decimalLength]
  · change decimalLength 14140100900424=14
    simp [decimalLength]
  · change decimalLength 56541001004565=14
    simp [decimalLength]
  · change decimalLength 113081011019130=15
    simp [decimalLength]
  · change decimalLength 144991121199441=15
    simp [decimalLength]
  · change decimalLength 9994095000015=13
    simp [decimalLength]
  · change decimalLength 15094100905014=14
    simp [decimalLength]
  · change decimalLength 56145001054065=14
    simp [decimalLength]
  · change decimalLength 112190011108230=15
    simp [decimalLength]
  · change decimalLength 144991121199441=15
    simp [decimalLength]
#print axioms root_widths5

theorem root_widths6:
  decimalLength (orbit 9904990050005 0)=13 ∧
  decimalLength (orbit 9904990050005 1)=14 ∧
  decimalLength (orbit 9904990050005 2)=14 ∧
  decimalLength (orbit 9904990050005 3)=15 ∧
  decimalLength (orbit 9904990050005 4)=15 ∧
  decimalLength (orbit 9909990009005 0)=13 ∧
  decimalLength (orbit 9909990009005 1)=14 ∧
  decimalLength (orbit 9909990009005 2)=14 ∧
  decimalLength (orbit 9909990009005 3)=15 ∧
  decimalLength (orbit 9909990009005 4)=15:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change decimalLength 9904990050005=13
    simp [decimalLength]
  · change decimalLength 14905491044104=14
    simp [decimalLength]
  · change decimalLength 55049510495045=14
    simp [decimalLength]
  · change decimalLength 109108912089100=15
    simp [decimalLength]
  · change decimalLength 111089131891001=15
    simp [decimalLength]
  · change decimalLength 9909990009005=13
    simp [decimalLength]
  · change decimalLength 14918991008104=14
    simp [decimalLength]
  · change decimalLength 55099010990045=14
    simp [decimalLength]
  · change decimalLength 109108912089100=15
    simp [decimalLength]
  · change decimalLength 111089131891001=15
    simp [decimalLength]
#print axioms root_widths6

theorem root_widths7:
  decimalLength (orbit 914100000005 0)=12 ∧
  decimalLength (orbit 914100000005 1)=13 ∧
  decimalLength (orbit 914100000005 2)=13 ∧
  decimalLength (orbit 914100000005 3)=14 ∧
  decimalLength (orbit 914100000005 4)=14 ∧
  decimalLength (orbit 999500000015 0)=12 ∧
  decimalLength (orbit 999500000015 1)=13 ∧
  decimalLength (orbit 999500000015 2)=13 ∧
  decimalLength (orbit 999500000015 3)=14 ∧
  decimalLength (orbit 999500000015 4)=14:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change decimalLength 914100000005=12
    simp [decimalLength]
  · change decimalLength 1414100001424=13
    simp [decimalLength]
  · change decimalLength 5655100015565=13
    simp [decimalLength]
  · change decimalLength 11310200031130=14
    simp [decimalLength]
  · change decimalLength 14423200232441=14
    simp [decimalLength]
  · change decimalLength 999500000015=12
    simp [decimalLength]
  · change decimalLength 1509500006014=13
    simp [decimalLength]
  · change decimalLength 5615500065065=13
    simp [decimalLength]
  · change decimalLength 11221100120230=14
    simp [decimalLength]
  · change decimalLength 14423200232441=14
    simp [decimalLength]
#print axioms root_widths7

theorem root_widths8:
  decimalLength (orbit 94063400006 0)=11 ∧
  decimalLength (orbit 94063400006 1)=12 ∧
  decimalLength (orbit 94063400006 2)=12 ∧
  decimalLength (orbit 94063400006 3)=13 ∧
  decimalLength (orbit 94063400006 4)=13 ∧
  decimalLength (orbit 94513400006 0)=11 ∧
  decimalLength (orbit 94513400006 1)=12 ∧
  decimalLength (orbit 94513400006 2)=12 ∧
  decimalLength (orbit 94513400006 3)=13 ∧
  decimalLength (orbit 94513400006 4)=13:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change decimalLength 94063400006=11
    simp [decimalLength]
  · change decimalLength 154063836055=12
    simp [decimalLength]
  · change decimalLength 704702196506=12
    simp [decimalLength]
  · change decimalLength 1310393403913=13
    simp [decimalLength]
  · change decimalLength 4503437334044=13
    simp [decimalLength]
  · change decimalLength 94513400006=11
    simp [decimalLength]
  · change decimalLength 154513831555=12
    simp [decimalLength]
  · change decimalLength 709652147006=12
    simp [decimalLength]
  · change decimalLength 1310393403913=13
    simp [decimalLength]
  · change decimalLength 4503437334044=13
    simp [decimalLength]
#print axioms root_widths8

theorem root_widths9:
  decimalLength (orbit 914200000005 0)=12 ∧
  decimalLength (orbit 914200000005 1)=13 ∧
  decimalLength (orbit 914200000005 2)=13 ∧
  decimalLength (orbit 914200000005 3)=14 ∧
  decimalLength (orbit 914200000005 4)=14 ∧
  decimalLength (orbit 999600000015 0)=12 ∧
  decimalLength (orbit 999600000015 1)=13 ∧
  decimalLength (orbit 999600000015 2)=13 ∧
  decimalLength (orbit 999600000015 3)=14 ∧
  decimalLength (orbit 999600000015 4)=14:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change decimalLength 914200000005=12
    simp [decimalLength]
  · change decimalLength 1414200002424=13
    simp [decimalLength]
  · change decimalLength 5656200026565=13
    simp [decimalLength]
  · change decimalLength 11312400053130=14
    simp [decimalLength]
  · change decimalLength 14447400474441=14
    simp [decimalLength]
  · change decimalLength 999600000015=12
    simp [decimalLength]
  · change decimalLength 1509600007014=13
    simp [decimalLength]
  · change decimalLength 5616600076065=13
    simp [decimalLength]
  · change decimalLength 11223300142230=14
    simp [decimalLength]
  · change decimalLength 14447400474441=14
    simp [decimalLength]
#print axioms root_widths9

theorem root_widths10:
  decimalLength (orbit 94072400006 0)=11 ∧
  decimalLength (orbit 94072400006 1)=12 ∧
  decimalLength (orbit 94072400006 2)=12 ∧
  decimalLength (orbit 94072400006 3)=13 ∧
  decimalLength (orbit 94072400006 4)=13 ∧
  decimalLength (orbit 94522400006 0)=11 ∧
  decimalLength (orbit 94522400006 1)=12 ∧
  decimalLength (orbit 94522400006 2)=12 ∧
  decimalLength (orbit 94522400006 3)=13 ∧
  decimalLength (orbit 94522400006 4)=13:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change decimalLength 94072400006=11
    simp [decimalLength]
  · change decimalLength 154072827055=12
    simp [decimalLength]
  · change decimalLength 704801097506=12
    simp [decimalLength]
  · change decimalLength 1310591205913=13
    simp [decimalLength]
  · change decimalLength 4505613156044=13
    simp [decimalLength]
  · change decimalLength 94522400006=11
    simp [decimalLength]
  · change decimalLength 154522822555=12
    simp [decimalLength]
  · change decimalLength 709751048006=12
    simp [decimalLength]
  · change decimalLength 1310591205913=13
    simp [decimalLength]
  · change decimalLength 4505613156044=13
    simp [decimalLength]
#print axioms root_widths10

theorem root_widths11:
  decimalLength (orbit 914300000005 0)=12 ∧
  decimalLength (orbit 914300000005 1)=13 ∧
  decimalLength (orbit 914300000005 2)=13 ∧
  decimalLength (orbit 914300000005 3)=14 ∧
  decimalLength (orbit 914300000005 4)=14 ∧
  decimalLength (orbit 999700000015 0)=12 ∧
  decimalLength (orbit 999700000015 1)=13 ∧
  decimalLength (orbit 999700000015 2)=13 ∧
  decimalLength (orbit 999700000015 3)=14 ∧
  decimalLength (orbit 999700000015 4)=14:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change decimalLength 914300000005=12
    simp [decimalLength]
  · change decimalLength 1414300003424=13
    simp [decimalLength]
  · change decimalLength 5657300037565=13
    simp [decimalLength]
  · change decimalLength 11314600075130=14
    simp [decimalLength]
  · change decimalLength 14471600716441=14
    simp [decimalLength]
  · change decimalLength 999700000015=12
    simp [decimalLength]
  · change decimalLength 1509700008014=13
    simp [decimalLength]
  · change decimalLength 5617700087065=13
    simp [decimalLength]
  · change decimalLength 11225500164230=14
    simp [decimalLength]
  · change decimalLength 14471600716441=14
    simp [decimalLength]
#print axioms root_widths11

theorem root_widths12:
  decimalLength (orbit 9408181000006 0)=13 ∧
  decimalLength (orbit 9408181000006 1)=14 ∧
  decimalLength (orbit 9408181000006 2)=14 ∧
  decimalLength (orbit 9408181000006 3)=15 ∧
  decimalLength (orbit 9408181000006 4)=15 ∧
  decimalLength (orbit 9453181000006 0)=13 ∧
  decimalLength (orbit 9453181000006 1)=14 ∧
  decimalLength (orbit 9453181000006 2)=14 ∧
  decimalLength (orbit 9453181000006 3)=15 ∧
  decimalLength (orbit 9453181000006 4)=15:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change decimalLength 9408181000006=13
    simp [decimalLength]
  · change decimalLength 15408182818055=14
    simp [decimalLength]
  · change decimalLength 70490010998506=14
    simp [decimalLength]
  · change decimalLength 131079912007913=15
    simp [decimalLength]
  · change decimalLength 450780131978044=15
    simp [decimalLength]
  · change decimalLength 9453181000006=13
    simp [decimalLength]
  · change decimalLength 15453182813555=14
    simp [decimalLength]
  · change decimalLength 70985010949006=14
    simp [decimalLength]
  · change decimalLength 131079912007913=15
    simp [decimalLength]
  · change decimalLength 450780131978044=15
    simp [decimalLength]
#print axioms root_widths12

theorem root_widths13:
  decimalLength (orbit 9441000006 0)=10 ∧
  decimalLength (orbit 9441000006 1)=11 ∧
  decimalLength (orbit 9441000006 2)=11 ∧
  decimalLength (orbit 9441000006 3)=12 ∧
  decimalLength (orbit 9441000006 4)=12 ∧
  decimalLength (orbit 9899001006 0)=10 ∧
  decimalLength (orbit 9899001006 1)=11 ∧
  decimalLength (orbit 9899001006 2)=11 ∧
  decimalLength (orbit 9899001006 3)=12 ∧
  decimalLength (orbit 9899001006 4)=12:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change decimalLength 9441000006=10
    simp [decimalLength]
  · change decimalLength 15441001455=11
    simp [decimalLength]
  · change decimalLength 70851015906=11
    simp [decimalLength]
  · change decimalLength 131802031713=12
    simp [decimalLength]
  · change decimalLength 448932239844=12
    simp [decimalLength]
  · change decimalLength 9899001006=10
    simp [decimalLength]
  · change decimalLength 15900010995=11
    simp [decimalLength]
  · change decimalLength 75801011946=11
    simp [decimalLength]
  · change decimalLength 140712022803=12
    simp [decimalLength]
  · change decimalLength 448932239844=12
    simp [decimalLength]
#print axioms root_widths13


/-- Original finite antecedent, not merely a synthetic shadow:
the checkpoint follows a true G then F at the encoded width. -/
def Rooted (xs:List Nat)(c:Option Nat):Prop:=
  ∃n:Nat,0<n∧decimalLength n=kLen xs c∧
    decimalLength (orbit n 1)=kLen xs c+1∧
    decimalLength (orbit n 2)=kLen xs c+1∧
    orbit n 2=11*kVal xs c

def RootedCollide (pre x y post:List Nat)(c:Option Nat)(dest:List Nat)(d:Option Nat):Prop:=
  Collide pre x y post c dest d∧Rooted (pre++x++post) c∧Rooted (pre++y++post) c

theorem rooted_col0:RootedCollide [5] [4,9] [9,4] [5,4] (some 0) [2,11,7,9,9,9] (none):=by
  refine ⟨col0,?_,?_⟩
  · refine ⟨94954000005,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 94954000005=11
      simp [decimalLength]
    · change decimalLength 144954045954=12
      simp [decimalLength]
    · change decimalLength 604494505395=12
      simp [decimalLength]
  · refine ⟨99454000095,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 99454000095=11
      simp [decimalLength]
    · change decimalLength 158454045594=12
      simp [decimalLength]
    · change decimalLength 653994500445=12
      simp [decimalLength]
#print axioms rooted_col0

theorem rooted_col1:RootedCollide [5] [4,10] [9,4] [10] (some 1) [2,11,8,9,1] (none):=by
  refine ⟨col1,?_,?_⟩
  · refine ⟨949950005,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 949950005=9
      simp [decimalLength]
    · change decimalLength 1450009954=10
      simp [decimalLength]
    · change decimalLength 6049010495=10
      simp [decimalLength]
  · refine ⟨994950095,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 994950095=9
      simp [decimalLength]
    · change decimalLength 1585009594=10
      simp [decimalLength]
    · change decimalLength 6544015445=10
      simp [decimalLength]
#print axioms rooted_col1

theorem rooted_col2:RootedCollide [6,4] [0,5] [5,0] [4] (some 6) [4,0,10,2,11,1] (none):=by
  refine ⟨col2,?_,?_⟩
  · refine ⟨94054300006,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 94054300006=11
      simp [decimalLength]
    · change decimalLength 154054645055=12
      simp [decimalLength]
    · change decimalLength 704601095506=12
      simp [decimalLength]
  · refine ⟨94504300006,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 94504300006=11
      simp [decimalLength]
    · change decimalLength 154504640555=12
      simp [decimalLength]
    · change decimalLength 709551046006=12
      simp [decimalLength]
#print axioms rooted_col2

theorem rooted_col3:RootedCollide [6,4] [0,5] [5,11] [11] (some 0) [4,0,10,1,11,1] (none):=by
  refine ⟨col3,?_,?_⟩
  · refine ⟨94099005006,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 94099005006=11
      simp [decimalLength]
    · change decimalLength 154149104055=12
      simp [decimalLength]
    · change decimalLength 704551045506=12
      simp [decimalLength]
  · refine ⟨94999000506,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 94999000506=11
      simp [decimalLength]
    · change decimalLength 155499100455=12
      simp [decimalLength]
    · change decimalLength 709501095006=12
      simp [decimalLength]
#print axioms rooted_col3

theorem rooted_col4:RootedCollide [5,0,10] [10,5] [5,0] [4] (some 6) [1,2,0,10,1,11,1] (none):=by
  refine ⟨col4,?_,?_⟩
  · refine ⟨9099943050005,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 9099943050005=13
      simp [decimalLength]
    · change decimalLength 14100446549914=14
      simp [decimalLength]
    · change decimalLength 56095010950055=14
      simp [decimalLength]
  · refine ⟨9099043005005,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 9099043005005=13
      simp [decimalLength]
    · change decimalLength 14104046414914=14
      simp [decimalLength]
    · change decimalLength 56045510455055=14
      simp [decimalLength]
#print axioms rooted_col4

theorem rooted_col5:RootedCollide [5,1] [4,0] [11,4] [0,10] (some 1) [1,3,1,8,1,0,1] (none):=by
  refine ⟨col5,?_,?_⟩
  · refine ⟨9140095000005,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 9140095000005=13
      simp [decimalLength]
    · change decimalLength 14140100900424=14
      simp [decimalLength]
    · change decimalLength 56541001004565=14
      simp [decimalLength]
  · refine ⟨9994095000015,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 9994095000015=13
      simp [decimalLength]
    · change decimalLength 15094100905014=14
      simp [decimalLength]
    · change decimalLength 56145001054065=14
      simp [decimalLength]
#print axioms rooted_col5

theorem rooted_col6:RootedCollide [5,11,0] [4,5] [9,11] [11] (some 0) [1,11,0,10,9,11,1] (none):=by
  refine ⟨col6,?_,?_⟩
  · refine ⟨9904990050005,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 9904990050005=13
      simp [decimalLength]
    · change decimalLength 14905491044104=14
      simp [decimalLength]
    · change decimalLength 55049510495045=14
      simp [decimalLength]
  · refine ⟨9909990009005,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 9909990009005=13
      simp [decimalLength]
    · change decimalLength 14918991008104=14
      simp [decimalLength]
    · change decimalLength 55099010990045=14
      simp [decimalLength]
#print axioms rooted_col6

theorem rooted_col7:RootedCollide [5,1] [4,1] [11,5] [0,0] (none) [1,3,1,1,2,0] (some 0):=by
  refine ⟨col7,?_,?_⟩
  · refine ⟨914100000005,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 914100000005=12
      simp [decimalLength]
    · change decimalLength 1414100001424=13
      simp [decimalLength]
    · change decimalLength 5655100015565=13
      simp [decimalLength]
  · refine ⟨999500000015,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 999500000015=12
      simp [decimalLength]
    · change decimalLength 1509500006014=13
      simp [decimalLength]
    · change decimalLength 5615500065065=13
      simp [decimalLength]
#print axioms rooted_col7

theorem rooted_col8:RootedCollide [6,4] [0,6] [5,1] [3] (some 8) [4,0,10,4,11,3] (none):=by
  refine ⟨col8,?_,?_⟩
  · refine ⟨94063400006,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 94063400006=11
      simp [decimalLength]
    · change decimalLength 154063836055=12
      simp [decimalLength]
    · change decimalLength 704702196506=12
      simp [decimalLength]
  · refine ⟨94513400006,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 94513400006=11
      simp [decimalLength]
    · change decimalLength 154513831555=12
      simp [decimalLength]
    · change decimalLength 709652147006=12
      simp [decimalLength]
#print axioms rooted_col8

theorem rooted_col9:RootedCollide [5,1] [4,2] [11,6] [0,0] (none) [1,3,1,3,4,0] (some 0):=by
  refine ⟨col9,?_,?_⟩
  · refine ⟨914200000005,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 914200000005=12
      simp [decimalLength]
    · change decimalLength 1414200002424=13
      simp [decimalLength]
    · change decimalLength 5656200026565=13
      simp [decimalLength]
  · refine ⟨999600000015,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 999600000015=12
      simp [decimalLength]
    · change decimalLength 1509600007014=13
      simp [decimalLength]
    · change decimalLength 5616600076065=13
      simp [decimalLength]
#print axioms rooted_col9

theorem rooted_col10:RootedCollide [6,4] [0,7] [5,2] [2] (some 8) [4,0,10,6,11,1] (none):=by
  refine ⟨col10,?_,?_⟩
  · refine ⟨94072400006,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 94072400006=11
      simp [decimalLength]
    · change decimalLength 154072827055=12
      simp [decimalLength]
    · change decimalLength 704801097506=12
      simp [decimalLength]
  · refine ⟨94522400006,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 94522400006=11
      simp [decimalLength]
    · change decimalLength 154522822555=12
      simp [decimalLength]
    · change decimalLength 709751048006=12
      simp [decimalLength]
#print axioms rooted_col10

theorem rooted_col11:RootedCollide [5,1] [4,3] [11,7] [0,0] (none) [1,3,1,5,6,0] (some 0):=by
  refine ⟨col11,?_,?_⟩
  · refine ⟨914300000005,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 914300000005=12
      simp [decimalLength]
    · change decimalLength 1414300003424=13
      simp [decimalLength]
    · change decimalLength 5657300037565=13
      simp [decimalLength]
  · refine ⟨999700000015,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 999700000015=12
      simp [decimalLength]
    · change decimalLength 1509700008014=13
      simp [decimalLength]
    · change decimalLength 5617700087065=13
      simp [decimalLength]
#print axioms rooted_col11

theorem rooted_col12:RootedCollide [6,4] [0,8] [5,3] [1,8] (some 2) [4,0,10,8,11,11,1] (none):=by
  refine ⟨col12,?_,?_⟩
  · refine ⟨9408181000006,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 9408181000006=13
      simp [decimalLength]
    · change decimalLength 15408182818055=14
      simp [decimalLength]
    · change decimalLength 70490010998506=14
      simp [decimalLength]
  · refine ⟨9453181000006,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 9453181000006=13
      simp [decimalLength]
    · change decimalLength 15453182813555=14
      simp [decimalLength]
    · change decimalLength 70985010949006=14
      simp [decimalLength]
#print axioms rooted_col12

theorem rooted_col13:RootedCollide [6] [4,4] [8,10] [1,0] (none) [4,0,8,1,2] (some 0):=by
  refine ⟨col13,?_,?_⟩
  · refine ⟨9441000006,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 9441000006=10
      simp [decimalLength]
    · change decimalLength 15441001455=11
      simp [decimalLength]
    · change decimalLength 70851015906=11
      simp [decimalLength]
  · refine ⟨9899001006,by decide,?_,?_,?_,by decide +kernel⟩
    · change decimalLength 9899001006=10
      simp [decimalLength]
    · change decimalLength 15900010995=11
      simp [decimalLength]
    · change decimalLength 75801011946=11
      simp [decimalLength]
#print axioms rooted_col13

end Fusion196.GrowthGroupCollisions
