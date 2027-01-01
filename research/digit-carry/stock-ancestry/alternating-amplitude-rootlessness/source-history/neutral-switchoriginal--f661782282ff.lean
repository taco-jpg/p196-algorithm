import P196.FoldedCarryTransducer.Definitions

/-! Original physical eight-clock neutral-switch family. Each
stage factors into 7 fixed exterior columns, k repetitions of an
8-column exact temporal return block, and a true finite suffix.
No conjectural cap or independent center port is used. -/
namespace Fusion196.NeutralSwitchCompleteFamily
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000

inductive Walk : State→State→List Nat→List Nat→Prop
  | nil (s:State):Walk s s [] []
  | cons {s t u:State} {x:Nat} {xs ys:List Nat}:
      Transition s x t→Walk t u xs ys→
      Walk s u (x::xs) (emit s x t.high::ys)

theorem appendWalk {s t u:State} {xs ys us vs:List Nat}
    (h:Walk s t xs ys) (g:Walk t u us vs):
    Walk s u (xs++us) (ys++vs):=by
  induction h with
  | nil _=>exact g
  | cons he hw ih=>exact Walk.cons he (ih g)

def copies (u:List Nat):Nat→List Nat
  | 0=>[]
  | k+1=>u++copies u k

theorem repeatWalk {s:State} {u v:List Nat} (h:Walk s s u v) (k:Nat):
    Walk s s (copies u k) (copies v k):=by
  induction k with
  | zero=>exact Walk.nil s
  | succ k ih=>exact appendWalk h ih

def outerPrefix (t:Nat):List Nat := ([[9,14,2,3,0,9,11],[10,4,7,5,3,10,1],[1,5,11,12,8,4,2],[2,11,3,5,17,8,4],[5,2,7,11,14,17,9],[10,4,15,3,10,15,9],[1,5,10,9,4,7,5],[2,11,0,9,9,14,11],[5,2,2,9,9,9,4]] : List (List Nat)).getD t []
def body (t:Nat):List Nat := ([[2,1,0,1,3,0,9,11],[4,3,1,1,4,3,10,1],[5,7,4,2,5,7,4,2],[10,14,8,4,10,14,8,4],[1,9,17,9,1,9,17,9],[4,9,14,9,4,9,14,9],[14,14,4,4,14,14,4,4],[9,9,9,9,9,9,9,9],[0,0,0,0,0,0,0,0]] : List (List Nat)).getD t []
def suffix (t:Nat):List Nat := ([[2],[4,9],[5,13],[11,7],[2,16],[6,13],[16,10,9],[13,2,0],[7,5,0]] : List (List Nat)).getD t []
def center (t:Nat):Option Nat := ([some 16,none,some 18,some 18,some 16,some 14,none,none,none] : List (Option Nat)).getD t none
def row (t k:Nat):Word:=⟨outerPrefix t++copies (body t) k++suffix t,center t⟩

def CompleteStep (a b:Word):Prop:=
  ∃ f s ys,f≤1 ∧ Walk (initial f) s a.pairs ys ∧ Terminal s a.center ∧
    ys++(terminalExtra s a.center).toList=b.pairs ∧
    terminalCenter s a.center=b.center

theorem prefixWalk0:Walk (initial 1) (⟨1,1,0,1,true⟩:State) (outerPrefix 0) (outerPrefix 1):=
  (Walk.cons (t:=(⟨1,0,1,0,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,1,0,4,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,0,2,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,0,3,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,1,1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,1,0,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,1,0,1,true⟩:State)) (by decide +kernel) (Walk.nil (⟨1,1,0,1,true⟩:State)))))))))

theorem bodyWalk0:Walk (⟨1,1,0,1,true⟩:State) (⟨1,1,0,1,true⟩:State) (body 0) (body 1):=
  (Walk.cons (t:=(⟨1,0,0,2,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,0,1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,0,0,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,0,1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,0,3,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,1,1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,1,0,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,1,0,1,true⟩:State)) (by decide +kernel) (Walk.nil (⟨1,1,0,1,true⟩:State))))))))))

theorem suffixWalk0:Walk (⟨1,1,0,1,true⟩:State) (⟨1,0,1,3,true⟩:State) (suffix 0) [4]:=
  (Walk.cons (t:=(⟨1,0,1,3,true⟩:State)) (by decide +kernel) (Walk.nil (⟨1,0,1,3,true⟩:State)))

theorem step0 (k:Nat):CompleteStep (row 0 k) (row 1 k):=by
  refine ⟨1,(⟨1,0,1,3,true⟩:State),outerPrefix 1++copies (body 1) k++[4],by decide,?_,?_,?_,?_⟩
  · exact appendWalk (appendWalk prefixWalk0 (repeatWalk bodyWalk0 k)) suffixWalk0
  · change Terminal (⟨1,0,1,3,true⟩:State) (center 0)
    decide
  · change (outerPrefix 1++copies (body 1) k++[4])++
        (terminalExtra (⟨1,0,1,3,true⟩:State) (center 0)).toList =
        outerPrefix 1++copies (body 1) k++suffix 1
    simp only [List.append_assoc] <;> rfl
  · change terminalCenter (⟨1,0,1,3,true⟩:State) (center 0)=center 1
    decide

theorem prefixWalk1:Walk (initial 1) (⟨1,0,0,1,true⟩:State) (outerPrefix 1) (outerPrefix 2):=
  (Walk.cons (t:=(⟨1,1,0,0,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,0,4,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,0,7,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,0,5,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,1,4,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,1,0,0,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,0,1,true⟩:State)) (by decide +kernel) (Walk.nil (⟨1,0,0,1,true⟩:State)))))))))

theorem bodyWalk1:Walk (⟨1,0,0,1,true⟩:State) (⟨1,0,0,1,true⟩:State) (body 1) (body 2):=
  (Walk.cons (t:=(⟨1,0,0,4,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,0,3,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,0,1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,0,1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,0,4,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,1,4,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,1,0,0,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,0,1,true⟩:State)) (by decide +kernel) (Walk.nil (⟨1,0,0,1,true⟩:State))))))))))

theorem suffixWalk1:Walk (⟨1,0,0,1,true⟩:State) (⟨1,0,0,9,true⟩:State) (suffix 1) [5,13]:=
  (Walk.cons (t:=(⟨1,0,0,4,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,0,9,true⟩:State)) (by decide +kernel) (Walk.nil (⟨1,0,0,9,true⟩:State))))

theorem step1 (k:Nat):CompleteStep (row 1 k) (row 2 k):=by
  refine ⟨1,(⟨1,0,0,9,true⟩:State),outerPrefix 2++copies (body 2) k++[5,13],by decide,?_,?_,?_,?_⟩
  · exact appendWalk (appendWalk prefixWalk1 (repeatWalk bodyWalk1 k)) suffixWalk1
  · change Terminal (⟨1,0,0,9,true⟩:State) (center 1)
    decide
  · change (outerPrefix 2++copies (body 2) k++[5,13])++
        (terminalExtra (⟨1,0,0,9,true⟩:State) (center 1)).toList =
        outerPrefix 2++copies (body 2) k++suffix 2
    simp only [List.append_assoc] <;> rfl
  · change terminalCenter (⟨1,0,0,9,true⟩:State) (center 1)=center 2
    decide

theorem prefixWalk2:Walk (initial 0) (⟨0,0,0,-1,true⟩:State) (outerPrefix 2) (outerPrefix 3):=
  (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide +kernel) (Walk.nil (⟨0,0,0,-1,true⟩:State)))))))))

theorem bodyWalk2:Walk (⟨0,0,0,-1,true⟩:State) (⟨0,0,0,-1,true⟩:State) (body 2) (body 3):=
  (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide +kernel) (Walk.nil (⟨0,0,0,-1,true⟩:State))))))))))

theorem suffixWalk2:Walk (⟨0,0,0,-1,true⟩:State) (⟨0,1,1,-1,true⟩:State) (suffix 2) [11,7]:=
  (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide +kernel) (Walk.nil (⟨0,1,1,-1,true⟩:State))))

theorem step2 (k:Nat):CompleteStep (row 2 k) (row 3 k):=by
  refine ⟨0,(⟨0,1,1,-1,true⟩:State),outerPrefix 3++copies (body 3) k++[11,7],by decide,?_,?_,?_,?_⟩
  · exact appendWalk (appendWalk prefixWalk2 (repeatWalk bodyWalk2 k)) suffixWalk2
  · change Terminal (⟨0,1,1,-1,true⟩:State) (center 2)
    decide
  · change (outerPrefix 3++copies (body 3) k++[11,7])++
        (terminalExtra (⟨0,1,1,-1,true⟩:State) (center 2)).toList =
        outerPrefix 3++copies (body 3) k++suffix 3
    simp only [List.append_assoc] <;> rfl
  · change terminalCenter (⟨0,1,1,-1,true⟩:State) (center 2)=center 3
    decide

theorem prefixWalk3:Walk (initial 0) (⟨0,0,1,-1,true⟩:State) (outerPrefix 3) (outerPrefix 4):=
  (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.nil (⟨0,0,1,-1,true⟩:State)))))))))

theorem bodyWalk3:Walk (⟨0,0,1,-1,true⟩:State) (⟨0,0,1,-1,true⟩:State) (body 3) (body 4):=
  (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.nil (⟨0,0,1,-1,true⟩:State))))))))))

theorem suffixWalk3:Walk (⟨0,0,1,-1,true⟩:State) (⟨0,0,1,-1,true⟩:State) (suffix 3) [2,16]:=
  (Walk.cons (t:=(⟨0,1,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.nil (⟨0,0,1,-1,true⟩:State))))

theorem step3 (k:Nat):CompleteStep (row 3 k) (row 4 k):=by
  refine ⟨0,(⟨0,0,1,-1,true⟩:State),outerPrefix 4++copies (body 4) k++[2,16],by decide,?_,?_,?_,?_⟩
  · exact appendWalk (appendWalk prefixWalk3 (repeatWalk bodyWalk3 k)) suffixWalk3
  · change Terminal (⟨0,0,1,-1,true⟩:State) (center 3)
    decide
  · change (outerPrefix 4++copies (body 4) k++[2,16])++
        (terminalExtra (⟨0,0,1,-1,true⟩:State) (center 3)).toList =
        outerPrefix 4++copies (body 4) k++suffix 4
    simp only [List.append_assoc] <;> rfl
  · change terminalCenter (⟨0,0,1,-1,true⟩:State) (center 3)=center 4
    decide

theorem prefixWalk4:Walk (initial 0) (⟨0,1,0,-1,true⟩:State) (outerPrefix 4) (outerPrefix 5):=
  (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,0,-1,true⟩:State)) (by decide +kernel) (Walk.nil (⟨0,1,0,-1,true⟩:State)))))))))

theorem bodyWalk4:Walk (⟨0,1,0,-1,true⟩:State) (⟨0,1,0,-1,true⟩:State) (body 4) (body 5):=
  (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,0,-1,true⟩:State)) (by decide +kernel) (Walk.nil (⟨0,1,0,-1,true⟩:State))))))))))

theorem suffixWalk4:Walk (⟨0,1,0,-1,true⟩:State) (⟨0,1,1,-1,true⟩:State) (suffix 4) [6,13]:=
  (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide +kernel) (Walk.nil (⟨0,1,1,-1,true⟩:State))))

theorem step4 (k:Nat):CompleteStep (row 4 k) (row 5 k):=by
  refine ⟨0,(⟨0,1,1,-1,true⟩:State),outerPrefix 5++copies (body 5) k++[6,13],by decide,?_,?_,?_,?_⟩
  · exact appendWalk (appendWalk prefixWalk4 (repeatWalk bodyWalk4 k)) suffixWalk4
  · change Terminal (⟨0,1,1,-1,true⟩:State) (center 4)
    decide
  · change (outerPrefix 5++copies (body 5) k++[6,13])++
        (terminalExtra (⟨0,1,1,-1,true⟩:State) (center 4)).toList =
        outerPrefix 5++copies (body 5) k++suffix 5
    simp only [List.append_assoc] <;> rfl
  · change terminalCenter (⟨0,1,1,-1,true⟩:State) (center 4)=center 5
    decide

theorem prefixWalk5:Walk (initial 1) (⟨1,1,0,9,true⟩:State) (outerPrefix 5) (outerPrefix 6):=
  (Walk.cons (t:=(⟨1,1,0,0,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,1,5,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,1,0,5,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,1,4,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,1,1,1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,1,0,5,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,1,0,9,true⟩:State)) (by decide +kernel) (Walk.nil (⟨1,1,0,9,true⟩:State)))))))))

theorem bodyWalk5:Walk (⟨1,1,0,9,true⟩:State) (⟨1,1,0,9,true⟩:State) (body 5) (body 6):=
  (Walk.cons (t:=(⟨1,0,1,5,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,1,0,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,1,0,4,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,1,0,9,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,1,5,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,1,0,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,1,0,4,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,1,0,9,true⟩:State)) (by decide +kernel) (Walk.nil (⟨1,1,0,9,true⟩:State))))))))))

theorem suffixWalk5:Walk (⟨1,1,0,9,true⟩:State) (⟨1,1,1,4,true⟩:State) (suffix 5) [16,10]:=
  (Walk.cons (t:=(⟨1,0,1,7,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,1,1,4,true⟩:State)) (by decide +kernel) (Walk.nil (⟨1,1,1,4,true⟩:State))))

theorem step5 (k:Nat):CompleteStep (row 5 k) (row 6 k):=by
  refine ⟨1,(⟨1,1,1,4,true⟩:State),outerPrefix 6++copies (body 6) k++[16,10],by decide,?_,?_,?_,?_⟩
  · exact appendWalk (appendWalk prefixWalk5 (repeatWalk bodyWalk5 k)) suffixWalk5
  · change Terminal (⟨1,1,1,4,true⟩:State) (center 5)
    decide
  · change (outerPrefix 6++copies (body 6) k++[16,10])++
        (terminalExtra (⟨1,1,1,4,true⟩:State) (center 5)).toList =
        outerPrefix 6++copies (body 6) k++suffix 6
    simp only [List.append_assoc] <;> rfl
  · change terminalCenter (⟨1,1,1,4,true⟩:State) (center 5)=center 6
    decide

theorem prefixWalk6:Walk (initial 0) (⟨0,0,1,-1,true⟩:State) (outerPrefix 6) (outerPrefix 7):=
  (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.nil (⟨0,0,1,-1,true⟩:State)))))))))

theorem bodyWalk6:Walk (⟨0,0,1,-1,true⟩:State) (⟨0,0,1,-1,true⟩:State) (body 6) (body 7):=
  (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.nil (⟨0,0,1,-1,true⟩:State))))))))))

theorem suffixWalk6:Walk (⟨0,0,1,-1,true⟩:State) (⟨0,1,1,-1,true⟩:State) (suffix 6) [13,2,0]:=
  (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide +kernel) (Walk.nil (⟨0,1,1,-1,true⟩:State)))))

theorem step6 (k:Nat):CompleteStep (row 6 k) (row 7 k):=by
  refine ⟨0,(⟨0,1,1,-1,true⟩:State),outerPrefix 7++copies (body 7) k++[13,2,0],by decide,?_,?_,?_,?_⟩
  · exact appendWalk (appendWalk prefixWalk6 (repeatWalk bodyWalk6 k)) suffixWalk6
  · change Terminal (⟨0,1,1,-1,true⟩:State) (center 6)
    decide
  · change (outerPrefix 7++copies (body 7) k++[13,2,0])++
        (terminalExtra (⟨0,1,1,-1,true⟩:State) (center 6)).toList =
        outerPrefix 7++copies (body 7) k++suffix 7
    simp only [List.append_assoc] <;> rfl
  · change terminalCenter (⟨0,1,1,-1,true⟩:State) (center 6)=center 7
    decide

theorem prefixWalk7:Walk (initial 0) (⟨0,1,1,-1,true⟩:State) (outerPrefix 7) (outerPrefix 8):=
  (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide +kernel) (Walk.nil (⟨0,1,1,-1,true⟩:State)))))))))

theorem bodyWalk7:Walk (⟨0,1,1,-1,true⟩:State) (⟨0,1,1,-1,true⟩:State) (body 7) (body 8):=
  (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide +kernel) (Walk.nil (⟨0,1,1,-1,true⟩:State))))))))))

theorem suffixWalk7:Walk (⟨0,1,1,-1,true⟩:State) (⟨0,0,0,-1,true⟩:State) (suffix 7) [7,5,0]:=
  (Walk.cons (t:=(⟨0,1,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide +kernel) (Walk.nil (⟨0,0,0,-1,true⟩:State)))))

theorem step7 (k:Nat):CompleteStep (row 7 k) (row 8 k):=by
  refine ⟨0,(⟨0,0,0,-1,true⟩:State),outerPrefix 8++copies (body 8) k++[7,5,0],by decide,?_,?_,?_,?_⟩
  · exact appendWalk (appendWalk prefixWalk7 (repeatWalk bodyWalk7 k)) suffixWalk7
  · change Terminal (⟨0,0,0,-1,true⟩:State) (center 7)
    decide
  · change (outerPrefix 8++copies (body 8) k++[7,5,0])++
        (terminalExtra (⟨0,0,0,-1,true⟩:State) (center 7)).toList =
        outerPrefix 8++copies (body 8) k++suffix 8
    simp only [List.append_assoc] <;> rfl
  · change terminalCenter (⟨0,0,0,-1,true⟩:State) (center 7)=center 8
    decide

theorem all_steps (k t:Nat) (ht:t<8):CompleteStep (row t k) (row (t+1) k):=by
  have h:t=0∨t=1∨t=2∨t=3∨t=4∨t=5∨t=6∨t=7:=by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact step0 k
  · exact step1 k
  · exact step2 k
  · exact step3 k
  · exact step4 k
  · exact step5 k
  · exact step6 k
  · exact step7 k

theorem copies_mem (x:Nat) (u:List Nat) (k:Nat) (h:x∈copies u k):x∈u:=by
  induction k with
  | zero=>simp [copies] at h
  | succ k ih=>
    rcases List.mem_append.mp h with h|h
    · exact h
    · exact ih h

theorem finalLow (k:Nat): (∀x∈(row 8 k).pairs,x≤9) ∧ (row 8 k).center=none:=by
  constructor
  · intro x hx
    change x∈outerPrefix 8++copies (body 8) k++suffix 8 at hx
    rcases List.mem_append.mp hx with h|h
    · rcases List.mem_append.mp h with h|h
      · simp [outerPrefix] at h
        omega
      · have h0:=copies_mem x (body 8) k h
        simp [body] at h0
        omega
    · simp [suffix] at h
      omega
  · rfl

theorem high_before (k t:Nat) (ht:t<8):
    (∃ x∈(row t k).pairs,9<x) ∧ (row t k).pairs.head?≠some 11:=by
  have h:t=0∨t=1∨t=2∨t=3∨t=4∨t=5∨t=6∨t=7:=by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨⟨14, ?_, by decide⟩, ?_⟩
    · simp [row,outerPrefix]
    · simp [row,outerPrefix]
  · refine ⟨⟨10, ?_, by decide⟩, ?_⟩
    · simp [row,outerPrefix]
    · simp [row,outerPrefix]
  · refine ⟨⟨11, ?_, by decide⟩, ?_⟩
    · simp [row,outerPrefix]
    · simp [row,outerPrefix]
  · refine ⟨⟨11, ?_, by decide⟩, ?_⟩
    · simp [row,outerPrefix]
    · simp [row,outerPrefix]
  · refine ⟨⟨11, ?_, by decide⟩, ?_⟩
    · simp [row,outerPrefix]
    · simp [row,outerPrefix]
  · refine ⟨⟨10, ?_, by decide⟩, ?_⟩
    · simp [row,outerPrefix]
    · simp [row,outerPrefix]
  · refine ⟨⟨10, ?_, by decide⟩, ?_⟩
    · simp [row,outerPrefix]
    · simp [row,outerPrefix]
  · refine ⟨⟨11, ?_, by decide⟩, ?_⟩
    · simp [row,outerPrefix]
    · simp [row,outerPrefix]

#print axioms all_steps
#print axioms finalLow
#print axioms high_before
end Fusion196.NeutralSwitchCompleteFamily
