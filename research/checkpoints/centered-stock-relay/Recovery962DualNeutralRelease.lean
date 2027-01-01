import NeutralSwitchPhysicalBridge
namespace Recovery962DualNeutralRelease
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def dec (n:Nat):State:=⟨1,n/20,(n/10)%2,Int.ofNat (n%10),true⟩
def check (s t:State):List Nat→List Nat→List State→Bool
  | [],[],[]=>decide (s=t)
  | a::as,b::bs,p::ps=>decide (Transition s a p) && decide (emit s a p.high=b) && check p t as bs ps
  | _,_,_=>false
theorem check_sound (s t:State) (as bs:List Nat) (ps:List State)
    (h:check s t as bs ps=true):Walk s t as bs:=by
  induction as generalizing s bs ps with
  | nil =>
    cases bs <;> cases ps <;> simp [check] at h
    subst t;exact Walk.nil s
  | cons a as ih =>
    cases bs with
    | nil=>simp [check] at h
    | cons b bs=>
      cases ps with
      | nil=>simp [check] at h
      | cons p ps=>
        simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
        rw [←h.1.2]
        exact Walk.cons h.1.1 (ih p bs ps h.2)
theorem rep (s:State) (x y k:Nat) (h:Transition s x s) (he:emit s x s.high=y):
    Walk s s (List.replicate k x) (List.replicate k y):=by
  subst y
  induction k with
  |zero=>exact Walk.nil s
  |succ k ih=>
    simp only [List.replicate_succ]
    exact Walk.cons h ih
def T0:List Nat:=[1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2]
def T1:List Nat:=[16,11,14,13,14,1,6,7,6,6,5,3,8,16,10,2,9,14,14,10,6,7,11,12,3,12,6,13,13,4,5,5,4,7,3,9,11,3,9,15,16,14,7,4,11,15,8,5,6,8,13,17]
def T2:List Nat:=[17,13,8,6,5,8,15,11,4,7,14,16,15,9,3,11,9,3,7,4,5,5,4,13,13,6,12,3,12,11,7,6,10,14,14,9,2,10,16,8,3,5,6,6,7,6,1,14,13,14,11,16]
def T3:List Nat:=[2,7,4,5,4,17,12,11,12,12,13,15,10,2,8,16,9,4,4,8,12,11,7,6,15,6,12,5,5,14,13,13,14,11,15,9,7,15,9,3,2,4,11,14,7,3,10,13,12,10,5,1]
def A0:List Nat:=[10,13,15,15,16,12,9,16,16,13,9,11,10,17,16,9,18,15,14,18,13,18,14,9,14,16,9,5,10,15,14,16,10,12,10,17,17,9,11,17,16,15,15,15,14,7,9,14,9,13,12,9]
def Ap0:State:=dec 29
theorem Awalk0:Walk (initial 1) Ap0 A0 T0:=by
  exact check_sound _ _ _ _ ([31,34,36,36,37,33,30,37,37,34,30,32,31,38,37,30,39,36,35,39,34,39,35,30,35,26,29,16,31,36,35,37,31,33,31,38,38,30,32,38,37,36,36,36,24,18,10,35,30,34,22,29].map dec) (by decide)
theorem Arep0 (u:Nat):Walk Ap0 Ap0 (List.replicate u 9) (List.replicate u 9):=rep _ _ _ _ (by decide) (by decide)
def A1:List Nat:=[6,14,18,4,9,11,13,12,12,12,11,10,16,18,10,10,17,15,17,11,13,12,17,13,9,2,13,18,13,9,14,9,13,12,9,18,11,10,17,16,18,14,11,11,18,15,11,12,12,14,8,9]
def Ap1:State:=dec 9
theorem Awalk1:Walk Ap0 Ap1 A1 T1:=by
  exact check_sound _ _ _ _ ([17,35,28,15,10,32,34,33,33,33,32,31,37,39,31,31,38,36,38,32,34,33,38,23,29,13,34,39,34,30,35,30,34,33,30,39,32,31,38,37,39,35,32,32,39,36,32,33,33,24,8,9].map dec) (by decide)
theorem Arep1 (v:Nat):Walk Ap1 Ap1 (List.replicate v 9) (List.replicate v 18):=rep _ _ _ _ (by decide) (by decide)
def A2:List Nat:=[8,14,12,12,11,15,18,11,11,14,18,16,17,10,11,18,9,12,13,9,14,9,13,18,13,2,9,13,17,12,13,11,17,15,17,10,10,18,16,10,11,12,12,12,13,11,9,4,18,14,6,9]
def Ap2:State:=dec 10
theorem Awalk2:Walk Ap1 Ap2 A2 T2:=by
  exact check_sound _ _ _ _ ([19,35,33,33,32,36,39,32,32,35,39,37,38,31,32,39,30,33,34,30,35,30,34,39,23,13,10,34,38,33,34,32,38,36,38,31,31,39,37,31,32,33,33,33,34,21,29,15,39,24,17,10].map dec) (by decide)
theorem Arep2 (w:Nat):Walk Ap2 Ap2 (List.replicate w 9) (List.replicate w 9):=rep _ _ _ _ (by decide) (by decide)
def A3:List Nat:=[12,13,9,14,9,7,14,15,15,15,16,17,11,9,17,17,10,12,10,16,14,15,10,5,9,16,14,9,14,18,13,18,14,15,18,9,16,17,10,11,9,13,16,16,9,12,16,15,15,13,10,9]
def Ap3:State:=dec 30
theorem Awalk3:Walk Ap2 Ap3 A3 T3:=by
  exact check_sound _ _ _ _ ([33,34,30,24,29,18,35,36,36,36,37,38,32,30,38,38,31,33,31,37,35,36,20,16,10,37,35,30,35,39,34,39,35,36,39,30,37,38,31,32,30,34,37,37,30,33,37,36,36,34,31,30].map dec) (by decide)
theorem Arep3 (z:Nat):Walk Ap3 Ap3 (List.replicate z 9) (List.replicate z 0):=rep _ _ _ _ (by decide) (by decide)
def B0:List Nat:=[10,13,15,15,16,12,9,16,16,13,9,11,10,17,16,9,18,15,14,18,13,18,14,9,14,16,9,5,10,15,14,16,10,12,10,17,17,9,11,17,16,15,15,15,14,7,9,14,9,13,12,9]
def Bp0:State:=dec 29
theorem Bwalk0:Walk (initial 1) Bp0 B0 T0:=by
  exact check_sound _ _ _ _ ([31,34,36,36,37,33,30,37,37,34,30,32,31,38,37,30,39,36,35,39,34,39,35,30,35,26,29,16,31,36,35,37,31,33,31,38,38,30,32,38,37,36,36,36,24,18,10,35,30,34,22,29].map dec) (by decide)
theorem Brep0 (u:Nat):Walk Bp0 Bp0 (List.replicate u 9) (List.replicate u 9):=rep _ _ _ _ (by decide) (by decide)
def B1:List Nat:=[6,14,18,4,9,11,13,12,12,12,11,10,16,18,10,10,17,15,17,11,13,12,17,13,9,2,13,18,13,9,14,9,13,12,9,18,11,10,17,16,18,14,11,11,18,15,11,12,12,14,17,18]
def Bp1:State:=dec 39
theorem Bwalk1:Walk Bp0 Bp1 B1 T1:=by
  exact check_sound _ _ _ _ ([17,35,28,15,10,32,34,33,33,33,32,31,37,39,31,31,38,36,38,32,34,33,38,23,29,13,34,39,34,30,35,30,34,33,30,39,32,31,38,37,39,35,32,32,39,36,32,33,33,35,38,39].map dec) (by decide)
theorem Brep1 (v:Nat):Walk Bp1 Bp1 (List.replicate v 18) (List.replicate v 18):=rep _ _ _ _ (by decide) (by decide)
def B2:List Nat:=[17,14,12,12,11,15,18,11,11,14,18,16,17,10,11,18,9,12,13,9,14,9,13,18,13,2,9,13,17,12,13,11,17,15,17,10,10,18,16,10,11,12,12,12,13,11,9,4,18,14,6,9]
def Bp2:State:=dec 10
theorem Bwalk2:Walk Bp1 Bp2 B2 T2:=by
  exact check_sound _ _ _ _ ([38,35,33,33,32,36,39,32,32,35,39,37,38,31,32,39,30,33,34,30,35,30,34,39,23,13,10,34,38,33,34,32,38,36,38,31,31,39,37,31,32,33,33,33,34,21,29,15,39,24,17,10].map dec) (by decide)
theorem Brep2 (w:Nat):Walk Bp2 Bp2 (List.replicate w 9) (List.replicate w 9):=rep _ _ _ _ (by decide) (by decide)
def B3:List Nat:=[12,13,9,14,9,7,14,15,15,15,16,17,11,9,17,17,10,12,10,16,14,15,10,5,9,16,14,9,14,18,13,18,14,15,18,9,16,17,10,11,9,13,16,16,9,12,16,15,15,13,10,0]
def Bp3:State:=dec 0
theorem Bwalk3:Walk Bp2 Bp3 B3 T3:=by
  exact check_sound _ _ _ _ ([33,34,30,24,29,18,35,36,36,36,37,38,32,30,38,38,31,33,31,37,35,36,20,16,10,37,35,30,35,39,34,39,35,36,39,30,37,38,31,32,30,34,37,37,30,33,37,36,36,34,20,0].map dec) (by decide)
theorem Brep3 (z:Nat):Walk Bp3 Bp3 (List.replicate z 0) (List.replicate z 0):=rep _ _ _ _ (by decide) (by decide)
def target (u v w z:Nat):Word:=⟨T0++List.replicate u 9++T1++List.replicate v 18++T2++List.replicate w 9++T3++List.replicate z 0,some 0⟩
def neutralSource (u v w z:Nat):Word:=⟨A0++List.replicate u 9++A1++List.replicate v 9++A2++List.replicate w 9++A3++List.replicate z 9,none⟩
def extremeSource (u v w z:Nat):Word:=⟨B0++List.replicate u 9++B1++List.replicate v 18++B2++List.replicate w 9++B3++List.replicate z 0,none⟩
theorem A_step (u v w z:Nat):CompleteStep (neutralSource u v w z) (target u v w z):=by
  refine ⟨1,Ap3,(target u v w z).pairs ,by decide,?_,?_,?_,?_⟩
  · simpa only [neutralSource,target,List.append_assoc] using appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (Awalk0) (Arep0 u)) Awalk1) (Arep1 v)) Awalk2) (Arep2 w)) Awalk3) (Arep3 z)
  · change Terminal Ap3 none
    decide
  · change (target u v w z).pairs++(terminalExtra Ap3 (none : Option Nat)).toList=(target u v w z).pairs
    have he:terminalExtra Ap3 (none : Option Nat)=none:=by decide
    simp [he]
  · change terminalCenter Ap3 none=some 0
    decide
theorem B_step (u v w z:Nat):CompleteStep (extremeSource u v w z) (target u v w z):=by
  refine ⟨1,Bp3,(target u v w z).pairs ,by decide,?_,?_,?_,?_⟩
  · simpa only [extremeSource,target,List.append_assoc] using appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (Bwalk0) (Brep0 u)) Bwalk1) (Brep1 v)) Bwalk2) (Brep2 w)) Bwalk3) (Brep3 z)
  · change Terminal Bp3 none
    decide
  · change (target u v w z).pairs++(terminalExtra Bp3 (none : Option Nat)).toList=(target u v w z).pairs
    have he:terminalExtra Bp3 (none : Option Nat)=none:=by decide
    simp [he]
  · change terminalCenter Bp3 none=some 0
    decide
theorem both_release (u v w z:Nat) :
    CompleteStep (neutralSource u v w z) (target u v w z) ∧
    CompleteStep (extremeSource u v w z) (target u v w z):=⟨A_step _ _ _ _,B_step _ _ _ _⟩
#print axioms both_release
end Recovery962DualNeutralRelease
