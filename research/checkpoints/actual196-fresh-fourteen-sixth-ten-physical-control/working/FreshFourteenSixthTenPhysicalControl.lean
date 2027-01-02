import P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior

/-! SOURCE_ONLY_UNCOMPILED. A finite physical control for the surviving
S4=1,S5=8,S6=10 return prefix. All arithmetic uses the original definitions.
This is not an actual196 orbit-membership assertion. -/
namespace P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl

open DecimalDigits FoldedDecimal
open Direct196Nongrowth
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Direct196Nongrowth.ThreeEntryElevenReturnInterior

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def b (i : Nat) : Nat :=
  ([14,3,11,0,9,5,2,8,1,1,8,9,16,4,16,9,8,1,1,8,2,5,9,0,11,3,14] : List Nat).getD i 0

def e (i : Nat) : Nat :=
  ([5,8,5,2,9,14,7,10,9,2,9,18,6,11,11,6,18,9,2,9,10,7,14,9,2,5,8,5] : List Nat).getD i 0

def u (i : Nat) : Nat :=
  ([10,16,10,5,9,8,16,0,9,6,9,16,14,3,3,14,16,9,6,9,0,16,8,9,5,10,16,10] : List Nat).getD i 0

def v (i : Nat) : Nat :=
  ([1,8,8,6,14,17,15,7,9,15,16,6,12,8,6,8,12,6,16,15,9,7,15,17,14,6,8,8,1] : List Nat).getD i 0

def x (i : Nat) : Nat :=
  ([2,16,16,13,9,16,11,16,9,11,13,14,4,17,12,17,4,14,13,11,9,16,11,16,9,13,16,16,2] : List Nat).getD i 0

def y (i : Nat) : Nat :=
  ([5,13,14,8,0,14,4,14,0,4,8,9,10,15,6,15,10,9,8,4,0,14,4,14,0,8,14,13,5] : List Nat).getD i 0

def s (i : Nat) : Nat :=
  ([11,7,9,17,1,8,10,8,1,8,17,9,1,11,14,11,1,9,17,8,1,8,10,8,1,17,9,7,11] : List Nat).getD i 0

def p (i : Nat) : Nat :=
  ([2,9,17,7,9,9,9,9,9,9,16,7,11,3,7,7,3,11,7,16,9,9,9,9,9,9,7,17,9,2] : List Nat).getD i 0

def r (i : Nat) : Nat :=
  ([5,9,14,16,9,9,9,9,9,9,12,16,2,7,14,14,7,2,16,12,9,9,9,9,9,9,16,14,9,5] : List Nat).getD i 0

def q (i : Nat) : Nat :=
  ([11,9,9,14,0,0,0,0,0,0,6,13,5,15,9,9,15,5,13,6,0,0,0,0,0,0,14,9,9,11] : List Nat).getD i 0

def terminal (i : Nat) : Nat :=
  ([2,2,0,5,5,0,0,0,0,0,6,10,9,11,6,0,6,11,9,10,6,0,0,0,0,0,5,5,0,2,2] : List Nat).getD i 0

def nextTerminal (i : Nat) : Nat :=
  ([4,4,0,10,10,0,0,0,0,0,13,1,0,3,13,0,13,3,0,1,13,0,0,0,0,0,10,10,0,4,4] : List Nat).getD i 0

def controlDigits (i : Nat) : Nat :=
  ([9,3,9,0,9,5,2,8,1,1,8,9,9,2,7,0,0,0,0,0,0,0,0,0,2,0,5] : List Nat).getD i 0

def controlNumber : Nat := 502000000000729981182590939

/-- Every output column and the original actual width are retained. -/
def ControlStep (K W : Nat) (a z : Nat → Nat) : Prop :=
  nextWidth a K=W ∧ ∀ i,i<W → nextColumns a K i=z i

private theorem finite_all (L : Nat) (P : Nat → Prop)
    (checked : ∀ i : Fin L,P i.val) : ∀ i,i<L → P i := by
  intro i room
  exact checked ⟨i,room⟩

private theorem checked_admissible (L : Nat) (a : Nat → Nat)
    (positive : 0<L) (leading : 0<a 0)
    (bounded : ∀ i : Fin L,a i.val≤18)
    (symmetric : ∀ i : Fin L,a i.val=a (L-1-i.val))
    (center : ∀ i : Fin L,i.val=L-1-i.val → a i.val%2=0) :
    Admissible L a := by
  exact ⟨positive,leading,
    fun i room => bounded ⟨i,room⟩,
    fun i room => symmetric ⟨i,room⟩,
    fun i room same => center ⟨i,room⟩ same⟩

private theorem checked_step (K W : Nat) (a z : Nat → Nat)
    (width : nextWidth a K=W)
    (mapped : ∀ i : Fin W,nextColumns a K i.val=z i.val) :
    ControlStep K W a z := by
  exact ⟨width,fun i room => mapped ⟨i,room⟩⟩

theorem control_admissible :
    Admissible 27 b ∧
    Admissible 28 e ∧
    Admissible 28 u ∧
    Admissible 29 v ∧
    Admissible 29 x ∧
    Admissible 29 y ∧
    Admissible 29 s ∧
    Admissible 30 p ∧
    Admissible 30 r ∧
    Admissible 30 q ∧
    Admissible 31 terminal ∧
    Admissible 31 nextTerminal := by
  exact ⟨checked_admissible 27 b
      (by decide) (by decide) (by decide) (by decide) (by decide),
    checked_admissible 28 e
      (by decide) (by decide) (by decide) (by decide) (by decide),
    checked_admissible 28 u
      (by decide) (by decide) (by decide) (by decide) (by decide),
    checked_admissible 29 v
      (by decide) (by decide) (by decide) (by decide) (by decide),
    checked_admissible 29 x
      (by decide) (by decide) (by decide) (by decide) (by decide),
    checked_admissible 29 y
      (by decide) (by decide) (by decide) (by decide) (by decide),
    checked_admissible 29 s
      (by decide) (by decide) (by decide) (by decide) (by decide),
    checked_admissible 30 p
      (by decide) (by decide) (by decide) (by decide) (by decide),
    checked_admissible 30 r
      (by decide) (by decide) (by decide) (by decide) (by decide),
    checked_admissible 30 q
      (by decide) (by decide) (by decide) (by decide) (by decide),
    checked_admissible 31 terminal
      (by decide) (by decide) (by decide) (by decide) (by decide),
    checked_admissible 31 nextTerminal
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩

theorem control_step_chain :
    ControlStep 27 28 b e ∧
    ControlStep 28 28 e u ∧
    ControlStep 28 29 u v ∧
    ControlStep 29 29 v x ∧
    ControlStep 29 29 x y ∧
    ControlStep 29 29 y s ∧
    ControlStep 29 30 s p ∧
    ControlStep 30 30 p r ∧
    ControlStep 30 30 r q ∧
    ControlStep 30 31 q terminal ∧
    ControlStep 31 31 terminal nextTerminal := by
  exact ⟨checked_step 27 28 b e
      (by decide) (by decide),
    checked_step 28 28 e u
      (by decide) (by decide),
    checked_step 28 29 u v
      (by decide) (by decide),
    checked_step 29 29 v x
      (by decide) (by decide),
    checked_step 29 29 x y
      (by decide) (by decide),
    checked_step 29 29 y s
      (by decide) (by decide),
    checked_step 29 30 s p
      (by decide) (by decide),
    checked_step 30 30 p r
      (by decide) (by decide),
    checked_step 30 30 r q
      (by decide) (by decide),
    checked_step 30 31 q terminal
      (by decide) (by decide),
    checked_step 31 31 terminal nextTerminal
      (by decide) (by decide)⟩

theorem control_canonical_residues :
    Canonical controlNumber controlDigits 27 ∧
    (∀ i,i<27 → columnSum controlDigits 27 i=b i) ∧
    controlNumber%11=0 ∧ controlNumber%9=8 := by
  refine ⟨⟨by decide,?_,by decide,by decide⟩,?_,by decide,by decide⟩
  · exact finite_all 27 (fun i => controlDigits i≤9) (by decide)
  · exact finite_all 27 (fun i => columnSum controlDigits 27 i=b i) (by decide)

theorem control_return_rows :
    ReturnRows 29 30 31 s p r q terminal := by
  have allAd := control_admissible
  have allSteps := control_step_chain
  refine ⟨allAd.2.2.2.2.2.2.1,allAd.2.2.2.2.2.2.2.1,allAd.2.2.2.2.2.2.2.2.1,allAd.2.2.2.2.2.2.2.2.2.1,allAd.2.2.2.2.2.2.2.2.2.2.1,
    by decide,by decide,
    by decide,by decide,by decide,by decide,by decide,
    (allSteps.2.2.2.2.2.2.1).2,(allSteps.2.2.2.2.2.2.2.1).2,(allSteps.2.2.2.2.2.2.2.2.1).2,(allSteps.2.2.2.2.2.2.2.2.2.1).2,
    by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide,
    by decide,by decide,?_,⟨11,by decide,by decide⟩,?_⟩
  · exact finite_all 31 (fun i =>
      DoubleLowGuard (terminal i)
        (carry terminal i+carry terminal (31-1-i))
        (carry (nextColumns terminal 31) i+
          carry (nextColumns terminal 31) (31-1-i))) (by decide)
  · have checked : ∀ i : Fin 30,0<i.val →
        IncomingPhysicalCell 30 31 q terminal i.val ∧
        IncomingPairRestrictions 30 q i.val := by decide
    intro i positive room
    exact checked ⟨i,room⟩ positive

theorem control_return_event :
    ReturnInteriorAt 29 30 s p r q 2 := by
  unfold ReturnInteriorAt
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_⟩
  · have checked : ∀ i : Fin 2,0<i.val →
        p i.val=9 ∧ r i.val=9 ∧ q i.val=9 := by decide
    intro i positive room
    exact checked ⟨i,room⟩ positive
  · have checked : ∀ i : Fin 2,0<i.val →
        (i.val%2=1 → s i.val=7 ∨ s i.val=16) ∧
        (i.val%2=0 → s i.val=2 ∨ s i.val=11) := by decide
    intro i positive room
    exact checked ⟨i,room⟩ positive
  · decide

theorem control_source_prefix :
    (List.range 10).map s=[11,7,9,17,1,8,10,8,1,8] ∧
    (List.range 10).map b=[14,3,11,0,9,5,2,8,1,1] ∧
    terminal 11=10 ∧ terminal 13=11 := by decide

theorem no_prefix_only_exclusion :
    ¬ (∀ (K W L : Nat) (S P R Q B : Nat → Nat),
      ReturnRows K W L S P R Q B →
      ReturnInteriorAt K W S P R Q 2 →
      S 2=9 → S 3=17 → S 4=1 → S 5=8 → S 6=10 → False) := by
  intro excludes
  exact excludes 29 30 31 s p r q terminal
    control_return_rows control_return_event
    (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.control_admissible
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.control_step_chain
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.control_canonical_residues
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.control_return_rows
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.control_return_event
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.control_source_prefix
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.no_prefix_only_exclusion

end P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl
