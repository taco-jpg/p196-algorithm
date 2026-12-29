import Center2CofinalResult
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
def crossClassMapData : Array Nat := #[0,1,2,2,2,3,4,5,6,7,8,9,10,10,10,10,10,10,10,11,12,13,13,13,13,13,13,13,13]
def crossClassMap : Fin 29 → Fin 14 := arrMap (by decide) crossClassMapData
def crossClassTr : Array (Array Nat) := #[
#[1,2,2,2,3,4,5,6,7,8,9,10,10,10,10,10,10,10,11],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[10,10,10,10,10,10,10,10,10,2,10,10,10,10,10,10,10,10,10],#[10,10,10,10,10,10,10,10,10,3,11,11,11,11,11,11,11,11,11],#[12,12,12,12,12,12,12,12,12,4,13,13,13,13,13,13,13,13,13],#[13,13,13,13,13,13,13,13,13,5,13,13,13,13,13,13,13,13,13],#[13,13,13,13,13,13,13,13,13,6,13,13,13,13,13,13,13,13,13],#[13,13,13,13,13,13,13,13,13,7,13,13,13,13,13,13,13,13,13],#[13,13,13,13,13,13,13,13,13,8,12,12,12,12,12,12,12,12,12],#[9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9],#[10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10],#[11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11],#[12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12],#[13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13]
]
def crossClassDFA : DFA 14 where
  positive := by decide
  step := arrStep (by decide) crossClassTr 1
  final _ _ := true
def crossMembersData : Array (List (Fin 145)) := #[
[0],[1],[2,19],[3,22],[4,33],[5,33],[6,33],[7,33],[8],[9,10,11,12,13,14,15,16,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,131,132,133,134,135,136,137],[2,9,10,11,12,13,14,15,16,18,19,20,21,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,92,93,94,131,132,133,134,135,136,137],[2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144],[4,5,6,7,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,74,75,76,77,78,79,80,81,83,84,85,86,87,88,89,90,91,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,139,140,141,144],[4,5,6,7,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120]
]
def crossMembers (k : Fin 14) : List (Fin 145) := crossMembersData[k.val]!
def crossMasks : Array Nat := #[1,2,524292,4194312,8589934608,8589934624,8589934656,8589934720,256,345726884791673478888233333834940816686592,345726884791708141209333324482637996097028,44601490397061246283071436545296723011960572,27181755469644490180197413774724630463906032,2658455912341669231543277076755775728]
def crossMask (k : Fin 14) : Nat := crossMasks[k.val]!
def crossAllowed (k : Fin 14) (c : Fin 145) : Bool := (crossMask k).testBit c.val

def crossMaskOf : List (Fin 145) → Nat
  | [] => 0
  | c::cs => (2^c.val) ||| crossMaskOf cs

theorem crossMaskOf_mem (xs : List (Fin 145)) (c : Fin 145) :
    (crossMaskOf xs).testBit c.val=true ↔ c∈xs := by
  induction xs with
  | nil => simp [crossMaskOf]
  | cons b bs ih =>
    simp only [crossMaskOf,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr ⟨fun h => Fin.ext h.symm,fun h => congrArg Fin.val h.symm⟩ Iff.rfl

theorem crossMask_exact : ∀ (k : Fin 14), crossMask k=crossMaskOf (crossMembers k) := by decide +kernel

theorem crossAllowed_iff (k : Fin 14) (c : Fin 145) : crossAllowed k c=true ↔ c∈crossMembers k := by
  unfold crossAllowed
  rw [crossMask_exact]
  exact crossMaskOf_mem _ _

theorem cross_class_init : crossClassMap fullHead29.start=crossClassDFA.start := by decide +kernel
theorem cross_class_empty : crossClassMap 1=1 := by decide +kernel
theorem cross_class_step_small : ∀ (a : Fin 29) (q : Fin 19),
    crossClassMap (fullHead29.step a q.val)=crossClassDFA.step (crossClassMap a) q.val := by decide +kernel

theorem cross_class_step (a : Fin 29) (q : Nat) :
    crossClassMap (fullHead29.step a q)=crossClassDFA.step (crossClassMap a) q := by
  by_cases hq : q<19
  · exact cross_class_step_small a ⟨q,hq⟩
  · change crossClassMap (arrStep (by decide : 0<29) fullHeadTr 1 a q)=arrStep (by decide : 0<14) crossClassTr 1 (crossClassMap a) q
    simp only [arrStep,if_neg hq,cross_class_empty]

def crossClassQuotient : SelectorQuotient fullHead29 crossClassDFA where
  map := crossClassMap
  initial := cross_class_init
  step := cross_class_step
  final _ _ := rfl

def crossTransitionMask (k : Fin 14) (q : Fin 19) : Nat :=
  crossMaskOf ((crossMembers k).map (fun c => c2Min.step c q.val))

def CrossMaskGate (k : Fin 14) (q : Fin 19) : Prop :=
  let m := crossTransitionMask k q
  m &&& crossMask (crossClassDFA.step k q.val)=m
instance decCrossMaskGate (k : Fin 14) (q : Fin 19) : Decidable (CrossMaskGate k q) :=
  inferInstanceAs (Decidable (crossTransitionMask k q &&& crossMask (crossClassDFA.step k q.val)=crossTransitionMask k q))

/-- One exact bitmask inclusion verifies ALL center2 members of one
    cross-fiber class for this input symbol. -/
theorem crossMaskGate_sound (k : Fin 14) (q : Fin 19) (c : Fin 145)
    (hg : CrossMaskGate k q) (hc : crossAllowed k c=true) :
    crossAllowed (crossClassDFA.step k q.val) (c2Min.step c q.val)=true := by
  have hm : c2Min.step c q.val∈(crossMembers k).map (fun x => c2Min.step x q.val) :=
    List.mem_map.mpr ⟨c,(crossAllowed_iff k c).1 hc,rfl⟩
  have ht : (crossTransitionMask k q).testBit (c2Min.step c q.val).val=true :=
    (crossMaskOf_mem _ _).2 hm
  have hh := congrArg (fun n : Nat => n.testBit (c2Min.step c q.val).val) hg
  change (crossTransitionMask k q &&& crossMask (crossClassDFA.step k q.val)).testBit (c2Min.step c q.val).val = (crossTransitionMask k q).testBit (c2Min.step c q.val).val at hh
  rw [Nat.testBit_and,ht] at hh
  simpa [crossAllowed] using hh

#print axioms crossMaskOf_mem
#print axioms crossMask_exact
#print axioms crossAllowed_iff
#print axioms cross_class_init
#print axioms cross_class_empty
#print axioms cross_class_step_small
#print axioms cross_class_step
#print axioms crossMaskGate_sound
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
