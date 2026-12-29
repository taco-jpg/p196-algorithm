import HCChoiceHData
import HCChoiceCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
def hcSlotMaskOf : List (Fin 11) → Nat
  | [] => 0
  | z::zs => (2^z.val) ||| hcSlotMaskOf zs

theorem hcSlotMaskOf_mem (xs : List (Fin 11)) (z : Fin 11) :
    (hcSlotMaskOf xs).testBit z.val=true ↔ z∈xs := by
  induction xs with
  | nil => simp [hcSlotMaskOf]
  | cons b bs ih =>
    simp only [hcSlotMaskOf,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr ⟨fun h => Fin.ext h.symm,fun h => congrArg Fin.val h.symm⟩ Iff.rfl

/-- Bit union across selected terminal nodes; no lost witness when a
    center is covered by either list. -/
def hcMaskUnion {A : Type} (f : A → Nat) : List A → Nat
  | [] => 0
  | a::as => f a ||| hcMaskUnion f as

theorem hcMaskUnion_mem {A : Type} (f : A → Nat) (xs : List A) (z : Nat) :
    (hcMaskUnion f xs).testBit z=true ↔ ∃ a∈xs, (f a).testBit z=true := by
  induction xs with
  | nil => simp [hcMaskUnion]
  | cons a as ih =>
    simp only [hcMaskUnion,Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons]
    constructor
    · intro h
      rcases h with ha|⟨b,hb,ht⟩
      · exact ⟨a,Or.inl rfl,ha⟩
      · exact ⟨b,Or.inr hb,ht⟩
    · rintro ⟨b,hb,ht⟩
      rcases hb with rfl|hb
      · exact Or.inl ht
      · exact Or.inr ⟨b,hb,ht⟩

def hcRequiredSlot (a : Fin 223) (h : Fin 29) (c : Fin 145) (z : Fin 11) : Bool :=
  if exceptional a ∨ (a,h)∈fullTransientPairs ∨ (h∈hcHeadOneOnly ∧ c∈hcCenterOneOnly) then false else
    decide (fullHeadSignature h (slotCenter z.val)≠[] ∧ c2Signature c (slotCenter z.val)≠[] ∧ allowed compact (a,z)=true)

def hcRequiredMask (a : Fin 223) (h : Fin 29) (c : Fin 145) : Nat :=
  hcSlotMaskOf ((List.finRange 11).filter (hcRequiredSlot a h c))

theorem hc_required_bit (a : Fin 223) (h : Fin 29) (c : Fin 145) (z : Fin 11)
    (he : HCEligible a h c z) (ha : allowed compact (a,z)=true) : (hcRequiredMask a h c).testBit z.val=true := by
  apply (hcSlotMaskOf_mem _ z).2
  apply List.mem_filter.mpr
  refine ⟨List.mem_ofFn.mpr ⟨_,rfl⟩,?_⟩
  have hn : ¬ (exceptional a ∨ (a,h)∈fullTransientPairs ∨ (h∈hcHeadOneOnly ∧ c∈hcCenterOneOnly)) := by
    rintro (h|h|h)
    · exact he.2.1 h
    · exact he.2.2.1 h
    · exact he.2.2.2.1 h
  have hp : fullHeadSignature h (slotCenter z.val)≠[] ∧ c2Signature c (slotCenter z.val)≠[] ∧ allowed compact (a,z)=true := ⟨he.2.2.2.2.1,he.2.2.2.2.2,ha⟩
  simp [hcRequiredSlot,hn,hp]

def hcCoveredMask (a : Fin 223) (h : Fin 29) (c : Fin 145) : Nat :=
  hcMaskUnion hcGraphHMask (hcChoiceH a h c) ||| hcMaskUnion hcGraphCMask (hcChoiceC a h c)

def hcChoiceHSourceOK (a : Fin 223) (h : Fin 29) (c : Fin 145) : Bool :=
  (hcChoiceH a h c).all (fun i => decide ((hcGraphHNode i).2.1=hcPack a h c))
def hcChoiceCSourceOK (a : Fin 223) (h : Fin 29) (c : Fin 145) : Bool :=
  (hcChoiceC a h c).all (fun i => decide ((hcGraphCNode i).2.1=hcPack a h c))

def HCCoverGate (a : Fin 223) (h : Fin 29) (c : Fin 145) : Prop :=
  let m := hcRequiredMask a h c
  m=0 ∨ hcChoiceHSourceOK a h c=true ∧ hcChoiceCSourceOK a h c=true ∧ m &&& hcCoveredMask a h c=m
instance decHCCoverGate (a : Fin 223) (h : Fin 29) (c : Fin 145) : Decidable (HCCoverGate a h c) :=
  inferInstanceAs (Decidable (hcRequiredMask a h c=0 ∨ hcChoiceHSourceOK a h c=true ∧ hcChoiceCSourceOK a h c=true ∧ hcRequiredMask a h c &&& hcCoveredMask a h c=hcRequiredMask a h c))

def hcCenters (a : Fin 223) (h : Fin 29) : List (Fin 145) := (center2Fiber a).filter (crossAllowed (crossClassMap h))
def hcHeadCoverCheck (a : Fin 223) (h : Fin 29) : Bool := (hcCenters a h).all (fun c => decide (HCCoverGate a h c))
def hcOldCoverCheck (a : Fin 223) : Bool := (fullFiber a).all (hcHeadCoverCheck a)

#print axioms hcSlotMaskOf_mem
#print axioms hcMaskUnion_mem
#print axioms hc_required_bit
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
