import CompactDonorTenContactFirstExtension
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30One38TenContact
open Rec0Rotation.CompactDonorTenContactNextModes
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts

#check @Rec0Rotation.CompactDonorTenContactFirstExtension.ten_contact_first_extension
#print Rec0Rotation.CompactDonorTenContactFirstExtension.ten_contact_first_extension
#print axioms Rec0Rotation.CompactDonorTenContactFirstExtension.ten_contact_first_extension
example
    (t u v w : Profile) (a b c d : Column)
    (hsixth : Link t b u) (hseventh : Link u c v)
    (j : Epoch) (hc : TenContact t u v a b c j)
    (hnext : Link v d w) (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs w (fun i => portFamily i.val (E i))) :
    (v (at80 j ⟨36,by omega⟩)=(⟨1,0,2⟩ : Port) ∧
     d (at80 j ⟨34,by omega⟩)=0 ∧ d (at80 j ⟨35,by omega⟩)=10 ∧
     d (at80 j ⟨36,by omega⟩)=1 ∧ (w (at80 j ⟨34,by omega⟩)).lo=0 ∧
     (w (at80 j ⟨34,by omega⟩)).delay=(w (at80 j ⟨34,by omega⟩)).hi ∧
     w (at80 j ⟨35,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
     (w (at80 j ⟨36,by omega⟩)).lo=0) ∨
    (v (at80 j ⟨36,by omega⟩)=(⟨1,1,1⟩ : Port) ∧
     d (at80 j ⟨34,by omega⟩)=5 ∧ d (at80 j ⟨35,by omega⟩)=15 ∧
     d (at80 j ⟨36,by omega⟩)=10 ∧ (w (at80 j ⟨34,by omega⟩)).lo=0 ∧
     (w (at80 j ⟨34,by omega⟩)).delay=5+(w (at80 j ⟨34,by omega⟩)).hi ∧
     w (at80 j ⟨35,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
     (w (at80 j ⟨36,by omega⟩)).lo=1) :=
  Rec0Rotation.CompactDonorTenContactFirstExtension.ten_contact_first_extension t u v w a b c d hsixth hseventh j hc hnext E cs htail
