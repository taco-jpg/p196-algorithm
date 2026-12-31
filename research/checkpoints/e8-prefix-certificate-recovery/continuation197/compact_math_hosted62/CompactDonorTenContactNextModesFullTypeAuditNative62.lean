import CompactDonorTenContactNextModes
namespace Rec0Rotation.CompactDonorTenContactNextModesAudit
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30One38TenContact
open Rec0Rotation.CompactDonorPersistentNinePair
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
open Rec0Rotation.CompactDonorTenContactNextModes
set_option autoImplicit false
set_option Elab.async false

#check @Rec0Rotation.CompactDonorTenContactNextModes.ten_contact_next_readout
#print Rec0Rotation.CompactDonorTenContactNextModes.ten_contact_next_readout
example
    (t u v : Profile) (a b c : Column)
    (hsixth : Link t b u) (hseventh : Link u c v)
    (j : Epoch) (hc : TenContact t u v a b c j) :
    c (at80 j ⟨37,by omega⟩)=9 ∧
    c (at80 j ⟨38,by omega⟩)=9 ∧
    (v (at80 j ⟨36,by omega⟩)).lo=1 ∧
    (v (at80 j ⟨36,by omega⟩)).delay+
      (v (at80 j ⟨36,by omega⟩)).hi=2 ∧
    v (at80 j ⟨37,by omega⟩)=(⟨1,0,0⟩ : Port) := by
  exact ten_contact_next_readout t u v a b c hsixth hseventh j hc
#print axioms Rec0Rotation.CompactDonorTenContactNextModes.ten_contact_next_readout

#check @Rec0Rotation.CompactDonorTenContactNextModes.ten_contact_terminal_next_modes
#print Rec0Rotation.CompactDonorTenContactNextModes.ten_contact_terminal_next_modes
example
    (t u v : Profile) (a b c : Column)
    (hsixth : Link t b u) (hseventh : Link u c v)
    (j : Epoch) (hc : TenContact t u v a b c j)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    (v (at80 j ⟨36,by omega⟩)=(⟨1,0,2⟩ : Port) ∨
     v (at80 j ⟨36,by omega⟩)=(⟨1,1,1⟩ : Port)) ∧
    (v (at80 j ⟨38,by omega⟩)).lo=1 ∧
    (u (at80 j ⟨38,by omega⟩)).hi=(v (at80 j ⟨38,by omega⟩)).hi ∧
    (v (at80 j ⟨38,by omega⟩)).delay+
      9*(v (at80 j ⟨38,by omega⟩)).hi=9 ∧
    (v (at80 j ⟨39,by omega⟩)).lo=0 ∧
    (v (at80 j ⟨39,by omega⟩)).delay=0 ∧
    c (at80 j ⟨39,by omega⟩)=3+(v (at80 j ⟨38,by omega⟩)).hi ∧
    c (at80 j ⟨40,by omega⟩)=7+2*(v (at80 j ⟨38,by omega⟩)).hi+
      (v (at80 j ⟨39,by omega⟩)).hi ∧
    1≤(v (at80 j ⟨38,by omega⟩)).hi+(v (at80 j ⟨39,by omega⟩)).hi := by
  exact ten_contact_terminal_next_modes t u v a b c hsixth hseventh j hc E cs htail
#print axioms Rec0Rotation.CompactDonorTenContactNextModes.ten_contact_terminal_next_modes

end Rec0Rotation.CompactDonorTenContactNextModesAudit
