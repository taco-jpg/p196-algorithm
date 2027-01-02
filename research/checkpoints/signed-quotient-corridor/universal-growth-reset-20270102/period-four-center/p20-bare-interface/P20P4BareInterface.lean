import P20P4BarePhase0
import P20P4BarePhase1
import P20P4BarePhase2
import P20P4BarePhase3
set_option warningAsError true
namespace Fusion196.P20P4BareInterface
theorem layer00 : layerOK 0 0 = true := layer_transfer 0 0 rows00 rows10 certOK00
theorem layer01 : layerOK 0 1 = true := layer_transfer 0 1 rows01 rows11 certOK01
theorem layer02 : layerOK 0 2 = true := layer_transfer 0 2 rows02 rows12 certOK02
theorem layer03 : layerOK 0 3 = true := layer_transfer 0 3 rows03 rows13 certOK03
theorem layer10 : layerOK 1 0 = true := layer_transfer 1 0 rows10 rows20 certOK10
theorem layer11 : layerOK 1 1 = true := layer_transfer 1 1 rows11 rows21 certOK11
theorem layer12 : layerOK 1 2 = true := layer_transfer 1 2 rows12 rows22 certOK12
theorem layer13 : layerOK 1 3 = true := layer_transfer 1 3 rows13 rows23 certOK13
theorem layer20 : layerOK 2 0 = true := layer_transfer 2 0 rows20 rows30 certOK20
theorem layer21 : layerOK 2 1 = true := layer_transfer 2 1 rows21 rows31 certOK21
theorem layer22 : layerOK 2 2 = true := layer_transfer 2 2 rows22 rows32 certOK22
theorem layer23 : layerOK 2 3 = true := layer_transfer 2 3 rows23 rows33 certOK23
theorem layer30 : layerOK 3 0 = true := layer_transfer 3 0 rows30 rows00 certOK30
theorem layer31 : layerOK 3 1 = true := layer_transfer 3 1 rows31 rows01 certOK31
theorem layer32 : layerOK 3 2 = true := layer_transfer 3 2 rows32 rows02 certOK32
theorem layer33 : layerOK 3 3 = true := layer_transfer 3 3 rows33 rows03 certOK33
theorem all_layers (t phi : Nat) (ht : t<4) (hp : phi<4) :
    layerOK t phi = true := by
  have et : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
  have ep : phi=0 ∨ phi=1 ∨ phi=2 ∨ phi=3 := by omega
  rcases et with rfl | rfl | rfl | rfl <;>
    rcases ep with rfl | rfl | rfl | rfl
  · exact layer00
  · exact layer01
  · exact layer02
  · exact layer03
  · exact layer10
  · exact layer11
  · exact layer12
  · exact layer13
  · exact layer20
  · exact layer21
  · exact layer22
  · exact layer23
  · exact layer30
  · exact layer31
  · exact layer32
  · exact layer33

theorem no_two_moves (t phi a b : Nat) (d : Int)
    (ht : t<4) (hp : phi<4) (ha : a<20) (hb : b<4)
    (hd : d ∈ moves t phi a b) :
    moves ((t+1)%4) phi (sh a d 20) (sh b d 4) = [] := by
  have h := all_layers t phi ht hp
  unfold layerOK at h
  have h1 := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb)
  rcases e : limits t phi a b with ⟨lo,hi⟩
  simp only [e] at h2
  have h3 := (Bool.and_eq_true_iff.mp h2).2
  exact List.isEmpty_iff.mp (List.all_eq_true.mp h3 d hd)

end Fusion196.P20P4BareInterface

#print axioms Fusion196.P20P4BareInterface.all_layers
#print axioms Fusion196.P20P4BareInterface.no_two_moves
