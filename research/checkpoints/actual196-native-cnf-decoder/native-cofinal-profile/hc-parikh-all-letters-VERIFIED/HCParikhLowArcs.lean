import HCParikhTwoCycle
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

def parikhLowMid (j : Fin 9) : MixedNode HCStates (223*145) :=
  match j.val with
  | 0 => (1,28449,6285)
  | 1 => (1,28450,6577)
  | 2 => (1,28451,6869)
  | 3 => (1,28535,7161)
  | 4 => (1,28424,1314)
  | 5 => (1,28425,7406)
  | 6 => (1,28426,1898)
  | 7 => (1,28427,2190)
  | _ => (1,28536,2597)
theorem parikh_low_out_0 : MixedArc hcProfile center2Profile parikhC2 (parikhLowMid (⟨0,by decide⟩ : Fin 9)) (((⟨0,by decide⟩ : Fin 9)).val+1) (2*(((⟨0,by decide⟩ : Fin 9)).val+1)) := by decide +kernel
theorem parikh_low_out_1 : MixedArc hcProfile center2Profile parikhC2 (parikhLowMid (⟨1,by decide⟩ : Fin 9)) (((⟨1,by decide⟩ : Fin 9)).val+1) (2*(((⟨1,by decide⟩ : Fin 9)).val+1)) := by decide +kernel
theorem parikh_low_out_2 : MixedArc hcProfile center2Profile parikhC2 (parikhLowMid (⟨2,by decide⟩ : Fin 9)) (((⟨2,by decide⟩ : Fin 9)).val+1) (2*(((⟨2,by decide⟩ : Fin 9)).val+1)) := by decide +kernel
theorem parikh_low_out_3 : MixedArc hcProfile center2Profile parikhC2 (parikhLowMid (⟨3,by decide⟩ : Fin 9)) (((⟨3,by decide⟩ : Fin 9)).val+1) (2*(((⟨3,by decide⟩ : Fin 9)).val+1)) := by decide +kernel
theorem parikh_low_out_4 : MixedArc hcProfile center2Profile parikhC2 (parikhLowMid (⟨4,by decide⟩ : Fin 9)) (((⟨4,by decide⟩ : Fin 9)).val+1) (2*(((⟨4,by decide⟩ : Fin 9)).val+1)) := by decide +kernel
theorem parikh_low_out_5 : MixedArc hcProfile center2Profile parikhC2 (parikhLowMid (⟨5,by decide⟩ : Fin 9)) (((⟨5,by decide⟩ : Fin 9)).val+1) (2*(((⟨5,by decide⟩ : Fin 9)).val+1)) := by decide +kernel
theorem parikh_low_out_6 : MixedArc hcProfile center2Profile parikhC2 (parikhLowMid (⟨6,by decide⟩ : Fin 9)) (((⟨6,by decide⟩ : Fin 9)).val+1) (2*(((⟨6,by decide⟩ : Fin 9)).val+1)) := by decide +kernel
theorem parikh_low_out_7 : MixedArc hcProfile center2Profile parikhC2 (parikhLowMid (⟨7,by decide⟩ : Fin 9)) (((⟨7,by decide⟩ : Fin 9)).val+1) (2*(((⟨7,by decide⟩ : Fin 9)).val+1)) := by decide +kernel
theorem parikh_low_out_8 : MixedArc hcProfile center2Profile parikhC2 (parikhLowMid (⟨8,by decide⟩ : Fin 9)) (((⟨8,by decide⟩ : Fin 9)).val+1) (2*(((⟨8,by decide⟩ : Fin 9)).val+1)) := by decide +kernel
theorem parikh_low_out_all : ∀ j : Fin 9, MixedArc hcProfile center2Profile parikhC2 (parikhLowMid j) (j.val+1) (2*(j.val+1)) := by
  intro j
  have h : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=5 ∨ j.val=6 ∨ j.val=7 ∨ j.val=8 := by omega
  rcases h with h | h | h | h | h | h | h | h | h
  · have hj : j = (⟨0,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_low_out_0
  · have hj : j = (⟨1,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_low_out_1
  · have hj : j = (⟨2,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_low_out_2
  · have hj : j = (⟨3,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_low_out_3
  · have hj : j = (⟨4,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_low_out_4
  · have hj : j = (⟨5,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_low_out_5
  · have hj : j = (⟨6,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_low_out_6
  · have hj : j = (⟨7,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_low_out_7
  · have hj : j = (⟨8,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_low_out_8
theorem parikh_low_back_0 : MixedArc hcProfile center2Profile (parikhLowMid (⟨0,by decide⟩ : Fin 9)) parikhC2 0 0 := by decide +kernel
theorem parikh_low_back_1 : MixedArc hcProfile center2Profile (parikhLowMid (⟨1,by decide⟩ : Fin 9)) parikhC2 0 0 := by decide +kernel
theorem parikh_low_back_2 : MixedArc hcProfile center2Profile (parikhLowMid (⟨2,by decide⟩ : Fin 9)) parikhC2 0 0 := by decide +kernel
theorem parikh_low_back_3 : MixedArc hcProfile center2Profile (parikhLowMid (⟨3,by decide⟩ : Fin 9)) parikhC2 0 0 := by decide +kernel
theorem parikh_low_back_4 : MixedArc hcProfile center2Profile (parikhLowMid (⟨4,by decide⟩ : Fin 9)) parikhC2 0 0 := by decide +kernel
theorem parikh_low_back_5 : MixedArc hcProfile center2Profile (parikhLowMid (⟨5,by decide⟩ : Fin 9)) parikhC2 0 0 := by decide +kernel
theorem parikh_low_back_6 : MixedArc hcProfile center2Profile (parikhLowMid (⟨6,by decide⟩ : Fin 9)) parikhC2 0 0 := by decide +kernel
theorem parikh_low_back_7 : MixedArc hcProfile center2Profile (parikhLowMid (⟨7,by decide⟩ : Fin 9)) parikhC2 0 0 := by decide +kernel
theorem parikh_low_back_8 : MixedArc hcProfile center2Profile (parikhLowMid (⟨8,by decide⟩ : Fin 9)) parikhC2 0 0 := by decide +kernel
theorem parikh_low_back_all : ∀ j : Fin 9, MixedArc hcProfile center2Profile (parikhLowMid j) parikhC2 0 0 := by
  intro j
  have h : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=5 ∨ j.val=6 ∨ j.val=7 ∨ j.val=8 := by omega
  rcases h with h | h | h | h | h | h | h | h | h
  · have hj : j = (⟨0,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_low_back_0
  · have hj : j = (⟨1,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_low_back_1
  · have hj : j = (⟨2,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_low_back_2
  · have hj : j = (⟨3,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_low_back_3
  · have hj : j = (⟨4,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_low_back_4
  · have hj : j = (⟨5,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_low_back_5
  · have hj : j = (⟨6,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_low_back_6
  · have hj : j = (⟨7,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_low_back_7
  · have hj : j = (⟨8,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_low_back_8
#print axioms parikh_low_out_0
#print axioms parikh_low_out_1
#print axioms parikh_low_out_2
#print axioms parikh_low_out_3
#print axioms parikh_low_out_4
#print axioms parikh_low_out_5
#print axioms parikh_low_out_6
#print axioms parikh_low_out_7
#print axioms parikh_low_out_8
#print axioms parikh_low_out_all
#print axioms parikh_low_back_0
#print axioms parikh_low_back_1
#print axioms parikh_low_back_2
#print axioms parikh_low_back_3
#print axioms parikh_low_back_4
#print axioms parikh_low_back_5
#print axioms parikh_low_back_6
#print axioms parikh_low_back_7
#print axioms parikh_low_back_8
#print axioms parikh_low_back_all
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
