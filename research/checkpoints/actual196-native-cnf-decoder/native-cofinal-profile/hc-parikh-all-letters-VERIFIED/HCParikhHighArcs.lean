import HCParikhTwoCycle
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

def parikhHighFirst : MixedNode HCStates (223*145) := (12,28448,6139)
def parikhHighLast : MixedNode HCStates (223*145) := (1,28520,6139)
def parikhHighMid (j : Fin 9) : MixedNode HCStates (223*145) :=
  match j.val with
  | 0 => (23,95734,5993)
  | 1 => (23,95735,6285)
  | 2 => (23,95736,6577)
  | 3 => (23,95737,6869)
  | 4 => (23,95817,7161)
  | 5 => (23,95724,1314)
  | 6 => (23,95725,7406)
  | 7 => (23,95726,1898)
  | _ => (23,95727,2190)
theorem parikh_high_out_0 : MixedArc hcProfile center2Profile parikhHighFirst (parikhHighMid (⟨0,by decide⟩ : Fin 9)) (((⟨0,by decide⟩ : Fin 9)).val+10) (2*((⟨0,by decide⟩ : Fin 9)).val) := by decide +kernel
theorem parikh_high_out_1 : MixedArc hcProfile center2Profile parikhHighFirst (parikhHighMid (⟨1,by decide⟩ : Fin 9)) (((⟨1,by decide⟩ : Fin 9)).val+10) (2*((⟨1,by decide⟩ : Fin 9)).val) := by decide +kernel
theorem parikh_high_out_2 : MixedArc hcProfile center2Profile parikhHighFirst (parikhHighMid (⟨2,by decide⟩ : Fin 9)) (((⟨2,by decide⟩ : Fin 9)).val+10) (2*((⟨2,by decide⟩ : Fin 9)).val) := by decide +kernel
theorem parikh_high_out_3 : MixedArc hcProfile center2Profile parikhHighFirst (parikhHighMid (⟨3,by decide⟩ : Fin 9)) (((⟨3,by decide⟩ : Fin 9)).val+10) (2*((⟨3,by decide⟩ : Fin 9)).val) := by decide +kernel
theorem parikh_high_out_4 : MixedArc hcProfile center2Profile parikhHighFirst (parikhHighMid (⟨4,by decide⟩ : Fin 9)) (((⟨4,by decide⟩ : Fin 9)).val+10) (2*((⟨4,by decide⟩ : Fin 9)).val) := by decide +kernel
theorem parikh_high_out_5 : MixedArc hcProfile center2Profile parikhHighFirst (parikhHighMid (⟨5,by decide⟩ : Fin 9)) (((⟨5,by decide⟩ : Fin 9)).val+10) (2*((⟨5,by decide⟩ : Fin 9)).val) := by decide +kernel
theorem parikh_high_out_6 : MixedArc hcProfile center2Profile parikhHighFirst (parikhHighMid (⟨6,by decide⟩ : Fin 9)) (((⟨6,by decide⟩ : Fin 9)).val+10) (2*((⟨6,by decide⟩ : Fin 9)).val) := by decide +kernel
theorem parikh_high_out_7 : MixedArc hcProfile center2Profile parikhHighFirst (parikhHighMid (⟨7,by decide⟩ : Fin 9)) (((⟨7,by decide⟩ : Fin 9)).val+10) (2*((⟨7,by decide⟩ : Fin 9)).val) := by decide +kernel
theorem parikh_high_out_8 : MixedArc hcProfile center2Profile parikhHighFirst (parikhHighMid (⟨8,by decide⟩ : Fin 9)) (((⟨8,by decide⟩ : Fin 9)).val+10) (2*((⟨8,by decide⟩ : Fin 9)).val) := by decide +kernel
theorem parikh_high_out_all : ∀ j : Fin 9, MixedArc hcProfile center2Profile parikhHighFirst (parikhHighMid j) (j.val+10) (2*j.val) := by
  intro j
  have h : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=5 ∨ j.val=6 ∨ j.val=7 ∨ j.val=8 := by omega
  rcases h with h | h | h | h | h | h | h | h | h
  · have hj : j = (⟨0,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_high_out_0
  · have hj : j = (⟨1,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_high_out_1
  · have hj : j = (⟨2,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_high_out_2
  · have hj : j = (⟨3,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_high_out_3
  · have hj : j = (⟨4,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_high_out_4
  · have hj : j = (⟨5,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_high_out_5
  · have hj : j = (⟨6,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_high_out_6
  · have hj : j = (⟨7,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_high_out_7
  · have hj : j = (⟨8,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_high_out_8
theorem parikh_high_mid_0 : MixedArc hcProfile center2Profile (parikhHighMid (⟨0,by decide⟩ : Fin 9)) parikhHighLast 0 1 := by decide +kernel
theorem parikh_high_mid_1 : MixedArc hcProfile center2Profile (parikhHighMid (⟨1,by decide⟩ : Fin 9)) parikhHighLast 0 1 := by decide +kernel
theorem parikh_high_mid_2 : MixedArc hcProfile center2Profile (parikhHighMid (⟨2,by decide⟩ : Fin 9)) parikhHighLast 0 1 := by decide +kernel
theorem parikh_high_mid_3 : MixedArc hcProfile center2Profile (parikhHighMid (⟨3,by decide⟩ : Fin 9)) parikhHighLast 0 1 := by decide +kernel
theorem parikh_high_mid_4 : MixedArc hcProfile center2Profile (parikhHighMid (⟨4,by decide⟩ : Fin 9)) parikhHighLast 0 1 := by decide +kernel
theorem parikh_high_mid_5 : MixedArc hcProfile center2Profile (parikhHighMid (⟨5,by decide⟩ : Fin 9)) parikhHighLast 0 1 := by decide +kernel
theorem parikh_high_mid_6 : MixedArc hcProfile center2Profile (parikhHighMid (⟨6,by decide⟩ : Fin 9)) parikhHighLast 0 1 := by decide +kernel
theorem parikh_high_mid_7 : MixedArc hcProfile center2Profile (parikhHighMid (⟨7,by decide⟩ : Fin 9)) parikhHighLast 0 1 := by decide +kernel
theorem parikh_high_mid_8 : MixedArc hcProfile center2Profile (parikhHighMid (⟨8,by decide⟩ : Fin 9)) parikhHighLast 0 1 := by decide +kernel
theorem parikh_high_mid_all : ∀ j : Fin 9, MixedArc hcProfile center2Profile (parikhHighMid j) parikhHighLast 0 1 := by
  intro j
  have h : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=5 ∨ j.val=6 ∨ j.val=7 ∨ j.val=8 := by omega
  rcases h with h | h | h | h | h | h | h | h | h
  · have hj : j = (⟨0,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_high_mid_0
  · have hj : j = (⟨1,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_high_mid_1
  · have hj : j = (⟨2,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_high_mid_2
  · have hj : j = (⟨3,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_high_mid_3
  · have hj : j = (⟨4,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_high_mid_4
  · have hj : j = (⟨5,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_high_mid_5
  · have hj : j = (⟨6,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_high_mid_6
  · have hj : j = (⟨7,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_high_mid_7
  · have hj : j = (⟨8,by decide⟩ : Fin 9) := Fin.ext h
    subst j
    exact parikh_high_mid_8
theorem parikh_high_first : MixedArc hcProfile center2Profile parikhC2 parikhHighFirst 0 1 := by decide +kernel
theorem parikh_high_last : MixedArc hcProfile center2Profile parikhHighLast parikhC2 0 0 := by decide +kernel
#print axioms parikh_high_out_0
#print axioms parikh_high_out_1
#print axioms parikh_high_out_2
#print axioms parikh_high_out_3
#print axioms parikh_high_out_4
#print axioms parikh_high_out_5
#print axioms parikh_high_out_6
#print axioms parikh_high_out_7
#print axioms parikh_high_out_8
#print axioms parikh_high_out_all
#print axioms parikh_high_mid_0
#print axioms parikh_high_mid_1
#print axioms parikh_high_mid_2
#print axioms parikh_high_mid_3
#print axioms parikh_high_mid_4
#print axioms parikh_high_mid_5
#print axioms parikh_high_mid_6
#print axioms parikh_high_mid_7
#print axioms parikh_high_mid_8
#print axioms parikh_high_mid_all
#print axioms parikh_high_first
#print axioms parikh_high_last
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
