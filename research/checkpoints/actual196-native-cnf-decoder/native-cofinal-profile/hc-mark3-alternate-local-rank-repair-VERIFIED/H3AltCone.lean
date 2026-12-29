import H3IncomingLocal
import HCResidueGapData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 5000000

/-- Exact compact73 backward cone. The exact already verified
    head13 cone is reused from HCResidueGapData. -/
def h3aCompactAnc : List (Fin 223) := [0,2,19,20,73,74,76,77,155,156,188,189,200]
def H3ABackGate (i : Fin 223) (q : Fin 19) : Prop :=
  compact.step i q.val∈h3aCompactAnc → i∈h3aCompactAnc
instance (i : Fin 223) (q : Fin 19) : Decidable (H3ABackGate i q) := by unfold H3ABackGate; infer_instance

theorem h3a_back_0 : ∀ (i : Fin 20) (q : Fin 19), H3ABackGate ⟨i.val+0,by omega⟩ q := by decide +kernel
theorem h3a_back_20 : ∀ (i : Fin 20) (q : Fin 19), H3ABackGate ⟨i.val+20,by omega⟩ q := by decide +kernel
theorem h3a_back_40 : ∀ (i : Fin 20) (q : Fin 19), H3ABackGate ⟨i.val+40,by omega⟩ q := by decide +kernel
theorem h3a_back_60 : ∀ (i : Fin 20) (q : Fin 19), H3ABackGate ⟨i.val+60,by omega⟩ q := by decide +kernel
theorem h3a_back_80 : ∀ (i : Fin 20) (q : Fin 19), H3ABackGate ⟨i.val+80,by omega⟩ q := by decide +kernel
theorem h3a_back_100 : ∀ (i : Fin 20) (q : Fin 19), H3ABackGate ⟨i.val+100,by omega⟩ q := by decide +kernel
theorem h3a_back_120 : ∀ (i : Fin 20) (q : Fin 19), H3ABackGate ⟨i.val+120,by omega⟩ q := by decide +kernel
theorem h3a_back_140 : ∀ (i : Fin 20) (q : Fin 19), H3ABackGate ⟨i.val+140,by omega⟩ q := by decide +kernel
theorem h3a_back_160 : ∀ (i : Fin 20) (q : Fin 19), H3ABackGate ⟨i.val+160,by omega⟩ q := by decide +kernel
theorem h3a_back_180 : ∀ (i : Fin 20) (q : Fin 19), H3ABackGate ⟨i.val+180,by omega⟩ q := by decide +kernel
theorem h3a_back_200 : ∀ (i : Fin 20) (q : Fin 19), H3ABackGate ⟨i.val+200,by omega⟩ q := by decide +kernel
theorem h3a_back_220 : ∀ (i : Fin 3) (q : Fin 19), H3ABackGate ⟨i.val+220,by omega⟩ q := by decide +kernel

theorem h3a_back (i : Fin 223) (q : Fin 19) : H3ABackGate i q := by
  have hb := i.isLt
  by_cases h0 : i.val<20
  · have hl : i.val-0<20 := by omega
    have he : (⟨i.val-0+0,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (h3a_back_0 ⟨i.val-0,hl⟩ q)
  ·
    by_cases h20 : i.val<40
    · have hl : i.val-20<20 := by omega
      have he : (⟨i.val-20+20,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-20+20=i.val; omega)
      simpa only [he] using (h3a_back_20 ⟨i.val-20,hl⟩ q)
    ·
      by_cases h40 : i.val<60
      · have hl : i.val-40<20 := by omega
        have he : (⟨i.val-40+40,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-40+40=i.val; omega)
        simpa only [he] using (h3a_back_40 ⟨i.val-40,hl⟩ q)
      ·
        by_cases h60 : i.val<80
        · have hl : i.val-60<20 := by omega
          have he : (⟨i.val-60+60,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-60+60=i.val; omega)
          simpa only [he] using (h3a_back_60 ⟨i.val-60,hl⟩ q)
        ·
          by_cases h80 : i.val<100
          · have hl : i.val-80<20 := by omega
            have he : (⟨i.val-80+80,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-80+80=i.val; omega)
            simpa only [he] using (h3a_back_80 ⟨i.val-80,hl⟩ q)
          ·
            by_cases h100 : i.val<120
            · have hl : i.val-100<20 := by omega
              have he : (⟨i.val-100+100,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-100+100=i.val; omega)
              simpa only [he] using (h3a_back_100 ⟨i.val-100,hl⟩ q)
            ·
              by_cases h120 : i.val<140
              · have hl : i.val-120<20 := by omega
                have he : (⟨i.val-120+120,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-120+120=i.val; omega)
                simpa only [he] using (h3a_back_120 ⟨i.val-120,hl⟩ q)
              ·
                by_cases h140 : i.val<160
                · have hl : i.val-140<20 := by omega
                  have he : (⟨i.val-140+140,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-140+140=i.val; omega)
                  simpa only [he] using (h3a_back_140 ⟨i.val-140,hl⟩ q)
                ·
                  by_cases h160 : i.val<180
                  · have hl : i.val-160<20 := by omega
                    have he : (⟨i.val-160+160,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-160+160=i.val; omega)
                    simpa only [he] using (h3a_back_160 ⟨i.val-160,hl⟩ q)
                  ·
                    by_cases h180 : i.val<200
                    · have hl : i.val-180<20 := by omega
                      have he : (⟨i.val-180+180,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-180+180=i.val; omega)
                      simpa only [he] using (h3a_back_180 ⟨i.val-180,hl⟩ q)
                    ·
                      by_cases h200 : i.val<220
                      · have hl : i.val-200<20 := by omega
                        have he : (⟨i.val-200+200,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-200+200=i.val; omega)
                        simpa only [he] using (h3a_back_200 ⟨i.val-200,hl⟩ q)
                      ·
                        have hl : i.val-220<3 := by omega
                        have he : (⟨i.val-220+220,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-220+220=i.val; omega)
                        simpa only [he] using (h3a_back_220 ⟨i.val-220,hl⟩ q)
#print axioms h3a_back_0
#print axioms h3a_back_20
#print axioms h3a_back_40
#print axioms h3a_back_60
#print axioms h3a_back_80
#print axioms h3a_back_100
#print axioms h3a_back_120
#print axioms h3a_back_140
#print axioms h3a_back_160
#print axioms h3a_back_180
#print axioms h3a_back_200
#print axioms h3a_back_220
#print axioms h3a_back
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
