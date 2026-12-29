import HCParitySupportCCheck36S3
import HCParitySupportCCheck36S4
import HCParitySupportCCheck37S1
import HCParitySupportCCheck37S2
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupportcGroup6 : ∀ (i : Fin 59) (r : Fin 2),
    HCParitySupportCGate ⟨i.val+2272,by change i.val+2272<2331; have := i.isLt; omega⟩ r := by
  intro i r
  have hi := i.isLt
  by_cases h0 : i.val<16
  · have ht := hcParitysupportcCheck36S3 ⟨i.val-0,by omega⟩ r
    have he : (⟨i.val-0+2272,by change i.val-0+2272<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+2272,by change i.val+2272<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
    rwa [he] at ht
  ·
    by_cases h1 : i.val<32
    · have ht := hcParitysupportcCheck36S4 ⟨i.val-16,by omega⟩ r
      have he : (⟨i.val-16+2288,by change i.val-16+2288<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+2272,by change i.val+2272<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
      rwa [he] at ht
    ·
      by_cases h2 : i.val<48
      · have ht := hcParitysupportcCheck37S1 ⟨i.val-32,by omega⟩ r
        have he : (⟨i.val-32+2304,by change i.val-32+2304<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+2272,by change i.val+2272<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
        rwa [he] at ht
      ·
        have ht := hcParitysupportcCheck37S2 ⟨i.val-48,by omega⟩ r
        have he : (⟨i.val-48+2320,by change i.val-48+2320<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+2272,by change i.val+2272<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
        rwa [he] at ht
#print axioms hcParitysupportcGroup6
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
