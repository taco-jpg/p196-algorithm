import HCParitySupportHCheck24B2S1
import HCParitySupportHCheck24B2S2
import HCParitySupportHCheck251S1
import HCParitySupportHCheck251S2
import HCParitySupportHCheck252S1
import HCParitySupportHCheck252S2
import HCParitySupportH64Bench
import HCParitySupportHCheck27A1S1
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupporthIndexedGroup8 : ∀ (i : Fin 120) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1520,by change i.val+1520<1873; have := i.isLt; omega⟩ r := by
  intro i r
  have hi := i.isLt
  by_cases h0 : i.val<8
  · have ht := hcParitysupporthCheck24B2S1 ⟨i.val-0,by omega⟩ r
    have he : (⟨i.val-0+1520,by change i.val-0+1520<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1520,by change i.val+1520<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
    rwa [he] at ht
  ·
    by_cases h1 : i.val<16
    · have ht := hcParitysupporthCheck24B2S2 ⟨i.val-8,by omega⟩ r
      have he : (⟨i.val-8+1528,by change i.val-8+1528<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1520,by change i.val+1520<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
      rwa [he] at ht
    ·
      by_cases h2 : i.val<24
      · have ht := hcParitysupporthCheck251S1 ⟨i.val-16,by omega⟩ r
        have he : (⟨i.val-16+1536,by change i.val-16+1536<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1520,by change i.val+1520<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
        rwa [he] at ht
      ·
        by_cases h3 : i.val<32
        · have ht := hcParitysupporthCheck251S2 ⟨i.val-24,by omega⟩ r
          have he : (⟨i.val-24+1544,by change i.val-24+1544<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1520,by change i.val+1520<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
          rwa [he] at ht
        ·
          by_cases h4 : i.val<40
          · have ht := hcParitysupporthCheck252S1 ⟨i.val-32,by omega⟩ r
            have he : (⟨i.val-32+1552,by change i.val-32+1552<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1520,by change i.val+1520<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
            rwa [he] at ht
          ·
            by_cases h5 : i.val<48
            · have ht := hcParitysupporthCheck252S2 ⟨i.val-40,by omega⟩ r
              have he : (⟨i.val-40+1560,by change i.val-40+1560<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1520,by change i.val+1520<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
              rwa [he] at ht
            ·
              by_cases h6 : i.val<112
              · have ht := hcParitySupportH64_bench ⟨i.val-48,by omega⟩ r
                have he : (⟨i.val-48+1568,by change i.val-48+1568<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1520,by change i.val+1520<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
              ·
                have ht := hcParitysupporthCheck27A1S1 ⟨i.val-112,by omega⟩ r
                have he : (⟨i.val-112+1632,by change i.val-112+1632<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1520,by change i.val+1520<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
#print axioms hcParitysupporthIndexedGroup8
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
