import HCParitySupportHCheck23B2S1
import HCParitySupportHCheck23B2S2
import HCParitySupportHCheck24A1S1
import HCParitySupportHCheck24A1S2
import HCParitySupportHCheck24A2S1
import HCParitySupportHCheck24A2S2
import HCParitySupportHCheck24B1S1
import HCParitySupportHCheck24B1S2
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupporthIndexedGroup7 : ∀ (i : Fin 64) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1456,by change i.val+1456<1873; have := i.isLt; omega⟩ r := by
  intro i r
  have hi := i.isLt
  by_cases h0 : i.val<8
  · have ht := hcParitysupporthCheck23B2S1 ⟨i.val-0,by omega⟩ r
    have he : (⟨i.val-0+1456,by change i.val-0+1456<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1456,by change i.val+1456<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
    rwa [he] at ht
  ·
    by_cases h1 : i.val<16
    · have ht := hcParitysupporthCheck23B2S2 ⟨i.val-8,by omega⟩ r
      have he : (⟨i.val-8+1464,by change i.val-8+1464<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1456,by change i.val+1456<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
      rwa [he] at ht
    ·
      by_cases h2 : i.val<24
      · have ht := hcParitysupporthCheck24A1S1 ⟨i.val-16,by omega⟩ r
        have he : (⟨i.val-16+1472,by change i.val-16+1472<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1456,by change i.val+1456<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
        rwa [he] at ht
      ·
        by_cases h3 : i.val<32
        · have ht := hcParitysupporthCheck24A1S2 ⟨i.val-24,by omega⟩ r
          have he : (⟨i.val-24+1480,by change i.val-24+1480<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1456,by change i.val+1456<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
          rwa [he] at ht
        ·
          by_cases h4 : i.val<40
          · have ht := hcParitysupporthCheck24A2S1 ⟨i.val-32,by omega⟩ r
            have he : (⟨i.val-32+1488,by change i.val-32+1488<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1456,by change i.val+1456<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
            rwa [he] at ht
          ·
            by_cases h5 : i.val<48
            · have ht := hcParitysupporthCheck24A2S2 ⟨i.val-40,by omega⟩ r
              have he : (⟨i.val-40+1496,by change i.val-40+1496<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1456,by change i.val+1456<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
              rwa [he] at ht
            ·
              by_cases h6 : i.val<56
              · have ht := hcParitysupporthCheck24B1S1 ⟨i.val-48,by omega⟩ r
                have he : (⟨i.val-48+1504,by change i.val-48+1504<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1456,by change i.val+1456<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
              ·
                have ht := hcParitysupporthCheck24B1S2 ⟨i.val-56,by omega⟩ r
                have he : (⟨i.val-56+1512,by change i.val-56+1512<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1456,by change i.val+1456<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
#print axioms hcParitysupporthIndexedGroup7
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
