import HCParitySupportHCheck21B2
import HCParitySupportHCheck22A1
import HCParitySupportHCheck22A2
import HCParitySupportHCheck22B1
import HCParitySupportHCheck22B2
import HCParitySupportHCheck23A1
import HCParitySupportHCheck23A2
import HCParitySupportHCheck23B1
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupporthIndexedGroup6 : ∀ (i : Fin 128) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1328,by change i.val+1328<1873; have := i.isLt; omega⟩ r := by
  intro i r
  have hi := i.isLt
  by_cases h0 : i.val<16
  · have ht := hcParitysupporthCheck21B2 ⟨i.val-0,by omega⟩ r
    have he : (⟨i.val-0+1328,by change i.val-0+1328<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1328,by change i.val+1328<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
    rwa [he] at ht
  ·
    by_cases h1 : i.val<32
    · have ht := hcParitysupporthCheck22A1 ⟨i.val-16,by omega⟩ r
      have he : (⟨i.val-16+1344,by change i.val-16+1344<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1328,by change i.val+1328<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
      rwa [he] at ht
    ·
      by_cases h2 : i.val<48
      · have ht := hcParitysupporthCheck22A2 ⟨i.val-32,by omega⟩ r
        have he : (⟨i.val-32+1360,by change i.val-32+1360<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1328,by change i.val+1328<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
        rwa [he] at ht
      ·
        by_cases h3 : i.val<64
        · have ht := hcParitysupporthCheck22B1 ⟨i.val-48,by omega⟩ r
          have he : (⟨i.val-48+1376,by change i.val-48+1376<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1328,by change i.val+1328<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
          rwa [he] at ht
        ·
          by_cases h4 : i.val<80
          · have ht := hcParitysupporthCheck22B2 ⟨i.val-64,by omega⟩ r
            have he : (⟨i.val-64+1392,by change i.val-64+1392<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1328,by change i.val+1328<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
            rwa [he] at ht
          ·
            by_cases h5 : i.val<96
            · have ht := hcParitysupporthCheck23A1 ⟨i.val-80,by omega⟩ r
              have he : (⟨i.val-80+1408,by change i.val-80+1408<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1328,by change i.val+1328<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
              rwa [he] at ht
            ·
              by_cases h6 : i.val<112
              · have ht := hcParitysupporthCheck23A2 ⟨i.val-96,by omega⟩ r
                have he : (⟨i.val-96+1424,by change i.val-96+1424<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1328,by change i.val+1328<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
              ·
                have ht := hcParitysupporthCheck23B1 ⟨i.val-112,by omega⟩ r
                have he : (⟨i.val-112+1440,by change i.val-112+1440<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1328,by change i.val+1328<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
#print axioms hcParitysupporthIndexedGroup6
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
