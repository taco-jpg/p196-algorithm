import HCParitySupportHCheck19B2
import HCParitySupportHCheck20A1
import HCParitySupportHCheck20A2
import HCParitySupportHCheck20B1
import HCParitySupportHCheck20B2
import HCParitySupportHCheck21A1
import HCParitySupportHCheck21A2
import HCParitySupportHCheck21B1
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupporthIndexedGroup5 : ∀ (i : Fin 128) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1200,by change i.val+1200<1873; have := i.isLt; omega⟩ r := by
  intro i r
  have hi := i.isLt
  by_cases h0 : i.val<16
  · have ht := hcParitysupporthCheck19B2 ⟨i.val-0,by omega⟩ r
    have he : (⟨i.val-0+1200,by change i.val-0+1200<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1200,by change i.val+1200<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
    rwa [he] at ht
  ·
    by_cases h1 : i.val<32
    · have ht := hcParitysupporthCheck20A1 ⟨i.val-16,by omega⟩ r
      have he : (⟨i.val-16+1216,by change i.val-16+1216<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1200,by change i.val+1200<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
      rwa [he] at ht
    ·
      by_cases h2 : i.val<48
      · have ht := hcParitysupporthCheck20A2 ⟨i.val-32,by omega⟩ r
        have he : (⟨i.val-32+1232,by change i.val-32+1232<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1200,by change i.val+1200<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
        rwa [he] at ht
      ·
        by_cases h3 : i.val<64
        · have ht := hcParitysupporthCheck20B1 ⟨i.val-48,by omega⟩ r
          have he : (⟨i.val-48+1248,by change i.val-48+1248<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1200,by change i.val+1200<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
          rwa [he] at ht
        ·
          by_cases h4 : i.val<80
          · have ht := hcParitysupporthCheck20B2 ⟨i.val-64,by omega⟩ r
            have he : (⟨i.val-64+1264,by change i.val-64+1264<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1200,by change i.val+1200<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
            rwa [he] at ht
          ·
            by_cases h5 : i.val<96
            · have ht := hcParitysupporthCheck21A1 ⟨i.val-80,by omega⟩ r
              have he : (⟨i.val-80+1280,by change i.val-80+1280<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1200,by change i.val+1200<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
              rwa [he] at ht
            ·
              by_cases h6 : i.val<112
              · have ht := hcParitysupporthCheck21A2 ⟨i.val-96,by omega⟩ r
                have he : (⟨i.val-96+1296,by change i.val-96+1296<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1200,by change i.val+1200<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
              ·
                have ht := hcParitysupporthCheck21B1 ⟨i.val-112,by omega⟩ r
                have he : (⟨i.val-112+1312,by change i.val-112+1312<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1200,by change i.val+1200<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
#print axioms hcParitysupporthIndexedGroup5
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
