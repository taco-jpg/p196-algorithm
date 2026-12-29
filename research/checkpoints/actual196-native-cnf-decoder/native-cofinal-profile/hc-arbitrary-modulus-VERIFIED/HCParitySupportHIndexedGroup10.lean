import HCParitySupportHCheck28A1S2
import HCParitySupportHCheck28A2S1
import HCParitySupportHCheck28A2S2
import HCParitySupportHCheck28B1S1
import HCParitySupportHCheck28B1S2
import HCParitySupportHCheck28B2S1
import HCParitySupportHCheck28B2S2
import HCParitySupportHCheck29A1S1
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupporthIndexedGroup10 : ∀ (i : Fin 64) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1704,by change i.val+1704<1873; have := i.isLt; omega⟩ r := by
  intro i r
  have hi := i.isLt
  by_cases h0 : i.val<8
  · have ht := hcParitysupporthCheck28A1S2 ⟨i.val-0,by omega⟩ r
    have he : (⟨i.val-0+1704,by change i.val-0+1704<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1704,by change i.val+1704<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
    rwa [he] at ht
  ·
    by_cases h1 : i.val<16
    · have ht := hcParitysupporthCheck28A2S1 ⟨i.val-8,by omega⟩ r
      have he : (⟨i.val-8+1712,by change i.val-8+1712<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1704,by change i.val+1704<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
      rwa [he] at ht
    ·
      by_cases h2 : i.val<24
      · have ht := hcParitysupporthCheck28A2S2 ⟨i.val-16,by omega⟩ r
        have he : (⟨i.val-16+1720,by change i.val-16+1720<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1704,by change i.val+1704<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
        rwa [he] at ht
      ·
        by_cases h3 : i.val<32
        · have ht := hcParitysupporthCheck28B1S1 ⟨i.val-24,by omega⟩ r
          have he : (⟨i.val-24+1728,by change i.val-24+1728<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1704,by change i.val+1704<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
          rwa [he] at ht
        ·
          by_cases h4 : i.val<40
          · have ht := hcParitysupporthCheck28B1S2 ⟨i.val-32,by omega⟩ r
            have he : (⟨i.val-32+1736,by change i.val-32+1736<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1704,by change i.val+1704<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
            rwa [he] at ht
          ·
            by_cases h5 : i.val<48
            · have ht := hcParitysupporthCheck28B2S1 ⟨i.val-40,by omega⟩ r
              have he : (⟨i.val-40+1744,by change i.val-40+1744<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1704,by change i.val+1704<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
              rwa [he] at ht
            ·
              by_cases h6 : i.val<56
              · have ht := hcParitysupporthCheck28B2S2 ⟨i.val-48,by omega⟩ r
                have he : (⟨i.val-48+1752,by change i.val-48+1752<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1704,by change i.val+1704<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
              ·
                have ht := hcParitysupporthCheck29A1S1 ⟨i.val-56,by omega⟩ r
                have he : (⟨i.val-56+1760,by change i.val-56+1760<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1704,by change i.val+1704<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
#print axioms hcParitysupporthIndexedGroup10
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
