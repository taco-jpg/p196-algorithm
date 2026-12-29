import HCParitySupportHCheck29A1S2
import HCParitySupportHCheck29A2S1
import HCParitySupportHCheck29A2S2
import HCParitySupportHCheck29B1S1
import HCParitySupportHCheck29B1S2
import HCParitySupportHCheck29B2S1
import HCParitySupportHCheck29B2S2
import HCParitySupportHCheck30A1S1
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupporthIndexedGroup11 : ∀ (i : Fin 64) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1768,by change i.val+1768<1873; have := i.isLt; omega⟩ r := by
  intro i r
  have hi := i.isLt
  by_cases h0 : i.val<8
  · have ht := hcParitysupporthCheck29A1S2 ⟨i.val-0,by omega⟩ r
    have he : (⟨i.val-0+1768,by change i.val-0+1768<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1768,by change i.val+1768<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
    rwa [he] at ht
  ·
    by_cases h1 : i.val<16
    · have ht := hcParitysupporthCheck29A2S1 ⟨i.val-8,by omega⟩ r
      have he : (⟨i.val-8+1776,by change i.val-8+1776<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1768,by change i.val+1768<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
      rwa [he] at ht
    ·
      by_cases h2 : i.val<24
      · have ht := hcParitysupporthCheck29A2S2 ⟨i.val-16,by omega⟩ r
        have he : (⟨i.val-16+1784,by change i.val-16+1784<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1768,by change i.val+1768<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
        rwa [he] at ht
      ·
        by_cases h3 : i.val<32
        · have ht := hcParitysupporthCheck29B1S1 ⟨i.val-24,by omega⟩ r
          have he : (⟨i.val-24+1792,by change i.val-24+1792<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1768,by change i.val+1768<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
          rwa [he] at ht
        ·
          by_cases h4 : i.val<40
          · have ht := hcParitysupporthCheck29B1S2 ⟨i.val-32,by omega⟩ r
            have he : (⟨i.val-32+1800,by change i.val-32+1800<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1768,by change i.val+1768<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
            rwa [he] at ht
          ·
            by_cases h5 : i.val<48
            · have ht := hcParitysupporthCheck29B2S1 ⟨i.val-40,by omega⟩ r
              have he : (⟨i.val-40+1808,by change i.val-40+1808<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1768,by change i.val+1768<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
              rwa [he] at ht
            ·
              by_cases h6 : i.val<56
              · have ht := hcParitysupporthCheck29B2S2 ⟨i.val-48,by omega⟩ r
                have he : (⟨i.val-48+1816,by change i.val-48+1816<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1768,by change i.val+1768<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
              ·
                have ht := hcParitysupporthCheck30A1S1 ⟨i.val-56,by omega⟩ r
                have he : (⟨i.val-56+1824,by change i.val-56+1824<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1768,by change i.val+1768<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
#print axioms hcParitysupporthIndexedGroup11
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
