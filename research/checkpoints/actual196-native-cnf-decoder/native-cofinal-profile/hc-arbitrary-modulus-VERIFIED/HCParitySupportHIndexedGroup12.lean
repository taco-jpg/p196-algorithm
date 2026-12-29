import HCParitySupportHCheck30A1S2
import HCParitySupportHCheck30A2S1
import HCParitySupportHCheck30A2S2
import HCParitySupportHCheck30B1S1
import HCParitySupportHCheck30B1S2
import HCParitySupportHCheck30B2
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupporthIndexedGroup12 : ∀ (i : Fin 41) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1832,by change i.val+1832<1873; have := i.isLt; omega⟩ r := by
  intro i r
  have hi := i.isLt
  by_cases h0 : i.val<8
  · have ht := hcParitysupporthCheck30A1S2 ⟨i.val-0,by omega⟩ r
    have he : (⟨i.val-0+1832,by change i.val-0+1832<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1832,by change i.val+1832<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
    rwa [he] at ht
  ·
    by_cases h1 : i.val<16
    · have ht := hcParitysupporthCheck30A2S1 ⟨i.val-8,by omega⟩ r
      have he : (⟨i.val-8+1840,by change i.val-8+1840<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1832,by change i.val+1832<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
      rwa [he] at ht
    ·
      by_cases h2 : i.val<24
      · have ht := hcParitysupporthCheck30A2S2 ⟨i.val-16,by omega⟩ r
        have he : (⟨i.val-16+1848,by change i.val-16+1848<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1832,by change i.val+1832<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
        rwa [he] at ht
      ·
        by_cases h3 : i.val<32
        · have ht := hcParitysupporthCheck30B1S1 ⟨i.val-24,by omega⟩ r
          have he : (⟨i.val-24+1856,by change i.val-24+1856<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1832,by change i.val+1832<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
          rwa [he] at ht
        ·
          by_cases h4 : i.val<40
          · have ht := hcParitysupporthCheck30B1S2 ⟨i.val-32,by omega⟩ r
            have he : (⟨i.val-32+1864,by change i.val-32+1864<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1832,by change i.val+1832<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
            rwa [he] at ht
          ·
            have ht := hcParitysupporthCheck30B2 ⟨i.val-40,by omega⟩ r
            have he : (⟨i.val-40+1872,by change i.val-40+1872<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1832,by change i.val+1832<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
            rwa [he] at ht
#print axioms hcParitysupporthIndexedGroup12
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
