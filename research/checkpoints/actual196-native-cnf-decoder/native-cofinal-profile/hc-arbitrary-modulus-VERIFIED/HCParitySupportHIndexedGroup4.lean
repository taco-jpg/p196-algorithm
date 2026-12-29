import HCParitySupportHCheck18A1
import HCParitySupportHCheck18A2
import HCParitySupportHCheck18A3
import HCParitySupportHCheck18B1
import HCParitySupportHCheck18B2
import HCParitySupportHCheck19A1
import HCParitySupportHCheck19A2
import HCParitySupportHCheck19B1
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupporthIndexedGroup4 : ∀ (i : Fin 112) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1088,by change i.val+1088<1873; have := i.isLt; omega⟩ r := by
  intro i r
  have hi := i.isLt
  by_cases h0 : i.val<8
  · have ht := hcParitysupporthCheck18A1 ⟨i.val-0,by omega⟩ r
    have he : (⟨i.val-0+1088,by change i.val-0+1088<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1088,by change i.val+1088<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
    rwa [he] at ht
  ·
    by_cases h1 : i.val<16
    · have ht := hcParitysupporthCheck18A2 ⟨i.val-8,by omega⟩ r
      have he : (⟨i.val-8+1096,by change i.val-8+1096<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1088,by change i.val+1088<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
      rwa [he] at ht
    ·
      by_cases h2 : i.val<32
      · have ht := hcParitysupporthCheck18A3 ⟨i.val-16,by omega⟩ r
        have he : (⟨i.val-16+1104,by change i.val-16+1104<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1088,by change i.val+1088<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
        rwa [he] at ht
      ·
        by_cases h3 : i.val<48
        · have ht := hcParitysupporthCheck18B1 ⟨i.val-32,by omega⟩ r
          have he : (⟨i.val-32+1120,by change i.val-32+1120<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1088,by change i.val+1088<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
          rwa [he] at ht
        ·
          by_cases h4 : i.val<64
          · have ht := hcParitysupporthCheck18B2 ⟨i.val-48,by omega⟩ r
            have he : (⟨i.val-48+1136,by change i.val-48+1136<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1088,by change i.val+1088<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
            rwa [he] at ht
          ·
            by_cases h5 : i.val<80
            · have ht := hcParitysupporthCheck19A1 ⟨i.val-64,by omega⟩ r
              have he : (⟨i.val-64+1152,by change i.val-64+1152<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1088,by change i.val+1088<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
              rwa [he] at ht
            ·
              by_cases h6 : i.val<96
              · have ht := hcParitysupporthCheck19A2 ⟨i.val-80,by omega⟩ r
                have he : (⟨i.val-80+1168,by change i.val-80+1168<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1088,by change i.val+1088<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
              ·
                have ht := hcParitysupporthCheck19B1 ⟨i.val-96,by omega⟩ r
                have he : (⟨i.val-96+1184,by change i.val-96+1184<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1088,by change i.val+1088<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
#print axioms hcParitysupporthIndexedGroup4
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
