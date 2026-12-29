import HCParitySupportHCheck14A
import HCParitySupportHCheck14B
import HCParitySupportHCheck15A
import HCParitySupportHCheck15B
import HCParitySupportHCheck16A
import HCParitySupportHCheck16B
import HCParitySupportHCheck17A
import HCParitySupportHCheck17B
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupporthIndexedGroup3 : ∀ (i : Fin 256) (r : Fin 2),
    HCParityHJointGate ⟨i.val+832,by change i.val+832<1873; have := i.isLt; omega⟩ r := by
  intro i r
  have hi := i.isLt
  by_cases h0 : i.val<32
  · have ht := hcParitysupporthCheck14A ⟨i.val-0,by omega⟩ r
    have he : (⟨i.val-0+832,by change i.val-0+832<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+832,by change i.val+832<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
    rwa [he] at ht
  ·
    by_cases h1 : i.val<64
    · have ht := hcParitysupporthCheck14B ⟨i.val-32,by omega⟩ r
      have he : (⟨i.val-32+864,by change i.val-32+864<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+832,by change i.val+832<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
      rwa [he] at ht
    ·
      by_cases h2 : i.val<96
      · have ht := hcParitysupporthCheck15A ⟨i.val-64,by omega⟩ r
        have he : (⟨i.val-64+896,by change i.val-64+896<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+832,by change i.val+832<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
        rwa [he] at ht
      ·
        by_cases h3 : i.val<128
        · have ht := hcParitysupporthCheck15B ⟨i.val-96,by omega⟩ r
          have he : (⟨i.val-96+928,by change i.val-96+928<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+832,by change i.val+832<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
          rwa [he] at ht
        ·
          by_cases h4 : i.val<160
          · have ht := hcParitysupporthCheck16A ⟨i.val-128,by omega⟩ r
            have he : (⟨i.val-128+960,by change i.val-128+960<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+832,by change i.val+832<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
            rwa [he] at ht
          ·
            by_cases h5 : i.val<192
            · have ht := hcParitysupporthCheck16B ⟨i.val-160,by omega⟩ r
              have he : (⟨i.val-160+992,by change i.val-160+992<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+832,by change i.val+832<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
              rwa [he] at ht
            ·
              by_cases h6 : i.val<224
              · have ht := hcParitysupporthCheck17A ⟨i.val-192,by omega⟩ r
                have he : (⟨i.val-192+1024,by change i.val-192+1024<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+832,by change i.val+832<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
              ·
                have ht := hcParitysupporthCheck17B ⟨i.val-224,by omega⟩ r
                have he : (⟨i.val-224+1056,by change i.val-224+1056<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+832,by change i.val+832<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
#print axioms hcParitysupporthIndexedGroup3
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
