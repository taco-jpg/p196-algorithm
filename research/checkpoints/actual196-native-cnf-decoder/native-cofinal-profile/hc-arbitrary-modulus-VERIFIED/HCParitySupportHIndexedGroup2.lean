import HCParitySupportHCheck9
import HCParitySupportHCheck10
import HCParitySupportHCheck11A
import HCParitySupportHCheck11B
import HCParitySupportHCheck12A
import HCParitySupportHCheck12B
import HCParitySupportHCheck13A
import HCParitySupportHCheck13B
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupporthIndexedGroup2 : ∀ (i : Fin 320) (r : Fin 2),
    HCParityHJointGate ⟨i.val+512,by change i.val+512<1873; have := i.isLt; omega⟩ r := by
  intro i r
  have hi := i.isLt
  by_cases h0 : i.val<64
  · have ht := hcParitysupporthCheck9 ⟨i.val-0,by omega⟩ r
    have he : (⟨i.val-0+512,by change i.val-0+512<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+512,by change i.val+512<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
    rwa [he] at ht
  ·
    by_cases h1 : i.val<128
    · have ht := hcParitysupporthCheck10 ⟨i.val-64,by omega⟩ r
      have he : (⟨i.val-64+576,by change i.val-64+576<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+512,by change i.val+512<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
      rwa [he] at ht
    ·
      by_cases h2 : i.val<160
      · have ht := hcParitysupporthCheck11A ⟨i.val-128,by omega⟩ r
        have he : (⟨i.val-128+640,by change i.val-128+640<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+512,by change i.val+512<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
        rwa [he] at ht
      ·
        by_cases h3 : i.val<192
        · have ht := hcParitysupporthCheck11B ⟨i.val-160,by omega⟩ r
          have he : (⟨i.val-160+672,by change i.val-160+672<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+512,by change i.val+512<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
          rwa [he] at ht
        ·
          by_cases h4 : i.val<224
          · have ht := hcParitysupporthCheck12A ⟨i.val-192,by omega⟩ r
            have he : (⟨i.val-192+704,by change i.val-192+704<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+512,by change i.val+512<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
            rwa [he] at ht
          ·
            by_cases h5 : i.val<256
            · have ht := hcParitysupporthCheck12B ⟨i.val-224,by omega⟩ r
              have he : (⟨i.val-224+736,by change i.val-224+736<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+512,by change i.val+512<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
              rwa [he] at ht
            ·
              by_cases h6 : i.val<288
              · have ht := hcParitysupporthCheck13A ⟨i.val-256,by omega⟩ r
                have he : (⟨i.val-256+768,by change i.val-256+768<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+512,by change i.val+512<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
              ·
                have ht := hcParitysupporthCheck13B ⟨i.val-288,by omega⟩ r
                have he : (⟨i.val-288+800,by change i.val-288+800<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+512,by change i.val+512<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
#print axioms hcParitysupporthIndexedGroup2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
