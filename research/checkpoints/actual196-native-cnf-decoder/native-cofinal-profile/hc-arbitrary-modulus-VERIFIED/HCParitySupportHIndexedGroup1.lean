import HCParitySupportHCheck1
import HCParitySupportHCheck2
import HCParitySupportHCheck3
import HCParitySupportHCheck4
import HCParitySupportHCheck5
import HCParitySupportHCheck6
import HCParitySupportHCheck7
import HCParitySupportHCheck8
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupporthIndexedGroup1 : ∀ (i : Fin 512) (r : Fin 2),
    HCParityHJointGate ⟨i.val+0,by change i.val+0<1873; have := i.isLt; omega⟩ r := by
  intro i r
  have hi := i.isLt
  by_cases h0 : i.val<64
  · have ht := hcParitysupporthCheck1 ⟨i.val-0,by omega⟩ r
    have he : (⟨i.val-0+0,by change i.val-0+0<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+0,by change i.val+0<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
    rwa [he] at ht
  ·
    by_cases h1 : i.val<128
    · have ht := hcParitysupporthCheck2 ⟨i.val-64,by omega⟩ r
      have he : (⟨i.val-64+64,by change i.val-64+64<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+0,by change i.val+0<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
      rwa [he] at ht
    ·
      by_cases h2 : i.val<192
      · have ht := hcParitysupporthCheck3 ⟨i.val-128,by omega⟩ r
        have he : (⟨i.val-128+128,by change i.val-128+128<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+0,by change i.val+0<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
        rwa [he] at ht
      ·
        by_cases h3 : i.val<256
        · have ht := hcParitysupporthCheck4 ⟨i.val-192,by omega⟩ r
          have he : (⟨i.val-192+192,by change i.val-192+192<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+0,by change i.val+0<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
          rwa [he] at ht
        ·
          by_cases h4 : i.val<320
          · have ht := hcParitysupporthCheck5 ⟨i.val-256,by omega⟩ r
            have he : (⟨i.val-256+256,by change i.val-256+256<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+0,by change i.val+0<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
            rwa [he] at ht
          ·
            by_cases h5 : i.val<384
            · have ht := hcParitysupporthCheck6 ⟨i.val-320,by omega⟩ r
              have he : (⟨i.val-320+320,by change i.val-320+320<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+0,by change i.val+0<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
              rwa [he] at ht
            ·
              by_cases h6 : i.val<448
              · have ht := hcParitysupporthCheck7 ⟨i.val-384,by omega⟩ r
                have he : (⟨i.val-384+384,by change i.val-384+384<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+0,by change i.val+0<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
              ·
                have ht := hcParitysupporthCheck8 ⟨i.val-448,by omega⟩ r
                have he : (⟨i.val-448+448,by change i.val-448+448<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+0,by change i.val+0<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
#print axioms hcParitysupporthIndexedGroup1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
