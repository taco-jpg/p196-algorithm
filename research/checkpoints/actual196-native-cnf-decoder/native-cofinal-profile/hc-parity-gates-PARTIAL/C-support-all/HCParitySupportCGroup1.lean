import HCParitySupportCCheck1
import HCParitySupportCCheck2
import HCParitySupportCCheck3
import HCParitySupportCCheck4
import HCParitySupportCCheck5
import HCParitySupportCCheck6
import HCParitySupportCCheck7
import HCParitySupportCCheck8
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupportcGroup1 : ∀ (i : Fin 512) (r : Fin 2),
    HCParitySupportCGate ⟨i.val+0,by change i.val+0<2331; have := i.isLt; omega⟩ r := by
  intro i r
  have hi := i.isLt
  by_cases h0 : i.val<64
  · have ht := hcParitysupportcCheck1 ⟨i.val-0,by omega⟩ r
    have he : (⟨i.val-0+0,by change i.val-0+0<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+0,by change i.val+0<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
    rwa [he] at ht
  ·
    by_cases h1 : i.val<128
    · have ht := hcParitysupportcCheck2 ⟨i.val-64,by omega⟩ r
      have he : (⟨i.val-64+64,by change i.val-64+64<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+0,by change i.val+0<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
      rwa [he] at ht
    ·
      by_cases h2 : i.val<192
      · have ht := hcParitysupportcCheck3 ⟨i.val-128,by omega⟩ r
        have he : (⟨i.val-128+128,by change i.val-128+128<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+0,by change i.val+0<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
        rwa [he] at ht
      ·
        by_cases h3 : i.val<256
        · have ht := hcParitysupportcCheck4 ⟨i.val-192,by omega⟩ r
          have he : (⟨i.val-192+192,by change i.val-192+192<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+0,by change i.val+0<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
          rwa [he] at ht
        ·
          by_cases h4 : i.val<320
          · have ht := hcParitysupportcCheck5 ⟨i.val-256,by omega⟩ r
            have he : (⟨i.val-256+256,by change i.val-256+256<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+0,by change i.val+0<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
            rwa [he] at ht
          ·
            by_cases h5 : i.val<384
            · have ht := hcParitysupportcCheck6 ⟨i.val-320,by omega⟩ r
              have he : (⟨i.val-320+320,by change i.val-320+320<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+0,by change i.val+0<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
              rwa [he] at ht
            ·
              by_cases h6 : i.val<448
              · have ht := hcParitysupportcCheck7 ⟨i.val-384,by omega⟩ r
                have he : (⟨i.val-384+384,by change i.val-384+384<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+0,by change i.val+0<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
              ·
                have ht := hcParitysupportcCheck8 ⟨i.val-448,by omega⟩ r
                have he : (⟨i.val-448+448,by change i.val-448+448<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+0,by change i.val+0<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
#print axioms hcParitysupportcGroup1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
