import HCParitySupportCCheck9
import HCParitySupportCCheck10
import HCParitySupportCCheck11
import HCParitySupportCCheck12
import HCParitySupportCCheck13
import HCParitySupportCCheck14
import HCParitySupportCCheck15
import HCParitySupportCCheck16
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupportcGroup2 : ∀ (i : Fin 512) (r : Fin 2),
    HCParitySupportCGate ⟨i.val+512,by change i.val+512<2331; have := i.isLt; omega⟩ r := by
  intro i r
  have hi := i.isLt
  by_cases h0 : i.val<64
  · have ht := hcParitysupportcCheck9 ⟨i.val-0,by omega⟩ r
    have he : (⟨i.val-0+512,by change i.val-0+512<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+512,by change i.val+512<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
    rwa [he] at ht
  ·
    by_cases h1 : i.val<128
    · have ht := hcParitysupportcCheck10 ⟨i.val-64,by omega⟩ r
      have he : (⟨i.val-64+576,by change i.val-64+576<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+512,by change i.val+512<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
      rwa [he] at ht
    ·
      by_cases h2 : i.val<192
      · have ht := hcParitysupportcCheck11 ⟨i.val-128,by omega⟩ r
        have he : (⟨i.val-128+640,by change i.val-128+640<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+512,by change i.val+512<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
        rwa [he] at ht
      ·
        by_cases h3 : i.val<256
        · have ht := hcParitysupportcCheck12 ⟨i.val-192,by omega⟩ r
          have he : (⟨i.val-192+704,by change i.val-192+704<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+512,by change i.val+512<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
          rwa [he] at ht
        ·
          by_cases h4 : i.val<320
          · have ht := hcParitysupportcCheck13 ⟨i.val-256,by omega⟩ r
            have he : (⟨i.val-256+768,by change i.val-256+768<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+512,by change i.val+512<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
            rwa [he] at ht
          ·
            by_cases h5 : i.val<384
            · have ht := hcParitysupportcCheck14 ⟨i.val-320,by omega⟩ r
              have he : (⟨i.val-320+832,by change i.val-320+832<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+512,by change i.val+512<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
              rwa [he] at ht
            ·
              by_cases h6 : i.val<448
              · have ht := hcParitysupportcCheck15 ⟨i.val-384,by omega⟩ r
                have he : (⟨i.val-384+896,by change i.val-384+896<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+512,by change i.val+512<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
              ·
                have ht := hcParitysupportcCheck16 ⟨i.val-448,by omega⟩ r
                have he : (⟨i.val-448+960,by change i.val-448+960<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+512,by change i.val+512<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
#print axioms hcParitysupportcGroup2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
