import HCParitySupportCCheck17
import HCParitySupportCCheck18
import HCParitySupportCCheck19
import HCParitySupportCCheck20
import HCParitySupportCCheck21
import HCParitySupportCCheck22
import HCParitySupportCCheck23
import HCParitySupportCCheck24
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupportcGroup3 : ∀ (i : Fin 512) (r : Fin 2),
    HCParitySupportCGate ⟨i.val+1024,by change i.val+1024<2331; have := i.isLt; omega⟩ r := by
  intro i r
  have hi := i.isLt
  by_cases h0 : i.val<64
  · have ht := hcParitysupportcCheck17 ⟨i.val-0,by omega⟩ r
    have he : (⟨i.val-0+1024,by change i.val-0+1024<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+1024,by change i.val+1024<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
    rwa [he] at ht
  ·
    by_cases h1 : i.val<128
    · have ht := hcParitysupportcCheck18 ⟨i.val-64,by omega⟩ r
      have he : (⟨i.val-64+1088,by change i.val-64+1088<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+1024,by change i.val+1024<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
      rwa [he] at ht
    ·
      by_cases h2 : i.val<192
      · have ht := hcParitysupportcCheck19 ⟨i.val-128,by omega⟩ r
        have he : (⟨i.val-128+1152,by change i.val-128+1152<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+1024,by change i.val+1024<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
        rwa [he] at ht
      ·
        by_cases h3 : i.val<256
        · have ht := hcParitysupportcCheck20 ⟨i.val-192,by omega⟩ r
          have he : (⟨i.val-192+1216,by change i.val-192+1216<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+1024,by change i.val+1024<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
          rwa [he] at ht
        ·
          by_cases h4 : i.val<320
          · have ht := hcParitysupportcCheck21 ⟨i.val-256,by omega⟩ r
            have he : (⟨i.val-256+1280,by change i.val-256+1280<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+1024,by change i.val+1024<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
            rwa [he] at ht
          ·
            by_cases h5 : i.val<384
            · have ht := hcParitysupportcCheck22 ⟨i.val-320,by omega⟩ r
              have he : (⟨i.val-320+1344,by change i.val-320+1344<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+1024,by change i.val+1024<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
              rwa [he] at ht
            ·
              by_cases h6 : i.val<448
              · have ht := hcParitysupportcCheck23 ⟨i.val-384,by omega⟩ r
                have he : (⟨i.val-384+1408,by change i.val-384+1408<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+1024,by change i.val+1024<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
              ·
                have ht := hcParitysupportcCheck24 ⟨i.val-448,by omega⟩ r
                have he : (⟨i.val-448+1472,by change i.val-448+1472<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+1024,by change i.val+1024<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
#print axioms hcParitysupportcGroup3
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
