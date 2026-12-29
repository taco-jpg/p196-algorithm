import HCParitySupportCCheck33
import HCParitySupportCCheck34
import HCParitySupportCCheck35S1
import HCParitySupportCCheck35S2
import HCParitySupportCCheck35S3
import HCParitySupportCCheck35S4
import HCParitySupportCCheck36S1
import HCParitySupportCCheck36S2
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupportcGroup5 : ∀ (i : Fin 224) (r : Fin 2),
    HCParitySupportCGate ⟨i.val+2048,by change i.val+2048<2331; have := i.isLt; omega⟩ r := by
  intro i r
  have hi := i.isLt
  by_cases h0 : i.val<64
  · have ht := hcParitysupportcCheck33 ⟨i.val-0,by omega⟩ r
    have he : (⟨i.val-0+2048,by change i.val-0+2048<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+2048,by change i.val+2048<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
    rwa [he] at ht
  ·
    by_cases h1 : i.val<128
    · have ht := hcParitysupportcCheck34 ⟨i.val-64,by omega⟩ r
      have he : (⟨i.val-64+2112,by change i.val-64+2112<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+2048,by change i.val+2048<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
      rwa [he] at ht
    ·
      by_cases h2 : i.val<144
      · have ht := hcParitysupportcCheck35S1 ⟨i.val-128,by omega⟩ r
        have he : (⟨i.val-128+2176,by change i.val-128+2176<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+2048,by change i.val+2048<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
        rwa [he] at ht
      ·
        by_cases h3 : i.val<160
        · have ht := hcParitysupportcCheck35S2 ⟨i.val-144,by omega⟩ r
          have he : (⟨i.val-144+2192,by change i.val-144+2192<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+2048,by change i.val+2048<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
          rwa [he] at ht
        ·
          by_cases h4 : i.val<176
          · have ht := hcParitysupportcCheck35S3 ⟨i.val-160,by omega⟩ r
            have he : (⟨i.val-160+2208,by change i.val-160+2208<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+2048,by change i.val+2048<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
            rwa [he] at ht
          ·
            by_cases h5 : i.val<192
            · have ht := hcParitysupportcCheck35S4 ⟨i.val-176,by omega⟩ r
              have he : (⟨i.val-176+2224,by change i.val-176+2224<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+2048,by change i.val+2048<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
              rwa [he] at ht
            ·
              by_cases h6 : i.val<208
              · have ht := hcParitysupportcCheck36S1 ⟨i.val-192,by omega⟩ r
                have he : (⟨i.val-192+2240,by change i.val-192+2240<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+2048,by change i.val+2048<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
              ·
                have ht := hcParitysupportcCheck36S2 ⟨i.val-208,by omega⟩ r
                have he : (⟨i.val-208+2256,by change i.val-208+2256<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+2048,by change i.val+2048<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
#print axioms hcParitysupportcGroup5
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
