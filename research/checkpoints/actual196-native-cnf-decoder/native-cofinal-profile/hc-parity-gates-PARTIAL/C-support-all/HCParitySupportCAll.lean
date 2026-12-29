import HCParitySupportCGroup1
import HCParitySupportCGroup2
import HCParitySupportCGroup3
import HCParitySupportCGroup4
import HCParitySupportCGroup5
import HCParitySupportCGroup6
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupportcAll : ∀ i : Fin HCGraphCCount, ∀ r : Fin 2, HCParitySupportCGate i r := by
  intro i r
  have hi : i.val<2331 := i.isLt
  by_cases h0 : i.val<512
  · have ht := hcParitysupportcGroup1 ⟨i.val-0,by omega⟩ r
    have he : (⟨i.val-0+0,by change i.val-0+0<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
    rwa [he] at ht
  ·
    by_cases h1 : i.val<1024
    · have ht := hcParitysupportcGroup2 ⟨i.val-512,by omega⟩ r
      have he : (⟨i.val-512+512,by change i.val-512+512<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
      rwa [he] at ht
    ·
      by_cases h2 : i.val<1536
      · have ht := hcParitysupportcGroup3 ⟨i.val-1024,by omega⟩ r
        have he : (⟨i.val-1024+1024,by change i.val-1024+1024<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
        rwa [he] at ht
      ·
        by_cases h3 : i.val<2048
        · have ht := hcParitysupportcGroup4 ⟨i.val-1536,by omega⟩ r
          have he : (⟨i.val-1536+1536,by change i.val-1536+1536<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
          rwa [he] at ht
        ·
          by_cases h4 : i.val<2272
          · have ht := hcParitysupportcGroup5 ⟨i.val-2048,by omega⟩ r
            have he : (⟨i.val-2048+2048,by change i.val-2048+2048<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
            rwa [he] at ht
          ·
            have ht := hcParitysupportcGroup6 ⟨i.val-2272,by omega⟩ r
            have he : (⟨i.val-2272+2272,by change i.val-2272+2272<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
            rwa [he] at ht
#print axioms hcParitysupportcAll
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
