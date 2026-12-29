import HCParitySupportHIndexedGroup1
import HCParitySupportHIndexedGroup2
import HCParitySupportHIndexedGroup3
import HCParitySupportHIndexedGroup4
import HCParitySupportHIndexedGroup5
import HCParitySupportHIndexedGroup6
import HCParitySupportHIndexedGroup7
import HCParitySupportHIndexedGroup8
import HCParitySupportHIndexedGroup9
import HCParitySupportHIndexedGroup10
import HCParitySupportHIndexedGroup11
import HCParitySupportHIndexedGroup12
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupporthAll : ∀ i : Fin HCGraphHCount, ∀ r : Fin 2, HCParityHJointGate i r := by
  intro i r
  have hi : i.val<1873 := i.isLt
  by_cases h0 : i.val<512
  · have ht := hcParitysupporthIndexedGroup1 ⟨i.val-0,by omega⟩ r
    have he : (⟨i.val-0+0,by change i.val-0+0<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
    rwa [he] at ht
  ·
    by_cases h1 : i.val<832
    · have ht := hcParitysupporthIndexedGroup2 ⟨i.val-512,by omega⟩ r
      have he : (⟨i.val-512+512,by change i.val-512+512<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
      rwa [he] at ht
    ·
      by_cases h2 : i.val<1088
      · have ht := hcParitysupporthIndexedGroup3 ⟨i.val-832,by omega⟩ r
        have he : (⟨i.val-832+832,by change i.val-832+832<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
        rwa [he] at ht
      ·
        by_cases h3 : i.val<1200
        · have ht := hcParitysupporthIndexedGroup4 ⟨i.val-1088,by omega⟩ r
          have he : (⟨i.val-1088+1088,by change i.val-1088+1088<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
          rwa [he] at ht
        ·
          by_cases h4 : i.val<1328
          · have ht := hcParitysupporthIndexedGroup5 ⟨i.val-1200,by omega⟩ r
            have he : (⟨i.val-1200+1200,by change i.val-1200+1200<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
            rwa [he] at ht
          ·
            by_cases h5 : i.val<1456
            · have ht := hcParitysupporthIndexedGroup6 ⟨i.val-1328,by omega⟩ r
              have he : (⟨i.val-1328+1328,by change i.val-1328+1328<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
              rwa [he] at ht
            ·
              by_cases h6 : i.val<1520
              · have ht := hcParitysupporthIndexedGroup7 ⟨i.val-1456,by omega⟩ r
                have he : (⟨i.val-1456+1456,by change i.val-1456+1456<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
              ·
                by_cases h7 : i.val<1640
                · have ht := hcParitysupporthIndexedGroup8 ⟨i.val-1520,by omega⟩ r
                  have he : (⟨i.val-1520+1520,by change i.val-1520+1520<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                  rwa [he] at ht
                ·
                  by_cases h8 : i.val<1704
                  · have ht := hcParitysupporthIndexedGroup9 ⟨i.val-1640,by omega⟩ r
                    have he : (⟨i.val-1640+1640,by change i.val-1640+1640<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                    rwa [he] at ht
                  ·
                    by_cases h9 : i.val<1768
                    · have ht := hcParitysupporthIndexedGroup10 ⟨i.val-1704,by omega⟩ r
                      have he : (⟨i.val-1704+1704,by change i.val-1704+1704<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                      rwa [he] at ht
                    ·
                      by_cases h10 : i.val<1832
                      · have ht := hcParitysupporthIndexedGroup11 ⟨i.val-1768,by omega⟩ r
                        have he : (⟨i.val-1768+1768,by change i.val-1768+1768<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                        rwa [he] at ht
                      ·
                        have ht := hcParitysupporthIndexedGroup12 ⟨i.val-1832,by omega⟩ r
                        have he : (⟨i.val-1832+1832,by change i.val-1832+1832<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                        rwa [he] at ht
#print axioms hcParitysupporthAll
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
