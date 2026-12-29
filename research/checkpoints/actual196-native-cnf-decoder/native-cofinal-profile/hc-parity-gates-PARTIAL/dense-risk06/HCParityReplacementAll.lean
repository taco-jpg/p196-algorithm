import HCParityReplacementCheck1
import HCParityReplacementCheck2
import HCParityReplacementCheck3
import HCParityReplacementCheck4
import HCParityReplacementCheck5
import HCParityReplacementCheck6
import HCParityReplacementCheck7
import HCParityReplacementCheck8
import HCParityReplacementCheck9
import HCParityReplacementCheck10
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParityreplacementAll : ∀ i : Fin 153, HCParityReplacementGate i := by
  intro i
  have hi : i.val<153 := i.isLt
  by_cases h0 : i.val<16
  · have h := hcParityreplacementCheck1 ⟨i.val-0,by omega⟩
    have he : (⟨i.val-0+0,by omega⟩ : Fin 153)=i := Fin.ext (by dsimp <;> omega)
    rwa [he] at h
  ·
    by_cases h1 : i.val<32
    · have h := hcParityreplacementCheck2 ⟨i.val-16,by omega⟩
      have he : (⟨i.val-16+16,by omega⟩ : Fin 153)=i := Fin.ext (by dsimp <;> omega)
      rwa [he] at h
    ·
      by_cases h2 : i.val<48
      · have h := hcParityreplacementCheck3 ⟨i.val-32,by omega⟩
        have he : (⟨i.val-32+32,by omega⟩ : Fin 153)=i := Fin.ext (by dsimp <;> omega)
        rwa [he] at h
      ·
        by_cases h3 : i.val<64
        · have h := hcParityreplacementCheck4 ⟨i.val-48,by omega⟩
          have he : (⟨i.val-48+48,by omega⟩ : Fin 153)=i := Fin.ext (by dsimp <;> omega)
          rwa [he] at h
        ·
          by_cases h4 : i.val<80
          · have h := hcParityreplacementCheck5 ⟨i.val-64,by omega⟩
            have he : (⟨i.val-64+64,by omega⟩ : Fin 153)=i := Fin.ext (by dsimp <;> omega)
            rwa [he] at h
          ·
            by_cases h5 : i.val<96
            · have h := hcParityreplacementCheck6 ⟨i.val-80,by omega⟩
              have he : (⟨i.val-80+80,by omega⟩ : Fin 153)=i := Fin.ext (by dsimp <;> omega)
              rwa [he] at h
            ·
              by_cases h6 : i.val<112
              · have h := hcParityreplacementCheck7 ⟨i.val-96,by omega⟩
                have he : (⟨i.val-96+96,by omega⟩ : Fin 153)=i := Fin.ext (by dsimp <;> omega)
                rwa [he] at h
              ·
                by_cases h7 : i.val<128
                · have h := hcParityreplacementCheck8 ⟨i.val-112,by omega⟩
                  have he : (⟨i.val-112+112,by omega⟩ : Fin 153)=i := Fin.ext (by dsimp <;> omega)
                  rwa [he] at h
                ·
                  by_cases h8 : i.val<144
                  · have h := hcParityreplacementCheck9 ⟨i.val-128,by omega⟩
                    have he : (⟨i.val-128+128,by omega⟩ : Fin 153)=i := Fin.ext (by dsimp <;> omega)
                    rwa [he] at h
                  ·
                    have h := hcParityreplacementCheck10 ⟨i.val-144,by omega⟩
                    have he : (⟨i.val-144+144,by omega⟩ : Fin 153)=i := Fin.ext (by dsimp <;> omega)
                    rwa [he] at h
#print axioms hcParityreplacementAll
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
