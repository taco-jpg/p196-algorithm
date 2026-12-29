import HCParitySupportHCheck27A1S2
import HCParitySupportHCheck27A2S1
import HCParitySupportHCheck27A2S2
import HCParitySupportHCheck27B1S1
import HCParitySupportHCheck27B1S2
import HCParitySupportHCheck27B2S1
import HCParitySupportHCheck27B2S2
import HCParitySupportHCheck28A1S1
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupporthIndexedGroup9 : ∀ (i : Fin 64) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1640,by change i.val+1640<1873; have := i.isLt; omega⟩ r := by
  intro i r
  have hi := i.isLt
  by_cases h0 : i.val<8
  · have ht := hcParitysupporthCheck27A1S2 ⟨i.val-0,by omega⟩ r
    have he : (⟨i.val-0+1640,by change i.val-0+1640<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1640,by change i.val+1640<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
    rwa [he] at ht
  ·
    by_cases h1 : i.val<16
    · have ht := hcParitysupporthCheck27A2S1 ⟨i.val-8,by omega⟩ r
      have he : (⟨i.val-8+1648,by change i.val-8+1648<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1640,by change i.val+1640<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
      rwa [he] at ht
    ·
      by_cases h2 : i.val<24
      · have ht := hcParitysupporthCheck27A2S2 ⟨i.val-16,by omega⟩ r
        have he : (⟨i.val-16+1656,by change i.val-16+1656<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1640,by change i.val+1640<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
        rwa [he] at ht
      ·
        by_cases h3 : i.val<32
        · have ht := hcParitysupporthCheck27B1S1 ⟨i.val-24,by omega⟩ r
          have he : (⟨i.val-24+1664,by change i.val-24+1664<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1640,by change i.val+1640<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
          rwa [he] at ht
        ·
          by_cases h4 : i.val<40
          · have ht := hcParitysupporthCheck27B1S2 ⟨i.val-32,by omega⟩ r
            have he : (⟨i.val-32+1672,by change i.val-32+1672<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1640,by change i.val+1640<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
            rwa [he] at ht
          ·
            by_cases h5 : i.val<48
            · have ht := hcParitysupporthCheck27B2S1 ⟨i.val-40,by omega⟩ r
              have he : (⟨i.val-40+1680,by change i.val-40+1680<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1640,by change i.val+1640<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
              rwa [he] at ht
            ·
              by_cases h6 : i.val<56
              · have ht := hcParitysupporthCheck27B2S2 ⟨i.val-48,by omega⟩ r
                have he : (⟨i.val-48+1688,by change i.val-48+1688<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1640,by change i.val+1640<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
              ·
                have ht := hcParitysupporthCheck28A1S1 ⟨i.val-56,by omega⟩ r
                have he : (⟨i.val-56+1696,by change i.val-56+1696<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+1640,by change i.val+1640<1873; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
#print axioms hcParitysupporthIndexedGroup9
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
