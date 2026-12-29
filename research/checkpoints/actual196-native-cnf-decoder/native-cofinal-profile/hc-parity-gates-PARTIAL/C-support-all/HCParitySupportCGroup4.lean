import HCParitySupportCCheck25
import HCParitySupportCCheck26
import HCParitySupportCCheck27
import HCParitySupportCCheck28
import HCParitySupportCCheck29
import HCParitySupportC64Bench
import HCParitySupportCCheck31
import HCParitySupportCCheck32
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupportcGroup4 : ∀ (i : Fin 512) (r : Fin 2),
    HCParitySupportCGate ⟨i.val+1536,by change i.val+1536<2331; have := i.isLt; omega⟩ r := by
  intro i r
  have hi := i.isLt
  by_cases h0 : i.val<64
  · have ht := hcParitysupportcCheck25 ⟨i.val-0,by omega⟩ r
    have he : (⟨i.val-0+1536,by change i.val-0+1536<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+1536,by change i.val+1536<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
    rwa [he] at ht
  ·
    by_cases h1 : i.val<128
    · have ht := hcParitysupportcCheck26 ⟨i.val-64,by omega⟩ r
      have he : (⟨i.val-64+1600,by change i.val-64+1600<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+1536,by change i.val+1536<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
      rwa [he] at ht
    ·
      by_cases h2 : i.val<192
      · have ht := hcParitysupportcCheck27 ⟨i.val-128,by omega⟩ r
        have he : (⟨i.val-128+1664,by change i.val-128+1664<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+1536,by change i.val+1536<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
        rwa [he] at ht
      ·
        by_cases h3 : i.val<256
        · have ht := hcParitysupportcCheck28 ⟨i.val-192,by omega⟩ r
          have he : (⟨i.val-192+1728,by change i.val-192+1728<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+1536,by change i.val+1536<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
          rwa [he] at ht
        ·
          by_cases h4 : i.val<320
          · have ht := hcParitysupportcCheck29 ⟨i.val-256,by omega⟩ r
            have he : (⟨i.val-256+1792,by change i.val-256+1792<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+1536,by change i.val+1536<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
            rwa [he] at ht
          ·
            by_cases h5 : i.val<384
            · have ht := hcParitySupportC64_bench ⟨i.val-320,by omega⟩ r
              have he : (⟨i.val-320+1856,by change i.val-320+1856<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+1536,by change i.val+1536<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
              rwa [he] at ht
            ·
              by_cases h6 : i.val<448
              · have ht := hcParitysupportcCheck31 ⟨i.val-384,by omega⟩ r
                have he : (⟨i.val-384+1920,by change i.val-384+1920<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+1536,by change i.val+1536<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
              ·
                have ht := hcParitysupportcCheck32 ⟨i.val-448,by omega⟩ r
                have he : (⟨i.val-448+1984,by change i.val-448+1984<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+1536,by change i.val+1536<2331; omega⟩ := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
#print axioms hcParitysupportcGroup4
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
