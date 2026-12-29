import HCPhaseCArcBench
import HCPhaseCArcCheck1
import HCPhaseCArcCheck2
import HCPhaseCArcCheck3
import HCPhaseCArcCheck4
import HCPhaseCArcCheck5
import HCPhaseCArcCheck6
import HCPhaseCArcCheck7
import HCPhaseCArcCheck8
import HCPhaseCArcCheck9
import HCPhaseCArcCheck10
import HCPhaseCArcCheck11
import HCPhaseCArcCheck12
import HCPhaseCArcCheck13
import HCPhaseCArcCheck14
import HCPhaseCArcCheck15
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcPhaseC_arc_all : ∀ i : Fin HCPhaseCArcCount, HCPhaseCNewArcOK i := by
  intro i
  have hi : i.val<952 := i.isLt
  by_cases h0 : i.val<32
  · have h := hcPhaseC_arc_benchmark ⟨i.val-0,by omega⟩
    have he : (⟨i.val-0+0,by omega⟩ : Fin HCPhaseCArcCount)=i := Fin.ext (by dsimp; omega)
    rwa [he] at h
  ·
    by_cases h1 : i.val<96
    · have h := hcPhaseC_arc_chunk32 ⟨i.val-32,by omega⟩
      have he : (⟨i.val-32+32,by omega⟩ : Fin HCPhaseCArcCount)=i := Fin.ext (by dsimp; omega)
      rwa [he] at h
    ·
      by_cases h2 : i.val<160
      · have h := hcPhaseC_arc_chunk96 ⟨i.val-96,by omega⟩
        have he : (⟨i.val-96+96,by omega⟩ : Fin HCPhaseCArcCount)=i := Fin.ext (by dsimp; omega)
        rwa [he] at h
      ·
        by_cases h3 : i.val<224
        · have h := hcPhaseC_arc_chunk160 ⟨i.val-160,by omega⟩
          have he : (⟨i.val-160+160,by omega⟩ : Fin HCPhaseCArcCount)=i := Fin.ext (by dsimp; omega)
          rwa [he] at h
        ·
          by_cases h4 : i.val<288
          · have h := hcPhaseC_arc_chunk224 ⟨i.val-224,by omega⟩
            have he : (⟨i.val-224+224,by omega⟩ : Fin HCPhaseCArcCount)=i := Fin.ext (by dsimp; omega)
            rwa [he] at h
          ·
            by_cases h5 : i.val<352
            · have h := hcPhaseC_arc_chunk288 ⟨i.val-288,by omega⟩
              have he : (⟨i.val-288+288,by omega⟩ : Fin HCPhaseCArcCount)=i := Fin.ext (by dsimp; omega)
              rwa [he] at h
            ·
              by_cases h6 : i.val<416
              · have h := hcPhaseC_arc_chunk352 ⟨i.val-352,by omega⟩
                have he : (⟨i.val-352+352,by omega⟩ : Fin HCPhaseCArcCount)=i := Fin.ext (by dsimp; omega)
                rwa [he] at h
              ·
                by_cases h7 : i.val<480
                · have h := hcPhaseC_arc_chunk416 ⟨i.val-416,by omega⟩
                  have he : (⟨i.val-416+416,by omega⟩ : Fin HCPhaseCArcCount)=i := Fin.ext (by dsimp; omega)
                  rwa [he] at h
                ·
                  by_cases h8 : i.val<544
                  · have h := hcPhaseC_arc_chunk480 ⟨i.val-480,by omega⟩
                    have he : (⟨i.val-480+480,by omega⟩ : Fin HCPhaseCArcCount)=i := Fin.ext (by dsimp; omega)
                    rwa [he] at h
                  ·
                    by_cases h9 : i.val<608
                    · have h := hcPhaseC_arc_chunk544 ⟨i.val-544,by omega⟩
                      have he : (⟨i.val-544+544,by omega⟩ : Fin HCPhaseCArcCount)=i := Fin.ext (by dsimp; omega)
                      rwa [he] at h
                    ·
                      by_cases h10 : i.val<672
                      · have h := hcPhaseC_arc_chunk608 ⟨i.val-608,by omega⟩
                        have he : (⟨i.val-608+608,by omega⟩ : Fin HCPhaseCArcCount)=i := Fin.ext (by dsimp; omega)
                        rwa [he] at h
                      ·
                        by_cases h11 : i.val<736
                        · have h := hcPhaseC_arc_chunk672 ⟨i.val-672,by omega⟩
                          have he : (⟨i.val-672+672,by omega⟩ : Fin HCPhaseCArcCount)=i := Fin.ext (by dsimp; omega)
                          rwa [he] at h
                        ·
                          by_cases h12 : i.val<800
                          · have h := hcPhaseC_arc_chunk736 ⟨i.val-736,by omega⟩
                            have he : (⟨i.val-736+736,by omega⟩ : Fin HCPhaseCArcCount)=i := Fin.ext (by dsimp; omega)
                            rwa [he] at h
                          ·
                            by_cases h13 : i.val<864
                            · have h := hcPhaseC_arc_chunk800 ⟨i.val-800,by omega⟩
                              have he : (⟨i.val-800+800,by omega⟩ : Fin HCPhaseCArcCount)=i := Fin.ext (by dsimp; omega)
                              rwa [he] at h
                            ·
                              by_cases h14 : i.val<928
                              · have h := hcPhaseC_arc_chunk864 ⟨i.val-864,by omega⟩
                                have he : (⟨i.val-864+864,by omega⟩ : Fin HCPhaseCArcCount)=i := Fin.ext (by dsimp; omega)
                                rwa [he] at h
                              ·
                                have h := hcPhaseC_arc_chunk928 ⟨i.val-928,by omega⟩
                                have he : (⟨i.val-928+928,by omega⟩ : Fin HCPhaseCArcCount)=i := Fin.ext (by dsimp; omega)
                                rwa [he] at h
#print axioms hcPhaseC_arc_all
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
