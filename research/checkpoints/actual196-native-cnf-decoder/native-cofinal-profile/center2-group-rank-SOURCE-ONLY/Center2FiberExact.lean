import Center2FiberChecks1
import Center2FiberChecks2
import Center2FiberChecks3
import Center2FiberChecks4
import Center2FiberChecks5
import Center2FiberChecks6
import Center2FiberChecks7
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem center2_fiber_cert : ∀ (i : Fin 223) (q : Fin 19), center2FiberCheck i q=true := by
  intro i q
  have hbound := i.isLt
  by_cases hh0 : i.val<8
  · have hh : i.val-0<8 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (center2_fiber_chunk0 ⟨i.val-0,hh⟩ q)
  ·
    by_cases hh8 : i.val<16
    · have hh : i.val-8<8 := by omega
      have he : (⟨(i.val-8)+8,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-8+8=i.val; omega)
      simpa only [he] using (center2_fiber_chunk8 ⟨i.val-8,hh⟩ q)
    ·
      by_cases hh16 : i.val<24
      · have hh : i.val-16<8 := by omega
        have he : (⟨(i.val-16)+16,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-16+16=i.val; omega)
        simpa only [he] using (center2_fiber_chunk16 ⟨i.val-16,hh⟩ q)
      ·
        by_cases hh24 : i.val<32
        · have hh : i.val-24<8 := by omega
          have he : (⟨(i.val-24)+24,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-24+24=i.val; omega)
          simpa only [he] using (center2_fiber_chunk24 ⟨i.val-24,hh⟩ q)
        ·
          by_cases hh32 : i.val<40
          · have hh : i.val-32<8 := by omega
            have he : (⟨(i.val-32)+32,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-32+32=i.val; omega)
            simpa only [he] using (center2_fiber_chunk32 ⟨i.val-32,hh⟩ q)
          ·
            by_cases hh40 : i.val<48
            · have hh : i.val-40<8 := by omega
              have he : (⟨(i.val-40)+40,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-40+40=i.val; omega)
              simpa only [he] using (center2_fiber_chunk40 ⟨i.val-40,hh⟩ q)
            ·
              by_cases hh48 : i.val<56
              · have hh : i.val-48<8 := by omega
                have he : (⟨(i.val-48)+48,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-48+48=i.val; omega)
                simpa only [he] using (center2_fiber_chunk48 ⟨i.val-48,hh⟩ q)
              ·
                by_cases hh56 : i.val<64
                · have hh : i.val-56<8 := by omega
                  have he : (⟨(i.val-56)+56,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-56+56=i.val; omega)
                  simpa only [he] using (center2_fiber_chunk56 ⟨i.val-56,hh⟩ q)
                ·
                  by_cases hh64 : i.val<72
                  · have hh : i.val-64<8 := by omega
                    have he : (⟨(i.val-64)+64,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-64+64=i.val; omega)
                    simpa only [he] using (center2_fiber_chunk64 ⟨i.val-64,hh⟩ q)
                  ·
                    by_cases hh72 : i.val<80
                    · have hh : i.val-72<8 := by omega
                      have he : (⟨(i.val-72)+72,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-72+72=i.val; omega)
                      simpa only [he] using (center2_fiber_chunk72 ⟨i.val-72,hh⟩ q)
                    ·
                      by_cases hh80 : i.val<88
                      · have hh : i.val-80<8 := by omega
                        have he : (⟨(i.val-80)+80,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-80+80=i.val; omega)
                        simpa only [he] using (center2_fiber_chunk80 ⟨i.val-80,hh⟩ q)
                      ·
                        by_cases hh88 : i.val<96
                        · have hh : i.val-88<8 := by omega
                          have he : (⟨(i.val-88)+88,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-88+88=i.val; omega)
                          simpa only [he] using (center2_fiber_chunk88 ⟨i.val-88,hh⟩ q)
                        ·
                          by_cases hh96 : i.val<104
                          · have hh : i.val-96<8 := by omega
                            have he : (⟨(i.val-96)+96,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-96+96=i.val; omega)
                            simpa only [he] using (center2_fiber_chunk96 ⟨i.val-96,hh⟩ q)
                          ·
                            by_cases hh104 : i.val<112
                            · have hh : i.val-104<8 := by omega
                              have he : (⟨(i.val-104)+104,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-104+104=i.val; omega)
                              simpa only [he] using (center2_fiber_chunk104 ⟨i.val-104,hh⟩ q)
                            ·
                              by_cases hh112 : i.val<120
                              · have hh : i.val-112<8 := by omega
                                have he : (⟨(i.val-112)+112,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-112+112=i.val; omega)
                                simpa only [he] using (center2_fiber_chunk112 ⟨i.val-112,hh⟩ q)
                              ·
                                by_cases hh120 : i.val<128
                                · have hh : i.val-120<8 := by omega
                                  have he : (⟨(i.val-120)+120,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-120+120=i.val; omega)
                                  simpa only [he] using (center2_fiber_chunk120 ⟨i.val-120,hh⟩ q)
                                ·
                                  by_cases hh128 : i.val<136
                                  · have hh : i.val-128<8 := by omega
                                    have he : (⟨(i.val-128)+128,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-128+128=i.val; omega)
                                    simpa only [he] using (center2_fiber_chunk128 ⟨i.val-128,hh⟩ q)
                                  ·
                                    by_cases hh136 : i.val<144
                                    · have hh : i.val-136<8 := by omega
                                      have he : (⟨(i.val-136)+136,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-136+136=i.val; omega)
                                      simpa only [he] using (center2_fiber_chunk136 ⟨i.val-136,hh⟩ q)
                                    ·
                                      by_cases hh144 : i.val<152
                                      · have hh : i.val-144<8 := by omega
                                        have he : (⟨(i.val-144)+144,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-144+144=i.val; omega)
                                        simpa only [he] using (center2_fiber_chunk144 ⟨i.val-144,hh⟩ q)
                                      ·
                                        by_cases hh152 : i.val<160
                                        · have hh : i.val-152<8 := by omega
                                          have he : (⟨(i.val-152)+152,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-152+152=i.val; omega)
                                          simpa only [he] using (center2_fiber_chunk152 ⟨i.val-152,hh⟩ q)
                                        ·
                                          by_cases hh160 : i.val<168
                                          · have hh : i.val-160<8 := by omega
                                            have he : (⟨(i.val-160)+160,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-160+160=i.val; omega)
                                            simpa only [he] using (center2_fiber_chunk160 ⟨i.val-160,hh⟩ q)
                                          ·
                                            by_cases hh168 : i.val<176
                                            · have hh : i.val-168<8 := by omega
                                              have he : (⟨(i.val-168)+168,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-168+168=i.val; omega)
                                              simpa only [he] using (center2_fiber_chunk168 ⟨i.val-168,hh⟩ q)
                                            ·
                                              by_cases hh176 : i.val<184
                                              · have hh : i.val-176<8 := by omega
                                                have he : (⟨(i.val-176)+176,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-176+176=i.val; omega)
                                                simpa only [he] using (center2_fiber_chunk176 ⟨i.val-176,hh⟩ q)
                                              ·
                                                by_cases hh184 : i.val<192
                                                · have hh : i.val-184<8 := by omega
                                                  have he : (⟨(i.val-184)+184,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-184+184=i.val; omega)
                                                  simpa only [he] using (center2_fiber_chunk184 ⟨i.val-184,hh⟩ q)
                                                ·
                                                  by_cases hh192 : i.val<200
                                                  · have hh : i.val-192<8 := by omega
                                                    have he : (⟨(i.val-192)+192,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-192+192=i.val; omega)
                                                    simpa only [he] using (center2_fiber_chunk192 ⟨i.val-192,hh⟩ q)
                                                  ·
                                                    by_cases hh200 : i.val<208
                                                    · have hh : i.val-200<8 := by omega
                                                      have he : (⟨(i.val-200)+200,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-200+200=i.val; omega)
                                                      simpa only [he] using (center2_fiber_chunk200 ⟨i.val-200,hh⟩ q)
                                                    ·
                                                      by_cases hh208 : i.val<216
                                                      · have hh : i.val-208<8 := by omega
                                                        have he : (⟨(i.val-208)+208,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-208+208=i.val; omega)
                                                        simpa only [he] using (center2_fiber_chunk208 ⟨i.val-208,hh⟩ q)
                                                      ·
                                                        have hh : i.val-216<7 := by omega
                                                        have he : (⟨(i.val-216)+216,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-216+216=i.val; omega)
                                                        simpa only [he] using (center2_fiber_chunk216 ⟨i.val-216,hh⟩ q)
#print axioms center2_fiber_cert

theorem center2_fiber_step (a : Fin 223) (b : Fin 145) (q : Nat) (h : b∈center2Fiber a) :
    c2Min.step b q∈center2Fiber (compact.step a q) := by
  by_cases hq : q<19
  · have H := center2_fiber_cert a ⟨q,hq⟩
    unfold center2FiberCheck at H
    exact of_decide_eq_true ((List.all_eq_true.mp H) b h)
  · change arrStep (by decide : 0<145) c2Tr 1 b q∈center2Fiber (arrStep (by decide : 0<223) compactTr 1 a q)
    simp only [arrStep,if_neg hq]
    exact center2_fiber_empty

theorem center2_fiber_run (a : Fin 223) (b : Fin 145) (xs : List Nat) (h : b∈center2Fiber a) :
    c2Min.run b xs∈center2Fiber (compact.run a xs) := by
  induction xs generalizing a b with
  | nil => exact h
  | cons q qs ih => rw [DFA.run_cons,DFA.run_cons]; exact ih _ _ (center2_fiber_step a b q h)

theorem center2_fiber_reached (xs : List Nat) : c2Min.run c2Min.start xs∈center2Fiber (compact.run compact.start xs) :=
  center2_fiber_run _ _ xs center2_fiber_init

#print axioms center2_fiber_step
#print axioms center2_fiber_run
#print axioms center2_fiber_reached
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
