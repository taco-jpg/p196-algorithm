import CombinedCrossGate0Q0
import CombinedCrossGate1Q0
import CombinedCrossGate2Q0
import CombinedCrossGate3Q0
import CombinedCrossGate4Q0
import CombinedCrossGate5Q0
import CombinedCrossGate6Q0
import CombinedCrossGate7Q0
import CombinedCrossGate8Q0
import CombinedCrossGate9Q0
import CombinedCrossGate9Q4
import CombinedCrossGate9Q8
import CombinedCrossGate9Q12
import CombinedCrossGate9Q16
import CombinedCrossGate10Q0
import CombinedCrossGate10Q4
import CombinedCrossGate10Q8
import CombinedCrossGate10Q12
import CombinedCrossGate10Q16
import CombinedCrossGate11Q0
import CombinedCrossGate11Q2
import CombinedCrossGate11Q4
import CombinedCrossGate11Q6
import CombinedCrossGate11Q8
import CombinedCrossGate11Q10
import CombinedCrossGate11Q12
import CombinedCrossGate11Q14
import CombinedCrossGate11Q16
import CombinedCrossGate11Q18
import CombinedCrossGate12Q0
import CombinedCrossGate12Q4
import CombinedCrossGate12Q8
import CombinedCrossGate12Q12
import CombinedCrossGate12Q16
import CombinedCrossGate13Q0
import CombinedCrossGate13Q4
import CombinedCrossGate13Q8
import CombinedCrossGate13Q12
import CombinedCrossGate13Q16
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
theorem cross_mask_gate_all : ∀ (k : Fin 14) (q : Fin 19), CrossMaskGate k q := by
  intro k q
  have hk := k.isLt
  by_cases hh0 : k.val<1
  · have he : k=(0:Fin 14) := Fin.ext (by omega)
    rw [he]
    have hq := q.isLt
    have hh : q.val-0<19 := by omega
    have heq : (⟨(q.val-0)+0,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-0+0=q.val; omega)
    simpa only [heq] using (cross_mask_gate_0_0 ⟨q.val-0,hh⟩)
  ·
    by_cases hh1 : k.val<2
    · have he : k=(1:Fin 14) := Fin.ext (by omega)
      rw [he]
      have hq := q.isLt
      have hh : q.val-0<19 := by omega
      have heq : (⟨(q.val-0)+0,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-0+0=q.val; omega)
      simpa only [heq] using (cross_mask_gate_1_0 ⟨q.val-0,hh⟩)
    ·
      by_cases hh2 : k.val<3
      · have he : k=(2:Fin 14) := Fin.ext (by omega)
        rw [he]
        have hq := q.isLt
        have hh : q.val-0<19 := by omega
        have heq : (⟨(q.val-0)+0,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-0+0=q.val; omega)
        simpa only [heq] using (cross_mask_gate_2_0 ⟨q.val-0,hh⟩)
      ·
        by_cases hh3 : k.val<4
        · have he : k=(3:Fin 14) := Fin.ext (by omega)
          rw [he]
          have hq := q.isLt
          have hh : q.val-0<19 := by omega
          have heq : (⟨(q.val-0)+0,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-0+0=q.val; omega)
          simpa only [heq] using (cross_mask_gate_3_0 ⟨q.val-0,hh⟩)
        ·
          by_cases hh4 : k.val<5
          · have he : k=(4:Fin 14) := Fin.ext (by omega)
            rw [he]
            have hq := q.isLt
            have hh : q.val-0<19 := by omega
            have heq : (⟨(q.val-0)+0,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-0+0=q.val; omega)
            simpa only [heq] using (cross_mask_gate_4_0 ⟨q.val-0,hh⟩)
          ·
            by_cases hh5 : k.val<6
            · have he : k=(5:Fin 14) := Fin.ext (by omega)
              rw [he]
              have hq := q.isLt
              have hh : q.val-0<19 := by omega
              have heq : (⟨(q.val-0)+0,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-0+0=q.val; omega)
              simpa only [heq] using (cross_mask_gate_5_0 ⟨q.val-0,hh⟩)
            ·
              by_cases hh6 : k.val<7
              · have he : k=(6:Fin 14) := Fin.ext (by omega)
                rw [he]
                have hq := q.isLt
                have hh : q.val-0<19 := by omega
                have heq : (⟨(q.val-0)+0,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-0+0=q.val; omega)
                simpa only [heq] using (cross_mask_gate_6_0 ⟨q.val-0,hh⟩)
              ·
                by_cases hh7 : k.val<8
                · have he : k=(7:Fin 14) := Fin.ext (by omega)
                  rw [he]
                  have hq := q.isLt
                  have hh : q.val-0<19 := by omega
                  have heq : (⟨(q.val-0)+0,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-0+0=q.val; omega)
                  simpa only [heq] using (cross_mask_gate_7_0 ⟨q.val-0,hh⟩)
                ·
                  by_cases hh8 : k.val<9
                  · have he : k=(8:Fin 14) := Fin.ext (by omega)
                    rw [he]
                    have hq := q.isLt
                    have hh : q.val-0<19 := by omega
                    have heq : (⟨(q.val-0)+0,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-0+0=q.val; omega)
                    simpa only [heq] using (cross_mask_gate_8_0 ⟨q.val-0,hh⟩)
                  ·
                    by_cases hh9 : k.val<10
                    · have he : k=(9:Fin 14) := Fin.ext (by omega)
                      rw [he]
                      have hq := q.isLt
                      by_cases hq0 : q.val<4
                      · have hh : q.val-0<4 := by omega
                        have heq : (⟨(q.val-0)+0,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-0+0=q.val; omega)
                        simpa only [heq] using (cross_mask_gate_9_0 ⟨q.val-0,hh⟩)
                      ·
                        by_cases hq4 : q.val<8
                        · have hh : q.val-4<4 := by omega
                          have heq : (⟨(q.val-4)+4,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-4+4=q.val; omega)
                          simpa only [heq] using (cross_mask_gate_9_4 ⟨q.val-4,hh⟩)
                        ·
                          by_cases hq8 : q.val<12
                          · have hh : q.val-8<4 := by omega
                            have heq : (⟨(q.val-8)+8,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-8+8=q.val; omega)
                            simpa only [heq] using (cross_mask_gate_9_8 ⟨q.val-8,hh⟩)
                          ·
                            by_cases hq12 : q.val<16
                            · have hh : q.val-12<4 := by omega
                              have heq : (⟨(q.val-12)+12,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-12+12=q.val; omega)
                              simpa only [heq] using (cross_mask_gate_9_12 ⟨q.val-12,hh⟩)
                            ·
                              have hh : q.val-16<3 := by omega
                              have heq : (⟨(q.val-16)+16,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-16+16=q.val; omega)
                              simpa only [heq] using (cross_mask_gate_9_16 ⟨q.val-16,hh⟩)
                    ·
                      by_cases hh10 : k.val<11
                      · have he : k=(10:Fin 14) := Fin.ext (by omega)
                        rw [he]
                        have hq := q.isLt
                        by_cases hq0 : q.val<4
                        · have hh : q.val-0<4 := by omega
                          have heq : (⟨(q.val-0)+0,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-0+0=q.val; omega)
                          simpa only [heq] using (cross_mask_gate_10_0 ⟨q.val-0,hh⟩)
                        ·
                          by_cases hq4 : q.val<8
                          · have hh : q.val-4<4 := by omega
                            have heq : (⟨(q.val-4)+4,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-4+4=q.val; omega)
                            simpa only [heq] using (cross_mask_gate_10_4 ⟨q.val-4,hh⟩)
                          ·
                            by_cases hq8 : q.val<12
                            · have hh : q.val-8<4 := by omega
                              have heq : (⟨(q.val-8)+8,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-8+8=q.val; omega)
                              simpa only [heq] using (cross_mask_gate_10_8 ⟨q.val-8,hh⟩)
                            ·
                              by_cases hq12 : q.val<16
                              · have hh : q.val-12<4 := by omega
                                have heq : (⟨(q.val-12)+12,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-12+12=q.val; omega)
                                simpa only [heq] using (cross_mask_gate_10_12 ⟨q.val-12,hh⟩)
                              ·
                                have hh : q.val-16<3 := by omega
                                have heq : (⟨(q.val-16)+16,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-16+16=q.val; omega)
                                simpa only [heq] using (cross_mask_gate_10_16 ⟨q.val-16,hh⟩)
                      ·
                        by_cases hh11 : k.val<12
                        · have he : k=(11:Fin 14) := Fin.ext (by omega)
                          rw [he]
                          have hq := q.isLt
                          by_cases hq0 : q.val<2
                          · have hh : q.val-0<2 := by omega
                            have heq : (⟨(q.val-0)+0,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-0+0=q.val; omega)
                            simpa only [heq] using (cross_mask_gate_11_0 ⟨q.val-0,hh⟩)
                          ·
                            by_cases hq2 : q.val<4
                            · have hh : q.val-2<2 := by omega
                              have heq : (⟨(q.val-2)+2,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-2+2=q.val; omega)
                              simpa only [heq] using (cross_mask_gate_11_2 ⟨q.val-2,hh⟩)
                            ·
                              by_cases hq4 : q.val<6
                              · have hh : q.val-4<2 := by omega
                                have heq : (⟨(q.val-4)+4,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-4+4=q.val; omega)
                                simpa only [heq] using (cross_mask_gate_11_4 ⟨q.val-4,hh⟩)
                              ·
                                by_cases hq6 : q.val<8
                                · have hh : q.val-6<2 := by omega
                                  have heq : (⟨(q.val-6)+6,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-6+6=q.val; omega)
                                  simpa only [heq] using (cross_mask_gate_11_6 ⟨q.val-6,hh⟩)
                                ·
                                  by_cases hq8 : q.val<10
                                  · have hh : q.val-8<2 := by omega
                                    have heq : (⟨(q.val-8)+8,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-8+8=q.val; omega)
                                    simpa only [heq] using (cross_mask_gate_11_8 ⟨q.val-8,hh⟩)
                                  ·
                                    by_cases hq10 : q.val<12
                                    · have hh : q.val-10<2 := by omega
                                      have heq : (⟨(q.val-10)+10,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-10+10=q.val; omega)
                                      simpa only [heq] using (cross_mask_gate_11_10 ⟨q.val-10,hh⟩)
                                    ·
                                      by_cases hq12 : q.val<14
                                      · have hh : q.val-12<2 := by omega
                                        have heq : (⟨(q.val-12)+12,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-12+12=q.val; omega)
                                        simpa only [heq] using (cross_mask_gate_11_12 ⟨q.val-12,hh⟩)
                                      ·
                                        by_cases hq14 : q.val<16
                                        · have hh : q.val-14<2 := by omega
                                          have heq : (⟨(q.val-14)+14,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-14+14=q.val; omega)
                                          simpa only [heq] using (cross_mask_gate_11_14 ⟨q.val-14,hh⟩)
                                        ·
                                          by_cases hq16 : q.val<18
                                          · have hh : q.val-16<2 := by omega
                                            have heq : (⟨(q.val-16)+16,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-16+16=q.val; omega)
                                            simpa only [heq] using (cross_mask_gate_11_16 ⟨q.val-16,hh⟩)
                                          ·
                                            have hh : q.val-18<1 := by omega
                                            have heq : (⟨(q.val-18)+18,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-18+18=q.val; omega)
                                            simpa only [heq] using (cross_mask_gate_11_18 ⟨q.val-18,hh⟩)
                        ·
                          by_cases hh12 : k.val<13
                          · have he : k=(12:Fin 14) := Fin.ext (by omega)
                            rw [he]
                            have hq := q.isLt
                            by_cases hq0 : q.val<4
                            · have hh : q.val-0<4 := by omega
                              have heq : (⟨(q.val-0)+0,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-0+0=q.val; omega)
                              simpa only [heq] using (cross_mask_gate_12_0 ⟨q.val-0,hh⟩)
                            ·
                              by_cases hq4 : q.val<8
                              · have hh : q.val-4<4 := by omega
                                have heq : (⟨(q.val-4)+4,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-4+4=q.val; omega)
                                simpa only [heq] using (cross_mask_gate_12_4 ⟨q.val-4,hh⟩)
                              ·
                                by_cases hq8 : q.val<12
                                · have hh : q.val-8<4 := by omega
                                  have heq : (⟨(q.val-8)+8,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-8+8=q.val; omega)
                                  simpa only [heq] using (cross_mask_gate_12_8 ⟨q.val-8,hh⟩)
                                ·
                                  by_cases hq12 : q.val<16
                                  · have hh : q.val-12<4 := by omega
                                    have heq : (⟨(q.val-12)+12,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-12+12=q.val; omega)
                                    simpa only [heq] using (cross_mask_gate_12_12 ⟨q.val-12,hh⟩)
                                  ·
                                    have hh : q.val-16<3 := by omega
                                    have heq : (⟨(q.val-16)+16,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-16+16=q.val; omega)
                                    simpa only [heq] using (cross_mask_gate_12_16 ⟨q.val-16,hh⟩)
                          ·
                            have he : k=(13:Fin 14) := Fin.ext (by omega)
                            rw [he]
                            have hq := q.isLt
                            by_cases hq0 : q.val<4
                            · have hh : q.val-0<4 := by omega
                              have heq : (⟨(q.val-0)+0,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-0+0=q.val; omega)
                              simpa only [heq] using (cross_mask_gate_13_0 ⟨q.val-0,hh⟩)
                            ·
                              by_cases hq4 : q.val<8
                              · have hh : q.val-4<4 := by omega
                                have heq : (⟨(q.val-4)+4,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-4+4=q.val; omega)
                                simpa only [heq] using (cross_mask_gate_13_4 ⟨q.val-4,hh⟩)
                              ·
                                by_cases hq8 : q.val<12
                                · have hh : q.val-8<4 := by omega
                                  have heq : (⟨(q.val-8)+8,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-8+8=q.val; omega)
                                  simpa only [heq] using (cross_mask_gate_13_8 ⟨q.val-8,hh⟩)
                                ·
                                  by_cases hq12 : q.val<16
                                  · have hh : q.val-12<4 := by omega
                                    have heq : (⟨(q.val-12)+12,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-12+12=q.val; omega)
                                    simpa only [heq] using (cross_mask_gate_13_12 ⟨q.val-12,hh⟩)
                                  ·
                                    have hh : q.val-16<3 := by omega
                                    have heq : (⟨(q.val-16)+16,by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-16+16=q.val; omega)
                                    simpa only [heq] using (cross_mask_gate_13_16 ⟨q.val-16,hh⟩)
#print axioms cross_mask_gate_all

theorem cross_allowed_start : crossAllowed (crossClassMap fullHead29.start) c2Min.start=true := by decide +kernel

theorem cross_allowed_step (h : Fin 29) (c : Fin 145) (q : Nat)
    (hc : crossAllowed (crossClassMap h) c=true) :
    crossAllowed (crossClassMap (fullHead29.step h q)) (c2Min.step c q)=true := by
  rw [cross_class_step]
  by_cases hq : q<19
  · exact crossMaskGate_sound _ ⟨q,hq⟩ c (cross_mask_gate_all _ ⟨q,hq⟩) hc
  · change crossAllowed (arrStep (by decide : 0<14) crossClassTr 1 (crossClassMap h) q) (arrStep (by decide : 0<145) c2Tr 1 c q)=true
    simp only [arrStep,if_neg hq]
    decide

theorem cross_allowed_run (h : Fin 29) (c : Fin 145) (xs : List Nat)
    (hc : crossAllowed (crossClassMap h) c=true) :
    crossAllowed (crossClassMap (fullHead29.run h xs)) (c2Min.run c xs)=true := by
  induction xs generalizing h c with
  | nil => exact hc
  | cons q qs ih => rw [DFA.run_cons,DFA.run_cons]; exact ih _ _ (cross_allowed_step h c q hc)

theorem cross_allowed_reached (xs : List Nat) :
    crossAllowed (crossClassMap (fullHead29.run fullHead29.start xs)) (c2Min.run c2Min.start xs)=true :=
  cross_allowed_run _ _ xs cross_allowed_start

#print axioms cross_allowed_start
#print axioms cross_allowed_step
#print axioms cross_allowed_run
#print axioms cross_allowed_reached
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
