import HCCompact87Reach
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 5000000

/-- Exact target-specific predecessor cones for compact3/head12. -/
def h3CompactAnc : List (Fin 223) := [0,2,3,4,18,20,21,79,80]
def h3HeadAnc : List (Fin 29) := [0,2,12]
def H3BackGate (i : Fin 223) (q : Fin 19) : Prop :=
  compact.step i q.val∈h3CompactAnc → i∈h3CompactAnc
instance (i : Fin 223) (q : Fin 19) : Decidable (H3BackGate i q) := by unfold H3BackGate; infer_instance

theorem h3_back_0 : ∀ (i : Fin 20) (q : Fin 19), H3BackGate ⟨i.val+0,by omega⟩ q := by decide +kernel
theorem h3_back_20 : ∀ (i : Fin 20) (q : Fin 19), H3BackGate ⟨i.val+20,by omega⟩ q := by decide +kernel
theorem h3_back_40 : ∀ (i : Fin 20) (q : Fin 19), H3BackGate ⟨i.val+40,by omega⟩ q := by decide +kernel
theorem h3_back_60 : ∀ (i : Fin 20) (q : Fin 19), H3BackGate ⟨i.val+60,by omega⟩ q := by decide +kernel
theorem h3_back_80 : ∀ (i : Fin 20) (q : Fin 19), H3BackGate ⟨i.val+80,by omega⟩ q := by decide +kernel
theorem h3_back_100 : ∀ (i : Fin 20) (q : Fin 19), H3BackGate ⟨i.val+100,by omega⟩ q := by decide +kernel
theorem h3_back_120 : ∀ (i : Fin 20) (q : Fin 19), H3BackGate ⟨i.val+120,by omega⟩ q := by decide +kernel
theorem h3_back_140 : ∀ (i : Fin 20) (q : Fin 19), H3BackGate ⟨i.val+140,by omega⟩ q := by decide +kernel
theorem h3_back_160 : ∀ (i : Fin 20) (q : Fin 19), H3BackGate ⟨i.val+160,by omega⟩ q := by decide +kernel
theorem h3_back_180 : ∀ (i : Fin 20) (q : Fin 19), H3BackGate ⟨i.val+180,by omega⟩ q := by decide +kernel
theorem h3_back_200 : ∀ (i : Fin 20) (q : Fin 19), H3BackGate ⟨i.val+200,by omega⟩ q := by decide +kernel
theorem h3_back_220 : ∀ (i : Fin 3) (q : Fin 19), H3BackGate ⟨i.val+220,by omega⟩ q := by decide +kernel

theorem h3_back (i : Fin 223) (q : Fin 19) : H3BackGate i q := by
  have hb := i.isLt
  by_cases h0 : i.val<20
  · have hl : i.val-0<20 := by omega
    have he : (⟨i.val-0+0,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (h3_back_0 ⟨i.val-0,hl⟩ q)
  ·
    by_cases h20 : i.val<40
    · have hl : i.val-20<20 := by omega
      have he : (⟨i.val-20+20,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-20+20=i.val; omega)
      simpa only [he] using (h3_back_20 ⟨i.val-20,hl⟩ q)
    ·
      by_cases h40 : i.val<60
      · have hl : i.val-40<20 := by omega
        have he : (⟨i.val-40+40,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-40+40=i.val; omega)
        simpa only [he] using (h3_back_40 ⟨i.val-40,hl⟩ q)
      ·
        by_cases h60 : i.val<80
        · have hl : i.val-60<20 := by omega
          have he : (⟨i.val-60+60,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-60+60=i.val; omega)
          simpa only [he] using (h3_back_60 ⟨i.val-60,hl⟩ q)
        ·
          by_cases h80 : i.val<100
          · have hl : i.val-80<20 := by omega
            have he : (⟨i.val-80+80,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-80+80=i.val; omega)
            simpa only [he] using (h3_back_80 ⟨i.val-80,hl⟩ q)
          ·
            by_cases h100 : i.val<120
            · have hl : i.val-100<20 := by omega
              have he : (⟨i.val-100+100,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-100+100=i.val; omega)
              simpa only [he] using (h3_back_100 ⟨i.val-100,hl⟩ q)
            ·
              by_cases h120 : i.val<140
              · have hl : i.val-120<20 := by omega
                have he : (⟨i.val-120+120,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-120+120=i.val; omega)
                simpa only [he] using (h3_back_120 ⟨i.val-120,hl⟩ q)
              ·
                by_cases h140 : i.val<160
                · have hl : i.val-140<20 := by omega
                  have he : (⟨i.val-140+140,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-140+140=i.val; omega)
                  simpa only [he] using (h3_back_140 ⟨i.val-140,hl⟩ q)
                ·
                  by_cases h160 : i.val<180
                  · have hl : i.val-160<20 := by omega
                    have he : (⟨i.val-160+160,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-160+160=i.val; omega)
                    simpa only [he] using (h3_back_160 ⟨i.val-160,hl⟩ q)
                  ·
                    by_cases h180 : i.val<200
                    · have hl : i.val-180<20 := by omega
                      have he : (⟨i.val-180+180,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-180+180=i.val; omega)
                      simpa only [he] using (h3_back_180 ⟨i.val-180,hl⟩ q)
                    ·
                      by_cases h200 : i.val<220
                      · have hl : i.val-200<20 := by omega
                        have he : (⟨i.val-200+200,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-200+200=i.val; omega)
                        simpa only [he] using (h3_back_200 ⟨i.val-200,hl⟩ q)
                      ·
                        have hl : i.val-220<3 := by omega
                        have he : (⟨i.val-220+220,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-220+220=i.val; omega)
                        simpa only [he] using (h3_back_220 ⟨i.val-220,hl⟩ q)

theorem h3_head_back : ∀ (i : Fin 29) (q : Fin 19),
    fullHead29.step i q.val∈h3HeadAnc → i∈h3HeadAnc := by decide +kernel

theorem h3_run_back {N : Nat} (R : DFA N) (L : List (Fin N))
    (hback : ∀ (a : Fin N) (q : Fin 19), R.step a q.val∈L → a∈L)
    (a : Fin N) (xs : List Nat) (hxs : ∀ q∈xs,q<19) (hr : R.run a xs∈L) : a∈L := by
  induction xs generalizing a with
  | nil => exact hr
  | cons q qs ih =>
    have hq := hxs q (by simp)
    have ht : ∀ r∈qs,r<19 := fun r hr => hxs r (by simp [hr])
    rw [DFA.run_cons] at hr
    exact hback a ⟨q,hq⟩ (ih (R.step a q) ht hr)

#print axioms h3_back_0
#print axioms h3_back_20
#print axioms h3_back_40
#print axioms h3_back_60
#print axioms h3_back_80
#print axioms h3_back_100
#print axioms h3_back_120
#print axioms h3_back_140
#print axioms h3_back_160
#print axioms h3_back_180
#print axioms h3_back_200
#print axioms h3_back_220
#print axioms h3_back
#print axioms h3_head_back
#print axioms h3_run_back
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
