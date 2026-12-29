import HCAbelianCover
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 5000000

/-- Exact backward cone of compact state87, with its full directed
    labelled grammar. This is a tiny target-specific table check. -/
def Compact87Core (a : Fin 223) : Prop := a=0 ∨ a=5 ∨ a=25 ∨ a=26 ∨ a=87
def Compact87Letter (q : Nat) : Prop := q=0 ∨ q=5 ∨ q=9 ∨ q=10 ∨ q=15
def Compact87Edge (a : Fin 223) (q : Nat) (b : Fin 223) : Prop :=
    (a=0 ∧ q=5 ∧ b=5) ∨
    (a=5 ∧ q=10 ∧ b=25) ∨
    (a=5 ∧ q=15 ∧ b=26) ∨
    (a=26 ∧ q=9 ∧ b=26) ∨
    (a=26 ∧ q=15 ∧ b=25) ∨
    (a=25 ∧ q=5 ∧ b=87) ∨
    (a=87 ∧ q=0 ∧ b=87) ∨
    (a=87 ∧ q=5 ∧ b=5)

instance (q : Nat) : Decidable (Compact87Letter q) := by unfold Compact87Letter; infer_instance
instance (a : Fin 223) : Decidable (Compact87Core a) := by unfold Compact87Core; infer_instance
instance (a : Fin 223) (q : Nat) (b : Fin 223) : Decidable (Compact87Edge a q b) := by unfold Compact87Edge; infer_instance

def Compact87Gate (a : Fin 223) (q : Fin 19) : Prop :=
    Compact87Core (compact.step a q.val) ↔ Compact87Edge a q.val (compact.step a q.val)
instance (a : Fin 223) (q : Fin 19) : Decidable (Compact87Gate a q) := by unfold Compact87Gate; infer_instance

theorem compact87_gate_0 : ∀ (i : Fin 20) (q : Fin 19), Compact87Gate ⟨i.val+0,by omega⟩ q := by decide +kernel
theorem compact87_gate_20 : ∀ (i : Fin 20) (q : Fin 19), Compact87Gate ⟨i.val+20,by omega⟩ q := by decide +kernel
theorem compact87_gate_40 : ∀ (i : Fin 20) (q : Fin 19), Compact87Gate ⟨i.val+40,by omega⟩ q := by decide +kernel
theorem compact87_gate_60 : ∀ (i : Fin 20) (q : Fin 19), Compact87Gate ⟨i.val+60,by omega⟩ q := by decide +kernel
theorem compact87_gate_80 : ∀ (i : Fin 20) (q : Fin 19), Compact87Gate ⟨i.val+80,by omega⟩ q := by decide +kernel
theorem compact87_gate_100 : ∀ (i : Fin 20) (q : Fin 19), Compact87Gate ⟨i.val+100,by omega⟩ q := by decide +kernel
theorem compact87_gate_120 : ∀ (i : Fin 20) (q : Fin 19), Compact87Gate ⟨i.val+120,by omega⟩ q := by decide +kernel
theorem compact87_gate_140 : ∀ (i : Fin 20) (q : Fin 19), Compact87Gate ⟨i.val+140,by omega⟩ q := by decide +kernel
theorem compact87_gate_160 : ∀ (i : Fin 20) (q : Fin 19), Compact87Gate ⟨i.val+160,by omega⟩ q := by decide +kernel
theorem compact87_gate_180 : ∀ (i : Fin 20) (q : Fin 19), Compact87Gate ⟨i.val+180,by omega⟩ q := by decide +kernel
theorem compact87_gate_200 : ∀ (i : Fin 20) (q : Fin 19), Compact87Gate ⟨i.val+200,by omega⟩ q := by decide +kernel
theorem compact87_gate_220 : ∀ (i : Fin 3) (q : Fin 19), Compact87Gate ⟨i.val+220,by omega⟩ q := by decide +kernel

theorem compact87_gate (i : Fin 223) (q : Fin 19) : Compact87Gate i q := by
  have hb := i.isLt
  by_cases h0 : i.val<20
  · have hl : i.val-0<20 := by omega
    have he : (⟨i.val-0+0,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (compact87_gate_0 ⟨i.val-0,hl⟩ q)
  ·
    by_cases h20 : i.val<40
    · have hl : i.val-20<20 := by omega
      have he : (⟨i.val-20+20,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-20+20=i.val; omega)
      simpa only [he] using (compact87_gate_20 ⟨i.val-20,hl⟩ q)
    ·
      by_cases h40 : i.val<60
      · have hl : i.val-40<20 := by omega
        have he : (⟨i.val-40+40,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-40+40=i.val; omega)
        simpa only [he] using (compact87_gate_40 ⟨i.val-40,hl⟩ q)
      ·
        by_cases h60 : i.val<80
        · have hl : i.val-60<20 := by omega
          have he : (⟨i.val-60+60,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-60+60=i.val; omega)
          simpa only [he] using (compact87_gate_60 ⟨i.val-60,hl⟩ q)
        ·
          by_cases h80 : i.val<100
          · have hl : i.val-80<20 := by omega
            have he : (⟨i.val-80+80,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-80+80=i.val; omega)
            simpa only [he] using (compact87_gate_80 ⟨i.val-80,hl⟩ q)
          ·
            by_cases h100 : i.val<120
            · have hl : i.val-100<20 := by omega
              have he : (⟨i.val-100+100,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-100+100=i.val; omega)
              simpa only [he] using (compact87_gate_100 ⟨i.val-100,hl⟩ q)
            ·
              by_cases h120 : i.val<140
              · have hl : i.val-120<20 := by omega
                have he : (⟨i.val-120+120,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-120+120=i.val; omega)
                simpa only [he] using (compact87_gate_120 ⟨i.val-120,hl⟩ q)
              ·
                by_cases h140 : i.val<160
                · have hl : i.val-140<20 := by omega
                  have he : (⟨i.val-140+140,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-140+140=i.val; omega)
                  simpa only [he] using (compact87_gate_140 ⟨i.val-140,hl⟩ q)
                ·
                  by_cases h160 : i.val<180
                  · have hl : i.val-160<20 := by omega
                    have he : (⟨i.val-160+160,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-160+160=i.val; omega)
                    simpa only [he] using (compact87_gate_160 ⟨i.val-160,hl⟩ q)
                  ·
                    by_cases h180 : i.val<200
                    · have hl : i.val-180<20 := by omega
                      have he : (⟨i.val-180+180,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-180+180=i.val; omega)
                      simpa only [he] using (compact87_gate_180 ⟨i.val-180,hl⟩ q)
                    ·
                      by_cases h200 : i.val<220
                      · have hl : i.val-200<20 := by omega
                        have he : (⟨i.val-200+200,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-200+200=i.val; omega)
                        simpa only [he] using (compact87_gate_200 ⟨i.val-200,hl⟩ q)
                      ·
                        have hl : i.val-220<3 := by omega
                        have he : (⟨i.val-220+220,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-220+220=i.val; omega)
                        simpa only [he] using (compact87_gate_220 ⟨i.val-220,hl⟩ q)

theorem compact87_edge_source (a b : Fin 223) (q : Nat) (h : Compact87Edge a q b) :
    Compact87Core a ∧ Compact87Letter q := by
  unfold Compact87Edge at h
  rcases h with h|h|h|h|h|h|h|h <;>
    obtain ⟨ha,hq,hb⟩ := h <;> subst a <;> subst q <;> decide

theorem compact87_predecessor (a : Fin 223) (q : Nat) (hq : q<19)
    (h : Compact87Core (compact.step a q)) : Compact87Core a ∧ Compact87Letter q :=
  compact87_edge_source a _ q ((compact87_gate a ⟨q,hq⟩).1 h)

#print axioms compact87_gate_0
#print axioms compact87_gate_20
#print axioms compact87_gate_40
#print axioms compact87_gate_60
#print axioms compact87_gate_80
#print axioms compact87_gate_100
#print axioms compact87_gate_120
#print axioms compact87_gate_140
#print axioms compact87_gate_160
#print axioms compact87_gate_180
#print axioms compact87_gate_200
#print axioms compact87_gate_220
#print axioms compact87_gate
#print axioms compact87_edge_source
#print axioms compact87_predecessor
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
