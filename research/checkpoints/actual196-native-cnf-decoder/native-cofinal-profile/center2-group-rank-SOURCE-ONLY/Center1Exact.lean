import Center1RawExactChecks1
import Center1RawExactChecks2
import Center1MapStepChecks1
import Center1FinalExactChecks1
import Center1FinalExactChecks2
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem c1_raw_exact : ∀ (i : Fin 25) (q : Fin 19), c1Rows (c1Raw.step i q.val)=canonicalCenterMove centerObs0 (c1Rows i) q.val := by
  intro i q
  have hbound := i.isLt
  by_cases hh0 : i.val<8
  · have hh : i.val-0<8 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 25)=i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (c1_raw_exact_chunk0 ⟨i.val-0,hh⟩ q)
  ·
    by_cases hh8 : i.val<16
    · have hh : i.val-8<8 := by omega
      have he : (⟨(i.val-8)+8,by omega⟩ : Fin 25)=i := Fin.ext (by change i.val-8+8=i.val; omega)
      simpa only [he] using (c1_raw_exact_chunk8 ⟨i.val-8,hh⟩ q)
    ·
      by_cases hh16 : i.val<24
      · have hh : i.val-16<8 := by omega
        have he : (⟨(i.val-16)+16,by omega⟩ : Fin 25)=i := Fin.ext (by change i.val-16+16=i.val; omega)
        simpa only [he] using (c1_raw_exact_chunk16 ⟨i.val-16,hh⟩ q)
      ·
        have hh : i.val-24<1 := by omega
        have he : (⟨(i.val-24)+24,by omega⟩ : Fin 25)=i := Fin.ext (by change i.val-24+24=i.val; omega)
        simpa only [he] using (c1_raw_exact_chunk24 ⟨i.val-24,hh⟩ q)
#print axioms c1_raw_exact
theorem c1_map_step : ∀ (i : Fin 25) (q : Fin 19), c1Map (c1Raw.step i q.val)=c1Min.step (c1Map i) q.val := by
  intro i q
  have hbound := i.isLt
  by_cases hh0 : i.val<20
  · have hh : i.val-0<20 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 25)=i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (c1_map_step_chunk0 ⟨i.val-0,hh⟩ q)
  ·
    have hh : i.val-20<5 := by omega
    have he : (⟨(i.val-20)+20,by omega⟩ : Fin 25)=i := Fin.ext (by change i.val-20+20=i.val; omega)
    simpa only [he] using (c1_map_step_chunk20 ⟨i.val-20,hh⟩ q)
#print axioms c1_map_step
theorem c1_final_exact : ∀ (i : Fin 25) (q : Fin 11), canonicalCenterFinish centerObs0 (c1Rows i) (slotCenter q.val)=c1Signature (c1Map i) (slotCenter q.val) := by
  intro i q
  have hbound := i.isLt
  by_cases hh0 : i.val<8
  · have hh : i.val-0<8 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 25)=i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (c1_final_exact_chunk0 ⟨i.val-0,hh⟩ q)
  ·
    by_cases hh8 : i.val<16
    · have hh : i.val-8<8 := by omega
      have he : (⟨(i.val-8)+8,by omega⟩ : Fin 25)=i := Fin.ext (by change i.val-8+8=i.val; omega)
      simpa only [he] using (c1_final_exact_chunk8 ⟨i.val-8,hh⟩ q)
    ·
      by_cases hh16 : i.val<24
      · have hh : i.val-16<8 := by omega
        have he : (⟨(i.val-16)+16,by omega⟩ : Fin 25)=i := Fin.ext (by change i.val-16+16=i.val; omega)
        simpa only [he] using (c1_final_exact_chunk16 ⟨i.val-16,hh⟩ q)
      ·
        have hh : i.val-24<1 := by omega
        have he : (⟨(i.val-24)+24,by omega⟩ : Fin 25)=i := Fin.ext (by change i.val-24+24=i.val; omega)
        simpa only [he] using (c1_final_exact_chunk24 ⟨i.val-24,hh⟩ q)
#print axioms c1_final_exact
def c1Cert : CenterRows centerObs0 c1Raw where
  rows := c1Rows
  initial := c1_raw_init
  exact a q := by
    by_cases hq : q<19
    · exact c1_raw_exact a ⟨q,hq⟩
    · change c1Rows (arrStep (by decide : 0<25) c1RawTr 1 a q)=canonicalCenterMove centerObs0 (c1Rows a) q
      simp only [arrStep,if_neg hq,c1_raw_empty]
      have hn : (c1Rows a).flatMap (fun b => rowMove centerObs0 b q)=[] := by
        apply List.flatMap_eq_nil_iff.mpr; intro b hb; simp [rowMove,hq]
      rw [canonicalCenterMove,hn]; rfl

def c1Quotient : SelectorQuotient c1Raw c1Min where
  map := c1Map
  initial := c1_map_init
  step a q := by
    by_cases hq : q<19
    · exact c1_map_step a ⟨q,hq⟩
    · change c1Map (arrStep (by decide : 0<25) c1RawTr 1 a q)=arrStep (by decide : 0<25) c1Tr 1 (c1Map a) q
      simp only [arrStep,if_neg hq,c1_map_empty]
  final _ _ := rfl

theorem c1_finish_all (a : Fin 25) (c : Option Nat) :
    canonicalCenterFinish centerObs0 (c1Rows a) c=c1Signature (c1Map a) c := by
  by_cases hc : CenterValid c
  · have H := c1_final_exact a ⟨centerCode c,centerCode_lt c hc⟩
    simpa only [slot_code c hc] using H
  · unfold c1Signature
    rw [if_neg hc]
    have hn : (c1Rows a).flatMap (fun b => rowFinish centerObs0 b c)=[] := by
      apply List.flatMap_eq_nil_iff.mpr; intro b hb; simp [rowFinish,hc]
    rw [canonicalCenterFinish,hn]; rfl

def centerObs1 : HeadObs (Fin 25) := observedDFA c1Min c1Signature

theorem c1_semantic (w : Word) (h : Option Nat) :
    h∈Heads centerObs1 w ↔ h∈Heads (preObs centerObs0) w := by
  have H := center_rows_finish centerObs0 c1Raw c1Cert w h
  change h∈canonicalCenterFinish centerObs0 (c1Rows (c1Raw.run c1Raw.start w.pairs)) w.center ↔ _ at H
  rw [c1_finish_all] at H
  have hmap : c1Map (c1Raw.run c1Raw.start w.pairs)=c1Min.run c1Min.start w.pairs := by
    change c1Quotient.map (c1Raw.run c1Raw.start w.pairs)=c1Min.run c1Min.start w.pairs
    rw [quotient_run c1Raw c1Min c1Quotient,c1Quotient.initial]
  rw [hmap] at H
  change h∈c1Signature (obsRun (observedDFA c1Min c1Signature) c1Min.start w.pairs) w.center ↔ _
  rw [observed_run]
  exact H

#print axioms c1_finish_all
#print axioms c1_semantic

theorem c1_exact (w : Word) (h : Option Nat) :
    h∈Heads centerObs1 w ↔ ∃ v, Link w v ∧ v.center=h := by
  rw [c1_semantic]
  unfold Heads
  rw [pre_exact]
  change (∃ v, Link w v ∧ h∈Heads centerObs0 v) ↔ _
  simp only [center0_exact]
#print axioms c1_exact
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
