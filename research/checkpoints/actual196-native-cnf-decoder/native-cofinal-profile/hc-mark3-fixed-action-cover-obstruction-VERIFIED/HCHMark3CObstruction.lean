import HCHMark3Group
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 5000000

/-- Target-specific exact gate: the C rank at compact6, literal slot7,
    is at least six for EVERY existing center2 state, even the
    non-reachable index defaults. No C graph completeness assumption. -/
def H3CSlotGate (c : Fin 145) : Prop := 6≤hcRankC (pack (6 : Fin 223) c,7)
instance (c : Fin 145) : Decidable (H3CSlotGate c) := by unfold H3CSlotGate; infer_instance

theorem h3_C_rank_0 : ∀ i : Fin 16, H3CSlotGate ⟨i.val+0,by omega⟩ := by decide +kernel
theorem h3_C_rank_16 : ∀ i : Fin 16, H3CSlotGate ⟨i.val+16,by omega⟩ := by decide +kernel
theorem h3_C_rank_32 : ∀ i : Fin 16, H3CSlotGate ⟨i.val+32,by omega⟩ := by decide +kernel
theorem h3_C_rank_48 : ∀ i : Fin 16, H3CSlotGate ⟨i.val+48,by omega⟩ := by decide +kernel
theorem h3_C_rank_64 : ∀ i : Fin 16, H3CSlotGate ⟨i.val+64,by omega⟩ := by decide +kernel
theorem h3_C_rank_80 : ∀ i : Fin 16, H3CSlotGate ⟨i.val+80,by omega⟩ := by decide +kernel
theorem h3_C_rank_96 : ∀ i : Fin 16, H3CSlotGate ⟨i.val+96,by omega⟩ := by decide +kernel
theorem h3_C_rank_112 : ∀ i : Fin 16, H3CSlotGate ⟨i.val+112,by omega⟩ := by decide +kernel
theorem h3_C_rank_128 : ∀ i : Fin 16, H3CSlotGate ⟨i.val+128,by omega⟩ := by decide +kernel
theorem h3_C_rank_144 : ∀ i : Fin 1, H3CSlotGate ⟨i.val+144,by omega⟩ := by decide +kernel

theorem h3_C_rank_all (i : Fin 145) : H3CSlotGate i := by
  have hb := i.isLt
  by_cases h0 : i.val<16
  · have hl : i.val-0<16 := by omega
    have he : (⟨i.val-0+0,by omega⟩ : Fin 145)=i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using h3_C_rank_0 ⟨i.val-0,hl⟩
  ·
    by_cases h16 : i.val<32
    · have hl : i.val-16<16 := by omega
      have he : (⟨i.val-16+16,by omega⟩ : Fin 145)=i := Fin.ext (by change i.val-16+16=i.val; omega)
      simpa only [he] using h3_C_rank_16 ⟨i.val-16,hl⟩
    ·
      by_cases h32 : i.val<48
      · have hl : i.val-32<16 := by omega
        have he : (⟨i.val-32+32,by omega⟩ : Fin 145)=i := Fin.ext (by change i.val-32+32=i.val; omega)
        simpa only [he] using h3_C_rank_32 ⟨i.val-32,hl⟩
      ·
        by_cases h48 : i.val<64
        · have hl : i.val-48<16 := by omega
          have he : (⟨i.val-48+48,by omega⟩ : Fin 145)=i := Fin.ext (by change i.val-48+48=i.val; omega)
          simpa only [he] using h3_C_rank_48 ⟨i.val-48,hl⟩
        ·
          by_cases h64 : i.val<80
          · have hl : i.val-64<16 := by omega
            have he : (⟨i.val-64+64,by omega⟩ : Fin 145)=i := Fin.ext (by change i.val-64+64=i.val; omega)
            simpa only [he] using h3_C_rank_64 ⟨i.val-64,hl⟩
          ·
            by_cases h80 : i.val<96
            · have hl : i.val-80<16 := by omega
              have he : (⟨i.val-80+80,by omega⟩ : Fin 145)=i := Fin.ext (by change i.val-80+80=i.val; omega)
              simpa only [he] using h3_C_rank_80 ⟨i.val-80,hl⟩
            ·
              by_cases h96 : i.val<112
              · have hl : i.val-96<16 := by omega
                have he : (⟨i.val-96+96,by omega⟩ : Fin 145)=i := Fin.ext (by change i.val-96+96=i.val; omega)
                simpa only [he] using h3_C_rank_96 ⟨i.val-96,hl⟩
              ·
                by_cases h112 : i.val<128
                · have hl : i.val-112<16 := by omega
                  have he : (⟨i.val-112+112,by omega⟩ : Fin 145)=i := Fin.ext (by change i.val-112+112=i.val; omega)
                  simpa only [he] using h3_C_rank_112 ⟨i.val-112,hl⟩
                ·
                  by_cases h128 : i.val<144
                  · have hl : i.val-128<16 := by omega
                    have he : (⟨i.val-128+128,by omega⟩ : Fin 145)=i := Fin.ext (by change i.val-128+128=i.val; omega)
                    simpa only [he] using h3_C_rank_128 ⟨i.val-128,hl⟩
                  ·
                    have hl : i.val-144<1 := by omega
                    have he : (⟨i.val-144+144,by omega⟩ : Fin 145)=i := Fin.ext (by change i.val-144+144=i.val; omega)
                    simpa only [he] using h3_C_rank_144 ⟨i.val-144,hl⟩

/-- Exact shared compact projection of the already proved original
    marked H-Walk theorem. This avoids rebuilding a second physical
    graph or claiming completeness of exploratory C graph edges. -/
theorem h3_H188_compact6 (xs : List Nat)
    (h : fullProfile.run fullProfile.start xs=188) :
    compact.run compact.start xs=6 := by
  unfold fullProfile at h
  rw [join_start,join_run] at h
  have h188 : (188 : Fin (223*29))=pack (6 : Fin 223) (14 : Fin 29) := by decide
  rw [h188] at h
  have he := congrArg (unpack fullHead29.positive) h
  rw [unpack_pack,unpack_pack] at he
  exact congrArg Prod.fst he

/-- Every original physical Link in the marked source language has
    C rank at least six, regardless of the actual output center2
    state. Proof uses the exact shared compact projection only. -/
theorem h3_original_C_rank {u v : Word} (hl : Link u v)
    (hc : compact.run compact.start u.pairs=3)
    (hh : fullHead29.run fullHead29.start u.pairs=12)
    (hm : 3∈u.pairs) (hz : u.center=slotCenter 4) :
    6≤hcRankC (center2Profile.run center2Profile.start v.pairs,7) ∧
      v.center=slotCenter 7 := by
  obtain ⟨hvo,hvz⟩ := h3_original_target hl hc hh hm hz
  have hcompact := h3_H188_compact6 v.pairs hvo
  refine ⟨?_,hvz⟩
  unfold center2Profile
  rw [join_start,join_run,hcompact]
  exact h3_C_rank_all (c2Min.run c2Min.start v.pairs)

/-- No C descending mixed exit at the cofinally physically realizable
    group-state1 fiber of the SAME rank-one original HC source cell. -/
theorem h3_group_no_C_exit (r : Fin 2) :
    ¬ ∃ y, CofinalActionMixed h3Group center2Profile h3X y r 1 ∧
      hcRankC y<hcMinRankP h3X r := by
  intro h
  obtain ⟨y,hy,hrank⟩ := h
  obtain ⟨u,v,hl,_,_,hq,hc,hv,hvc,_,hg⟩ := hy 0
  have hm := h3_group_one_has3 u.pairs hg
  rw [hc_run_pack,h3_packed] at hq
  obtain ⟨hcomp,hhead,_⟩ := hc_pack_injective hq
  obtain ⟨hr,hvz⟩ := h3_original_C_rank hl hcomp hhead hm hc
  have h2 : y.2=7 := h3_slot_unique y.2 (hvc.symm.trans hvz)
  have hy' : y=(center2Profile.run center2Profile.start v.pairs,7) := Prod.ext hv.symm h2
  rw [hy',h3_rank_one] at hrank
  omega

theorem h3_source_allowed : allowed compact (cellProject hcProjO h3X)=true := by decide +kernel

/-- Concrete failure of the FIXED HCActionCover criterion from the
    earlier conditional theorem. The source is genuinely cofinal
    in each parity and group-state1, allowed by compact, and neither
    ORIGINAL H nor ORIGINAL C rank decreases. This is NOT a
    no-finite-DFA proof or obstruction to a different rank. -/
theorem h3_fixed_HCActionCover_fails : ¬ HCActionCover h3Group := by
  intro h
  rcases h h3X 0 1 (h3_group_cofinal 0 1) with hd|⟨b,hb,hr⟩|⟨b,hb,hr⟩
  · exact Bool.false_ne_true (hd.symm.trans h3_source_allowed)
  · exact h3_group_no_H_exit 0 ⟨b,hb,hr⟩
  · exact h3_group_no_C_exit 0 ⟨b,hb,hr⟩

/-- Exact all-parity H-OR-C local exit criterion for the actual
    two-element abelian transition group at this source cell.
    Both group-state fibers are cofinally physical. -/
theorem h3_group_HC_exit_iff (r : Fin 2) (g : Fin 2) :
    ((∃ y, CofinalActionMixed h3Group fullProfile h3X y r g ∧
      hcRankHP y (cellParity r h3X.2 y.2)<hcMinRankP h3X r) ∨
    (∃ y, CofinalActionMixed h3Group center2Profile h3X y r g ∧
      hcRankC y<hcMinRankP h3X r)) ↔ g=0 := by
  have hg : g=0 ∨ g=1 := by have := g.isLt; omega
  rcases hg with rfl|rfl
  · exact ⟨fun _ => rfl,fun _ => Or.inl ⟨_,h3_group_zero_H_exit r⟩⟩
  · refine ⟨?_,fun h => False.elim ((by decide : (1 : Fin 2)≠0) h)⟩
    intro h
    rcases h with h|h
    · exact False.elim (h3_group_no_H_exit r h)
    · exact False.elim (h3_group_no_C_exit r h)

#print axioms h3_C_rank_0
#print axioms h3_C_rank_16
#print axioms h3_C_rank_32
#print axioms h3_C_rank_48
#print axioms h3_C_rank_64
#print axioms h3_C_rank_80
#print axioms h3_C_rank_96
#print axioms h3_C_rank_112
#print axioms h3_C_rank_128
#print axioms h3_C_rank_144
#print axioms h3_C_rank_all
#print axioms h3_H188_compact6
#print axioms h3_original_C_rank
#print axioms h3_group_no_C_exit
#print axioms h3_source_allowed
#print axioms h3_fixed_HCActionCover_fails
#print axioms h3_group_HC_exit_iff
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
