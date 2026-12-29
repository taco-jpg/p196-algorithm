import H3AltWalk
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 5000000

/-- Exact nominal target ranks over compact81 and slot7. No
    target reachability assumptions or new graph needed. -/
theorem h3a_H_rank_all : ∀ h : Fin 29, 5≤hcRankH (pack (81 : Fin 223) h,7) := by decide +kernel

def H3ACRankGate (c : Fin 145) : Prop := 3≤hcRankC (pack (81 : Fin 223) c,7)
instance (c : Fin 145) : Decidable (H3ACRankGate c) := by unfold H3ACRankGate; infer_instance

theorem h3a_C_rank_0 : ∀ i : Fin 16, H3ACRankGate ⟨i.val+0,by omega⟩ := by decide +kernel
theorem h3a_C_rank_16 : ∀ i : Fin 16, H3ACRankGate ⟨i.val+16,by omega⟩ := by decide +kernel
theorem h3a_C_rank_32 : ∀ i : Fin 16, H3ACRankGate ⟨i.val+32,by omega⟩ := by decide +kernel
theorem h3a_C_rank_48 : ∀ i : Fin 16, H3ACRankGate ⟨i.val+48,by omega⟩ := by decide +kernel
theorem h3a_C_rank_64 : ∀ i : Fin 16, H3ACRankGate ⟨i.val+64,by omega⟩ := by decide +kernel
theorem h3a_C_rank_80 : ∀ i : Fin 16, H3ACRankGate ⟨i.val+80,by omega⟩ := by decide +kernel
theorem h3a_C_rank_96 : ∀ i : Fin 16, H3ACRankGate ⟨i.val+96,by omega⟩ := by decide +kernel
theorem h3a_C_rank_112 : ∀ i : Fin 16, H3ACRankGate ⟨i.val+112,by omega⟩ := by decide +kernel
theorem h3a_C_rank_128 : ∀ i : Fin 16, H3ACRankGate ⟨i.val+128,by omega⟩ := by decide +kernel
theorem h3a_C_rank_144 : ∀ i : Fin 1, H3ACRankGate ⟨i.val+144,by omega⟩ := by decide +kernel

theorem h3a_C_rank_all (i : Fin 145) : H3ACRankGate i := by
  have hb := i.isLt
  by_cases h0 : i.val<16
  · have hl : i.val-0<16 := by omega
    have he : (⟨i.val-0+0,by omega⟩ : Fin 145)=i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using h3a_C_rank_0 ⟨i.val-0,hl⟩
  ·
    by_cases h16 : i.val<32
    · have hl : i.val-16<16 := by omega
      have he : (⟨i.val-16+16,by omega⟩ : Fin 145)=i := Fin.ext (by change i.val-16+16=i.val; omega)
      simpa only [he] using h3a_C_rank_16 ⟨i.val-16,hl⟩
    ·
      by_cases h32 : i.val<48
      · have hl : i.val-32<16 := by omega
        have he : (⟨i.val-32+32,by omega⟩ : Fin 145)=i := Fin.ext (by change i.val-32+32=i.val; omega)
        simpa only [he] using h3a_C_rank_32 ⟨i.val-32,hl⟩
      ·
        by_cases h48 : i.val<64
        · have hl : i.val-48<16 := by omega
          have he : (⟨i.val-48+48,by omega⟩ : Fin 145)=i := Fin.ext (by change i.val-48+48=i.val; omega)
          simpa only [he] using h3a_C_rank_48 ⟨i.val-48,hl⟩
        ·
          by_cases h64 : i.val<80
          · have hl : i.val-64<16 := by omega
            have he : (⟨i.val-64+64,by omega⟩ : Fin 145)=i := Fin.ext (by change i.val-64+64=i.val; omega)
            simpa only [he] using h3a_C_rank_64 ⟨i.val-64,hl⟩
          ·
            by_cases h80 : i.val<96
            · have hl : i.val-80<16 := by omega
              have he : (⟨i.val-80+80,by omega⟩ : Fin 145)=i := Fin.ext (by change i.val-80+80=i.val; omega)
              simpa only [he] using h3a_C_rank_80 ⟨i.val-80,hl⟩
            ·
              by_cases h96 : i.val<112
              · have hl : i.val-96<16 := by omega
                have he : (⟨i.val-96+96,by omega⟩ : Fin 145)=i := Fin.ext (by change i.val-96+96=i.val; omega)
                simpa only [he] using h3a_C_rank_96 ⟨i.val-96,hl⟩
              ·
                by_cases h112 : i.val<128
                · have hl : i.val-112<16 := by omega
                  have he : (⟨i.val-112+112,by omega⟩ : Fin 145)=i := Fin.ext (by change i.val-112+112=i.val; omega)
                  simpa only [he] using h3a_C_rank_112 ⟨i.val-112,hl⟩
                ·
                  by_cases h128 : i.val<144
                  · have hl : i.val-128<16 := by omega
                    have he : (⟨i.val-128+128,by omega⟩ : Fin 145)=i := Fin.ext (by change i.val-128+128=i.val; omega)
                    simpa only [he] using h3a_C_rank_128 ⟨i.val-128,hl⟩
                  ·
                    have hl : i.val-144<1 := by omega
                    have he : (⟨i.val-144+144,by omega⟩ : Fin 145)=i := Fin.ext (by change i.val-144+144=i.val; omega)
                    simpa only [he] using h3a_C_rank_144 ⟨i.val-144,hl⟩

/-- Every actual original Link from the marked alternate language
    has H rank≥5 and C rank≥3, BOTH parities. -/
theorem h3a_original_HC_rank {u v : Word} (hl : Link u v)
    (hc : compact.run compact.start u.pairs=73)
    (hh : fullHead29.run fullHead29.start u.pairs=13)
    (hm : 3∈u.pairs) (hz : u.center=slotCenter 4) (r : Fin 2) :
    5≤hcRankHP (fullProfile.run fullProfile.start v.pairs,7) r ∧
      3≤hcRankC (center2Profile.run center2Profile.start v.pairs,7) ∧ v.center=slotCenter 7 := by
  obtain ⟨hvo,hvz⟩ := h3a_original_target hl hc hh hm hz
  refine ⟨?_,?_,hvz⟩
  · unfold fullProfile
    rw [join_start,join_run,hvo]
    exact Nat.le_trans (h3a_H_rank_all _) (hc_rankH_raise _ _)
  · unfold center2Profile
    rw [join_start,join_run,hvo]
    exact h3a_C_rank_all _

theorem h3a_target_rank_ge3 (y : FinalCell HCStates) (r g' : Fin 2)
    (he : H3RFullEdge h3iAlt y r 1 g') :
    3≤hcMinRankP y (cellParity r h3iAlt.2 y.2) := by
  obtain ⟨u,v,hl,_,_,hq,hc,hv,hvc,_,_,hg,_⟩ := he 0
  have hm := h3_group_one_has3 u.pairs hg
  rw [hc_run_pack,h3i_alt_packed] at hq
  obtain ⟨hcomp,hhead,_⟩ := hc_pack_injective hq
  obtain ⟨hhr,hcr,hvz⟩ := h3a_original_HC_rank hl hcomp hhead hm hc (cellParity r h3iAlt.2 y.2)
  have hslot : y.2=7 := h3_slot_unique y.2 (hvc.symm.trans hvz)
  have hyH : cellProject hcProjH y=(fullProfile.run fullProfile.start v.pairs,7) := by
    apply Prod.ext
    · change hcProjH y.1=fullProfile.run fullProfile.start v.pairs
      rw [←hv,hc_run_projectsH]
    · exact hslot
  have hyC : cellProject hcProjC y=(center2Profile.run center2Profile.start v.pairs,7) := by
    apply Prod.ext
    · change hcProjC y.1=center2Profile.run center2Profile.start v.pairs
      rw [←hv,hc_run_projectsC]
    · exact hslot
  unfold hcMinRankP
  rw [hyH,hyC]
  exact Nat.le_min.mpr ⟨Nat.le_trans (by decide : 3≤5) hhr,hcr⟩

theorem h3a_no_H_exit (r : Fin 2) :
    ¬ ∃ y, CofinalActionMixed h3Group fullProfile h3iAlt y r 1 ∧
      hcRankHP y (cellParity r h3iAlt.2 y.2)<hcMinRankP h3iAlt r := by
  intro h
  obtain ⟨y,hy,hrank⟩ := h
  obtain ⟨u,v,hl,_,_,hq,hc,hv,hvc,_,hg⟩ := hy 0
  have hm := h3_group_one_has3 u.pairs hg
  rw [hc_run_pack,h3i_alt_packed] at hq
  obtain ⟨hcomp,hhead,_⟩ := hc_pack_injective hq
  obtain ⟨hhr,_,hvz⟩ := h3a_original_HC_rank hl hcomp hhead hm hc (cellParity r h3iAlt.2 y.2)
  have hslot : y.2=7 := h3_slot_unique y.2 (hvc.symm.trans hvz)
  have hY : y=(fullProfile.run fullProfile.start v.pairs,7) := Prod.ext hv.symm hslot
  rw [(h3i_old_ranks r).2] at hrank
  rw [←hY] at hhr
  omega

theorem h3a_no_C_exit (r : Fin 2) :
    ¬ ∃ y, CofinalActionMixed h3Group center2Profile h3iAlt y r 1 ∧
      hcRankC y<hcMinRankP h3iAlt r := by
  intro h
  obtain ⟨y,hy,hrank⟩ := h
  obtain ⟨u,v,hl,_,_,hq,hc,hv,hvc,_,hg⟩ := hy 0
  have hm := h3_group_one_has3 u.pairs hg
  rw [hc_run_pack,h3i_alt_packed] at hq
  obtain ⟨hcomp,hhead,_⟩ := hc_pack_injective hq
  obtain ⟨_,hcr,hvz⟩ := h3a_original_HC_rank hl hcomp hhead hm hc r
  have hslot : y.2=7 := h3_slot_unique y.2 (hvc.symm.trans hvz)
  have hY : y=(center2Profile.run center2Profile.start v.pairs,7) := Prod.ext hv.symm hslot
  rw [(h3i_old_ranks r).2] at hrank
  rw [←hY] at hcr
  omega

#print axioms h3a_H_rank_all
#print axioms h3a_C_rank_0
#print axioms h3a_C_rank_16
#print axioms h3a_C_rank_32
#print axioms h3a_C_rank_48
#print axioms h3a_C_rank_64
#print axioms h3a_C_rank_80
#print axioms h3a_C_rank_96
#print axioms h3a_C_rank_112
#print axioms h3a_C_rank_128
#print axioms h3a_C_rank_144
#print axioms h3a_C_rank_all
#print axioms h3a_original_HC_rank
#print axioms h3a_target_rank_ge3
#print axioms h3a_no_H_exit
#print axioms h3a_no_C_exit
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
